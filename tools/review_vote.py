#!/usr/bin/env python3
"""Community vote on review reports (issues opened with the "Review report" form). Trusted stage: run from main by the
merger (tools/merger_loop.sh, every 30 minutes) and by .github/workflows/proposals.yml on demand.

It records findings that LOWER a claim (a formal statement that does not say what the problem says, a proof that only
exploits a loophole, a problem already settled elsewhere) and community CHECKS of an accepted result (the statement is
faithful and the result is new). A check never marks anything solved or confirmed: it is listed as "checked by the
community, awaiting maintainer sign-off" (lib/outcome.ts keeps the result pending), so a maintainer only has to sign off.
Nobody who authored the proof file counts for a check. It writes only two small files:
  content/community_review.json                     {"flagged": {...}, "known": {...}, "checked": {...}}
  data/settled_elsewhere/community_reports.json     problems without a proof here that were settled elsewhere

An issue titled "Review: ..." made with the form is applied when
  - its problem id is in the catalogue and not already reviewed by a maintainer (content/open_review.json);
  - at least CONFIRMS other people posted a comment line "/confirm", each with a GitHub account at least
    MIN_ACCOUNT_DAYS old and a merged pull request in this repository (or write access), none of them the reporter;
  - no such person's latest command is "/object" (an objection blocks until that person posts /confirm);
  - it has been open at least MIN_OPEN_HOURS, and has no "review-hold" label (maintainer veto).
Reporter and confirmers are credited in the entry. The bot comments a tally on each issue and closes applied ones.

Env: GH_TOKEN, REPO. Optional: DRY_RUN=1, CONFIRMS (2), MIN_ACCOUNT_DAYS (60), MIN_OPEN_HOURS (24).
"""
import base64
import json
import os
import re
import sys
import urllib.parse

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault("MIN_ACCOUNT_DAYS", "60")
import proposal_check  # noqa: E402
import proposal_vote as pv  # noqa: E402  (api, qualifies, ts, NOW, REPO, DRY)

REPO, DRY, api = pv.REPO, pv.DRY, pv.api
CONFIRMS = int(os.environ.get("CONFIRMS", "2"))
MIN_OPEN_HOURS = int(os.environ.get("MIN_OPEN_HOURS", "24"))
MARK = "<!-- review-report-tally -->"
LABEL, HOLD = "review-report", "review-hold"
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
CR_PATH = "content/community_review.json"
SE_PATH = "data/settled_elsewhere/community_reports.json"

KIND_MISSTATED = "does not say what the problem says"
KIND_SETTLED = "already settled elsewhere"
KIND_STEP = "reduction step"
KIND_LOOPHOLE = "only exploits a loophole"
KIND_CONFIRM = "genuinely new"
CTRL = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f​-‏‪-‮⁦-⁩]")
URL = re.compile(r"https://[A-Za-z0-9.-]+\.[A-Za-z]{2,}(?:/[^\s<>\"'()\[\]`]*)?")


def sections(body):
    """GitHub issue forms render as '### Label' followed by the answer."""
    out, cur = {}, None
    for line in (body or "").splitlines():
        m = re.match(r"^###\s+(.*\S)\s*$", line)
        if m:
            cur = m.group(1).strip().lower()
            out[cur] = []
        elif cur is not None:
            out[cur].append(line)
    return {k: "\n".join(v).strip() for k, v in out.items()}


def clean(s, n):
    s = CTRL.sub("", s or "").replace("_No response_", "").strip()
    s = re.sub(r"```[\s\S]*?```", " [code] ", s)
    s = re.sub(r"[<>]", "", s)  # plain text only, everywhere it is shown
    s = re.sub(r"\s+", " ", s)
    return s[:n].rstrip() + ("…" if len(s) > n else "")


def get_file(path):
    """(json, sha) of a small file on main, or ({}, None) when it does not exist."""
    try:
        r = api(f"repos/{REPO}/contents/{urllib.parse.quote(path)}?ref=main")
    except RuntimeError as e:
        if "404" in str(e) or "Not Found" in str(e):
            return {}, None
        raise
    return json.loads(base64.b64decode(r["content"]).decode("utf-8")), r["sha"]


def put_file(path, data, sha, message):
    body = {"message": message, "branch": "main",
            "content": base64.b64encode((json.dumps(data, ensure_ascii=False, indent=1) + "\n").encode()).decode()}
    if sha:
        body["sha"] = sha
    api(f"repos/{REPO}/contents/{urllib.parse.quote(path)}", "PUT", body)


def exists_on_main(path):
    try:
        api(f"repos/{REPO}/contents/{urllib.parse.quote(path)}?ref=main")
        return True
    except RuntimeError:
        return False


def proof_authors(pid):
    """GitHub logins of every commit author of proofs/<pid>.lean on main (the solver and anyone who replaced the proof).
    None when it cannot be read: a check is then not recorded this time."""
    try:
        cs = api(f"repos/{REPO}/commits?sha=main&path={urllib.parse.quote('proofs/' + pid + '.lean')}&per_page=100") or []
    except RuntimeError:
        return None
    return {(c.get("author") or {}).get("login", "").lower() for c in cs} - {""}


def maintainer_reviewed():
    try:
        r = json.load(open(os.path.join(ROOT, "content", "open_review.json"), encoding="utf-8"))
        return {k: set(r.get(k, {})) for k in ("confirmed", "flagged", "known")}
    except Exception:
        return {"confirmed": set(), "flagged": set(), "known": set()}


def comment(num, body):
    if DRY:
        print(f"--- #{num} ---\n{body}\n")
        return
    cs = api(f"repos/{REPO}/issues/{num}/comments?per_page=100", paginate=True) or []
    mine = [c for c in cs if MARK in (c.get("body") or "") and c["user"]["login"] == "github-actions[bot]"]
    if mine:
        if mine[-1]["body"] != body:
            api(f"repos/{REPO}/issues/comments/{mine[-1]['id']}", "PATCH", {"body": body})
    else:
        api(f"repos/{REPO}/issues/{num}/comments", "POST", {"body": body})


def process(issue, ids, reviewed):
    num, reporter = issue["number"], issue["user"]["login"]
    labels = {l["name"] for l in issue.get("labels", [])}
    if LABEL not in labels and not DRY:
        try:
            api(f"repos/{REPO}/issues/{num}/labels", "POST", {"labels": [LABEL]})
        except RuntimeError:
            pass
    sec = sections(issue.get("body"))
    pid = clean(sec.get("problem or step id", ""), 200).strip("` ")
    finding = sec.get("finding", "").lower()
    evidence = sec.get("evidence", "")
    head = [MARK, "**Community check of this review report**\n"]
    how = ("How it works: established contributors (GitHub account at least 60 days old with a merged pull request here, "
           "other than the reporter) check the evidence and post a comment line `/confirm`, or `/object` with a reason. "
           f"With {CONFIRMS} confirmations, no objection and {MIN_OPEN_HOURS} h open, the finding is recorded and credited "
           "automatically. A confirmation that a result is new is recorded as *checked by the community, awaiting maintainer "
           "sign-off*: nothing is ever marked solved by this vote, and authors of the proof are not counted.")
    if not sec:
        comment(num, "\n".join(head + ["This issue was not made with the Review report form, so it cannot be checked automatically. "
                                       "A maintainer will read it. Form: https://github.com/" + REPO + "/issues/new?template=review-report.yml"]))
        return
    if KIND_STEP in finding:
        comment(num, "\n".join(head + ["A false reduction step needs no vote: send a Lean disproof of the step "
                                       f"(`proofs/{pid}.lean` proving `OMA.disproof : ¬ (type_of% @...)`). The checker accepts it "
                                       "like any proof and credits you, and the reduction is then known to be dead."]))
        return
    check = KIND_CONFIRM in finding
    if not any(k in finding for k in (KIND_MISSTATED, KIND_LOOPHOLE, KIND_SETTLED, KIND_CONFIRM)):
        comment(num, "\n".join(head + ["The Finding field is missing or unknown; please edit the issue with the form's options."]))
        return
    if pid not in ids and re.search(r"\.R\d+\.H\d+$", pid):
        comment(num, "\n".join(head + [f"`{pid}` is a reduction step, not a catalogue problem. A false step is settled in Lean: "
                                       f"send `proofs/{pid}.lean` proving `OMA.disproof`. A step proof that only exploits a "
                                       "loophole is read by a maintainer; report the problem it belongs to if its statement is wrong."]))
        return
    if pid not in ids:
        comment(num, "\n".join(head + [f"`{pid or '?'}` is not a problem id of the catalogue (use the id from lefttosolve.com/p/<id>). "
                                       "Edit the issue to fix it."]))
        return
    for state, s in reviewed.items():
        if pid in s:
            comment(num, "\n".join(head + [f"`{pid}` already has a maintainer review ({state}). Disagreements with an existing "
                                           "review are decided by a maintainer, who will read this report."]))
            return

    authors = set()
    if check:
        if not exists_on_main(f"proofs/{pid}.lean"):
            comment(num, "\n".join(head + [f"`{pid}` has no accepted proof on main, so there is no result to confirm yet. "
                                           "A statement that is wrong can be reported with the first option of the form."]))
            return
        authors = proof_authors(pid)
        if authors is None:
            print(f"#{num}: proof authors unreadable, retry later")
            return
        if reporter.lower() in authors:
            comment(num, "\n".join(head + ["You authored this proof: a check of your own result is not counted. "
                                           "Ask someone else to open the report."]))
            return

    cmds = {}
    for c in api(f"repos/{REPO}/issues/{num}/comments?per_page=100", paginate=True) or []:
        u = c.get("user") or {}
        if u.get("type") != "User":
            continue
        for line in (c.get("body") or "").splitlines():
            t = line.strip().lower()
            if t in ("/confirm", "/object"):
                cmds[u["login"]] = t
    confirms, objections, ignored = [], [], []
    for login, cmd in sorted(cmds.items()):
        if login.lower() == reporter.lower():
            continue
        if login.lower() in authors:
            ignored.append(f"@{login} (authored the proof)")
            continue
        ok, why = pv.qualifies(login)
        if not ok:
            ignored.append(f"@{login} ({why})")
        elif cmd == "/confirm":
            confirms.append(login)
        else:
            objections.append(login)
    hours = (pv.NOW - pv.ts(issue["created_at"])).total_seconds() / 3600
    blockers = []
    if len(confirms) < CONFIRMS:
        blockers.append(f"{len(confirms)} of {CONFIRMS} confirmations")
    if objections:
        blockers.append("objection by " + ", ".join("@" + o for o in objections))
    if hours < MIN_OPEN_HOURS:
        blockers.append(f"open for {hours:.0f} h of the {MIN_OPEN_HOURS} h minimum")
    if HOLD in labels:
        blockers.append("on hold by a maintainer")
    lines = head + [f"- Problem: `{pid}` · reported by @{reporter}",
                    f"- Confirmations: {len(confirms)}/{CONFIRMS}" + (" (" + ", ".join("@" + c for c in confirms) + ")" if confirms else "")]
    if objections:
        lines.append("- Objections: " + ", ".join("@" + o for o in objections))
    if ignored:
        lines.append("- Not counted: " + "; ".join(ignored))
    lines += ["", how, ""]
    if blockers:
        comment(num, "\n".join(lines + ["Not recorded yet:\n" + "\n".join(f"- {b}" for b in blockers)]))
        print(f"#{num}: waiting ({'; '.join(blockers)})")
        return

    issue_url = f"https://github.com/{REPO}/issues/{num}"
    links = list(dict.fromkeys(URL.findall(evidence)))[:6]
    reason = (f"Community review (issue {num}): " + clean(evidence, 1200))
    entry = {"date": pv.NOW.date().isoformat(), "evidence": links + [issue_url], "reason": reason,
             "reporter": reporter, "confirmed_by": confirms, "issue": num}
    has_proof = check or exists_on_main(f"proofs/{pid}.lean")
    if check:
        path, data, sha = CR_PATH, *get_file(CR_PATH)
        data.setdefault("checked", {})
        if pid in data.get("flagged", {}) or pid in data.get("known", {}):
            comment(num, "\n".join(lines + [f"`{pid}` already has a community finding against it; a maintainer decides."]))
            return
        if pid in data["checked"]:
            comment(num, "\n".join(lines + ["Already recorded."]))
            return
        state = "checked"
        data["checked"][pid] = entry
        what = "checked by the community (statement faithful, result new), awaiting maintainer sign-off"
    elif KIND_SETTLED in finding and not has_proof:
        path, data, sha = SE_PATH, *get_file(SE_PATH)
        data.setdefault("about", "Problems reported as already settled, checked by maintainers or by a community vote (tools/review_vote.py).")
        data.setdefault("entries", {})
        if pid in data["entries"]:
            comment(num, "\n".join(lines + ["Already recorded."]))
            return
        data["entries"][pid] = {"reason": reason, "source": (links or [issue_url])[0], "issue": issue_url,
                                "date": entry["date"], "reporter": reporter, "confirmed_by": confirms}
        what = "recorded as settled elsewhere"
    else:
        state = "known" if KIND_SETTLED in finding else "flagged"
        path, data, sha = CR_PATH, *get_file(CR_PATH)
        data.setdefault("about", "Statement reviews decided by a community vote (tools/review_vote.py). Read together with content/open_review.json, which takes precedence.")
        data.setdefault("flagged", {})
        data.setdefault("known", {})
        if pid in data["flagged"] or pid in data["known"]:
            comment(num, "\n".join(lines + ["Already recorded."]))
            return
        data[state][pid] = entry
        what = "recorded as " + ("already known" if state == "known" else "mis-stated (the proof does not solve the problem)")
    if DRY:
        print(f"#{num}: would write {path}: {pid} {what}")
        return
    try:
        put_file(path, data, sha, f"Community review: {pid} {what} (issue {num})")
    except RuntimeError:  # someone wrote in between: read again and retry once
        data2, sha2 = get_file(path)
        if path == SE_PATH:
            data2.setdefault("entries", {})[pid] = data["entries"][pid]
        else:
            data2.setdefault(state, {})[pid] = entry
        put_file(path, data2, sha2, f"Community review: {pid} {what} (issue {num})")
    comment(num, "\n".join(lines + [f"**Recorded:** `{pid}` {what}, crediting @{reporter} and "
                                    + ", ".join("@" + c for c in confirms) + ". It shows on the site after the next deploy. "
                                    "A maintainer can still revert it."]))
    api(f"repos/{REPO}/issues/{num}", "PATCH", {"state": "closed", "state_reason": "completed"})
    print(f"#{num}: {pid} {what}")
    return True


def main():
    q = f'repo:{REPO} is:issue is:open in:title "Review:"'
    found = api(f"search/issues?q={urllib.parse.quote(q)}&per_page=50&sort=created&order=asc")["items"]
    found = [i for i in found if i["title"].startswith("Review:")]
    if not found:
        return
    ids, _ = proposal_check.known_catalogue()
    reviewed = maintainer_reviewed()
    wrote = 0
    for it in found:
        try:
            wrote += bool(process(it, ids, reviewed))
        except Exception as e:
            print(f"#{it['number']}: error {e}")
    if wrote and not DRY:
        try:
            api(f"repos/{REPO}/actions/workflows/deploy-cloudflare.yml/dispatches", "POST", {"ref": "main"})
        except RuntimeError as e:
            print(f"deploy dispatch failed: {e}")


if __name__ == "__main__":
    main()
