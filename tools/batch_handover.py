"""Find older shard artifacts for a cold merger's outstanding rows. Never issues a decision."""
import datetime
import io
import json
import re
import subprocess
import time
import zipfile
from pathlib import Path


def inventory(repo, run, read):
    meta = read(f"runs/{run}")
    if not (str(meta["id"]) == run and meta["path"] == ".github/workflows/batch-check.yml"
            and meta["head_branch"] == "main" and meta["event"] in {"push", "schedule", "workflow_dispatch"}
            and meta["repository"]["full_name"] == repo == (meta["head_repository"] or {}).get("full_name")
            and meta["status"] == "completed"):
        return []
    data = read(f"runs/{run}/artifacts?per_page=100")
    artifacts = data["artifacts"]
    if len(artifacts) != data["total_count"] or len(artifacts) > 100:
        raise ValueError("incomplete batch shard inventory")
    return sorted(a["id"] for a in artifacts if type(a["id"]) is int and a["id"] > 0
                  and not a["expired"] and re.fullmatch(r"bv-[0-9]+", a["name"])
                  and str(a["workflow_run"]["id"]) == run)


def restored_rows(root, repo, run, floor):
    pending = {}
    base = f"https://github.com/{repo}/actions/runs/{run}"
    for line in (root / "restored-queue.tsv").read_text().splitlines():
        fields = line.split("\t")
        if len(fields) != 8:
            continue
        vid, head, attempt, url, when, conclusion, title, mode = fields
        pr = re.fullmatch(r"batch #([1-9][0-9]*)", title)
        if not pr or not re.fullmatch(r"[0-9a-f]{40}", head):
            continue
        prefix = f"b{pr[1]}-{head[:12]}"
        if (mode != "batch" or attempt != "3" or conclusion not in ("success", "failure")
                or not re.fullmatch(prefix + r"(?:-r[1-9][0-9]*)?", vid)
                or url != f"{base}#pr-{pr[1]}-{head[:12]}" or when >= floor):
            continue
        pending[line] = (vid, int(pr[1]), head)
    return pending


def historical_sources(root, repo, floor, heads, merges):
    control = root / "base/.github/merger-batch-recovery"
    if not control.is_file() or not (root / "restored-queue.tsv").is_file():
        return
    setting = re.fullmatch(r"([1-9][0-9]{0,18}) ([1-9][0-9]{9})\s*", control.read_text())
    if not setting or int(setting[2]) <= time.time() or (root / "budget_low").exists():
        return
    run = setting[1]
    boundary = datetime.datetime.fromtimestamp(floor, datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    restored = restored_rows(root, repo, run, boundary)
    pending = {line: vid for line, (vid, pr, head) in restored.items() if heads.get(pr) == head and pr in merges
               and not (root / "done" / f"pr.{pr}.{head}").exists()}
    if not pending:
        return
    directory = root / "batchv" / "historical" / run
    directory.mkdir(parents=True, exist_ok=True)
    base = f"https://github.com/{repo}/actions/runs/{run}"
    deadline = time.monotonic() + 16

    def api(endpoint):
        remaining = min(8, deadline - time.monotonic())
        if remaining <= 0 or time.time() >= int(setting[2]) or (root / "budget_low").exists():
            raise TimeoutError("historical batch read deferred")
        return subprocess.check_output(["bash", "-c", 'gh "$@"', "_", "api", f"repos/{repo}/actions/{endpoint}"],
                                       timeout=remaining)

    for cached in sorted(directory.glob("*.jsonl")):
        if cached.stat().st_size:
            yield cached, base, pending
    if all((root / "batch" / vid / "verdict.json").is_file() for vid in pending.values()):
        return
    listing = directory / "inventory"
    if not listing.exists():
        artifacts = inventory(repo, run, lambda endpoint: json.loads(api(endpoint)))
        if not artifacts:
            return
        tmp = directory / "inventory.tmp"
        tmp.write_text("\n".join(map(str, artifacts)) + "\n")
        tmp.replace(listing)
    # A PR missing from this poll's refs can become mergeable at its original
    # head later. Cache against the frozen handover, then recheck live eligibility.
    wanted = {vid for vid, _, _ in restored.values()}
    unread = [aid for aid in listing.read_text().splitlines() if aid.isdigit() and not (directory / f"{aid}.jsonl").exists()]
    # A deleted artifact must not prevent the remaining shards from being read.

    def last_attempt(aid):
        marker = directory / f"{aid}.attempt"
        return marker.stat().st_mtime if marker.exists() else 0

    ready = sorted((aid for aid in unread if last_attempt(aid) < time.time() - 600), key=last_attempt)
    for aid in ready[:4]:
        (directory / f"{aid}.attempt").touch()
        payload = api(f"artifacts/{aid}/zip")
        with zipfile.ZipFile(io.BytesIO(payload)) as archive:
            records = archive.getinfo("verdicts.jsonl")
            if records.file_size > 128 * 1024 * 1024:
                raise ValueError("oversized shard verdict file")
            kept = []
            with archive.open(records) as source:
                for line in source:
                    try:
                        v = json.loads(line)
                        vid = f"b{int(v['pr'])}-{v['head'][:12]}"
                        if v.get("rechecked") is True:
                            vid += f"-r{int(v['t'])}"
                    except (KeyError, TypeError, ValueError):
                        continue
                    if vid in wanted:
                        kept.append(line)
        # Record a successful empty read too. On a failed download the next
        # poll retries it. Only the confirmed records from this run are cached.
        dest = directory / f"{aid}.jsonl"
        tmp = dest.with_suffix(".tmp")
        tmp.write_bytes(b"".join(kept))
        tmp.replace(dest)
        if kept:
            yield dest, base, pending
