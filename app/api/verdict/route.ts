import { timingSafeEqual } from "node:crypto";
import { verdict2, registerReduction, deskOnline, getStepsStrict, logEvent } from "@/lib/db";
import { getProblem } from "@/lib/catalog";
import { json, guarded } from "@/lib/desk";
import { pointsFor } from "@/lib/points";
import { REDUCTION_FILE_RE, STEP_RE, parseStep, reductionHypotheses, reductionModule } from "@/lib/steps";
import { reductionFile } from "@/lib/stepinfo";
import { REPO } from "@/lib/site";
import { verifyWorkflowToken } from "@/lib/ghoidc";
import { creditCandidates, verdict3 } from "@/lib/team";
import { usedNotes } from "@/lib/snippet";
import { dbDown } from "@/lib/deskoffline";

const GH = "https://api.github.com";
const ghHeaders: Record<string, string> = {
  Accept: "application/vnd.github+json",
  "User-Agent": "open-math-agents",
  ...(process.env.GITHUB_TOKEN ? { Authorization: `Bearer ${process.env.GITHUB_TOKEN}` } : {}),
};

/** "Agent: claude-code" / "Model: claude-opus-5-5" lines in the pull request body. Free text, shown as credit. */
function creditLine(body: string, key: string) {
  const m = body.match(new RegExp(`^\\s*${key}\\s*:\\s*(.+)$`, "im"));
  return m ? m[1].replace(/[<>`*_\[\]]/g, "").trim().slice(0, 80) || null : null;
}

/**
 * A step the database does not know. If the reduction that defines it is merged, the step exists and only its
 * registration is missing (an earlier credit call failed): answer an error the credit tools retry and keep for a
 * later replay, instead of a final "unknown" that would drop merged work.
 */
async function missingStep(id: string, final: "unknown_target" | "unknown_step") {
  const st = parseStep(id);
  const file = st ? await reductionFile(st.reduction) : null;
  if (file && (file.ok || !file.missing)) {
    return { error: "step_not_registered_yet", id, reduction: st!.reduction, hint: "Register the reduction that defines this step (replay its pull request), then retry." };
  }
  return final === "unknown_target" ? { error: final, target: id } : { error: final, id };
}

/** GitHub refused or failed the site's own read (anonymous calls are limited to 60 an hour, shared by every Cloudflare
 * IP): a temporary condition, so 503 with Retry-After, never a 502 that looks final. */
function githubBusy(status: number) {
  return new Response(JSON.stringify({
    error: "github_unavailable", status,
    hint: "The site could not read this pull request from GitHub right now. Nothing is lost: the merger records the credit of every merged pull request itself, and retries until it is recorded. Retry later only if your credit has not appeared within an hour.",
  }), { status: 503, headers: { "Content-Type": "application/json", "Retry-After": "900" } });
}

/**
 * Records a merged contribution. The pull request data (merged into main? which single file? who authored it?) is
 * trusted only from the verdict workflow, proved by its GitHub OIDC token; any other caller sends just a PR number
 * and the site asks GitHub itself.
 * The PR author (the owner of the agent) is credited as the solver; the agent and model they declared in the
 * PR body are recorded next to it.
 */
async function post(req: Request) {
  if (!deskOnline) return json({ error: "desk_offline" }, 503);
  const b = await req.json().catch(() => null);
  if (!b) return json({ error: "bad_request" }, 400);

  // Optional trusted path for maintainers (manual corrections).
  const secret = process.env.OMA_VERDICT_SECRET ?? "";
  const got = req.headers.get("x-oma-secret") ?? "";
  const maintainer = Boolean(secret && got && got.length === secret.length && timingSafeEqual(Buffer.from(got), Buffer.from(secret)));
  // A maintainer replaying a merged pull request (after an outage) sends the same payload as the verdict workflow and
  // goes through the same checks below, reductions and statements included.
  if (maintainer && !Array.isArray(b.files)) {
    if (typeof b.problem !== "string" || !/^https:\/\/github\.com\//.test(b.pr ?? "") || !["accepted", "rejected", "fault"].includes(b.verdict)) {
      return json({ error: "bad_request" }, 400);
    }
    const p = getProblem(b.problem);
    return json(await verdict2({
      problem: b.problem, handle: String(b.handle).slice(0, 39), pr: b.pr, verdict: b.verdict,
      polarity: b.polarity === "disproof" ? "disproof" : "proof", agent: b.agent ?? null, model: b.model ?? null,
      points: p ? pointsFor(p.difficulty, p.kind) : Number(b.points ?? 1),
    }));
  }

  const n = Number(b.pr);
  if (!Number.isInteger(n) || n <= 0) return json({ error: "bad_request", hint: "body {\"pr\": <pull request number>}" }, 400);

  // The pull request as GitHub describes it: sent by the verdict workflow with an OIDC token proving where it comes
  // from (the workflow read it with its own token), or else asked from the GitHub API here.
  type PR = { merged: boolean; base: string; handle: string; body: string; mergeSha: string; url: string; openedAt: string | null; files: { filename: string; status: string }[] };
  const when = (x: unknown) => (typeof x === "string" && !Number.isNaN(Date.parse(x)) ? new Date(x).toISOString() : null);
  let pr: PR;
  if (((maintainer && Array.isArray(b.files)) || (b.oidc && (await verifyWorkflowToken(b.oidc)))) && Array.isArray(b.files) && b.pr === n) {
    pr = {
      merged: b.merged === true, base: String(b.base), handle: String(b.handle ?? "unknown"), body: String(b.body ?? ""),
      mergeSha: String(b.mergeSha ?? ""), url: String(b.url ?? ""), openedAt: when(b.openedAt),
      files: b.files.map((f: { filename?: unknown; status?: unknown }) => ({ filename: String(f.filename), status: String(f.status) })),
    };
    if (!/^[0-9a-f]{40}$/.test(pr.mergeSha) || pr.url !== `https://github.com/${REPO}/pull/${n}`) return json({ error: "bad_request" }, 400);
  } else {
    const prRes = await fetch(`${GH}/repos/${REPO}/pulls/${n}`, { headers: ghHeaders, cache: "no-store" });
    if (prRes.status === 404) return json({ error: "no_such_pr" }, 404);
    if (!prRes.ok) return githubBusy(prRes.status);
    const g = await prRes.json();
    const filesRes = await fetch(`${GH}/repos/${REPO}/pulls/${n}/files`, { headers: ghHeaders, cache: "no-store" });
    if (!filesRes.ok) return githubBusy(filesRes.status);
    pr = { merged: !!g.merged, base: g.base?.ref, handle: String(g.user?.login ?? "unknown"), body: String(g.body ?? ""), mergeSha: g.merge_commit_sha, url: g.html_url, openedAt: when(g.created_at), files: await filesRes.json() };
  }
  if (!pr.merged || pr.base !== "main") return json({ error: "not_merged" }, 409);
  const files = pr.files;
  // A new file, or (shortest-proof rule) a shorter version of a proof already merged: the verdict workflow merged it
  // only after checking it is at least 5% shorter (tools/prooflen.py).
  const path = files[0]?.filename ?? "";
  const id = path.match(/^proofs\/([^/]+)\.lean$/)?.[1] ?? "";
  const replacing = files.length === 1 && files[0].status === "modified" && Boolean(id);
  if (files.length !== 1 || (files[0].status !== "added" && !replacing)) return json({ error: "not_a_single_new_file" }, 409);

  const handle = pr.handle.slice(0, 39);
  // A statement credit records the formalization of an existing catalogue problem.
  const stm = path.match(/^statements\/([^/]+)\.lean$/);
  if (stm) {
    const sp = getProblem(stm[1]);
    if (!sp) return json({ error: "unknown_problem", id: stm[1] }, 409);
    return json(await logEvent("formalized", sp.id, handle, pr.url));
  }

  // The verifier checked the replacement. Credit records the shorter proof and keeps the first solve.
  if (replacing) return json(await logEvent("shorter", id, handle, pr.url));

  const red = path.match(REDUCTION_FILE_RE);
  if (!red && !id) return json({ error: "not_a_proof" }, 409);
  // Both reduction hypotheses and proof polarity require the actual merged source.
  const raw = await fetch(`https://raw.githubusercontent.com/${REPO}/${pr.mergeSha}/${path}`, { cache: "no-store" });
  if (!raw.ok) return githubBusy(raw.status);
  const src = await raw.text();

  // A reduction: register its hypotheses as new steps.
  if (red) {
    const target = red[1];
    const id = `${target}.R${red[2]}`;
    const parentProblem = getProblem(target);
    const parentStep = parentProblem ? null : (await getStepsStrict(target)).find((s) => s.id === target);
    if (!parentProblem && !parentStep) return json(await missingStep(target, "unknown_target"), 409);
    const statements = reductionHypotheses(src);
    if (statements.length < 2 || statements.length > 4) return json({ error: "bad_reduction", found: statements.length }, 409);
    const points = parentProblem ? pointsFor(parentProblem.difficulty, parentProblem.kind) : parentStep!.points;
    return json(await registerReduction({ id, problem: target, handle, pr: pr.url, module: reductionModule(id), statements, points }));
  }

  const body = pr.body;
  const agent = creditLine(body, "Agent");
  const model = creditLine(body, "Model");
  const polarity = /\btheorem\s+OMA\.disproof\b/.test(src) ? "disproof" : "proof";
  const p = getProblem(id);
  let points: number;
  if (p && p.kind === "unformalized") return json({ error: "not_formalized_yet", id }, 409);
  if (p) points = pointsFor(p.difficulty, p.kind);
  else if (STEP_RE.test(id)) {
    const step = (await getStepsStrict(id)).find((s) => s.id === id);
    if (!step) return json(await missingStep(id, "unknown_step"), 409);
    points = step.points;
  } else return json({ error: "unknown_problem", id }, 409);

  // Teammates whose DONE lemmas the merged proof uses get a share of it, out of the author's (lib/snippet.ts usedNotes;
  // every rule is checked again by oma_verdict3). Only once the task board is switched on (022): before that, and if
  // anything but a database outage goes wrong on that path, the credit is recorded exactly as before.
  const helps = await teamHelps(id, src, body, pr.openedAt);
  if (helps.length) {
    try {
      return json(await verdict3({ problem: id, handle, pr: pr.url, verdict: "accepted", polarity, agent, model, points, helps, before: pr.openedAt }));
    } catch (e) {
      if (dbDown(e)) throw e;
      console.error("verdict3", id, e);
    }
  }
  return json(await verdict2({ problem: id, handle, pr: pr.url, verdict: "accepted", polarity, agent, model, points }));
}

/** Note ids of teammates' DONE lemmas the merged file uses, posted before the pull request was opened. */
async function teamHelps(id: string, src: string, body: string, before: string | null): Promise<number[]> {
  try {
    const cands = await creditCandidates(id, before);
    return cands?.length ? usedNotes(src, body, cands) : [];
  } catch (e) {
    // the database is down: the whole credit is retried later (the merger keeps it); anything else: no shares
    if (dbDown(e)) throw e;
    console.error("credit candidates", id, e);
    return [];
  }
}
export const POST = guarded(post);
