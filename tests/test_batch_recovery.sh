#!/usr/bin/env bash
# Drive the batch census and shard selector with one lost receipt and one delivered verdict.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
python3 -I "$repo/tests/test_batch_artifacts.py"
python3 -I "$repo/tests/test_batch_handover.py"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
export FIXTURE=$scratch REPO=fixture/repo MAX_SHARDS=0
export SHARD=0 SHARDS=1 WS=$repo BC="$scratch/state" OUT="$scratch/state"
mkdir -p "$scratch/bin" "$scratch/prior"
export PATH="$scratch/bin:$PATH"
lost=$(printf '%040d' 1)
reviewed=$(printf '%040d' 2)
queued=$(printf '%040d' 3)
old=$(( $(date +%s) - 86400 ))
now=$(date +%s)
printf '1\t%s\t%s\n2\t%s\t%s\n3\t%s\t%s\n' "$lost" "$old" "$reviewed" "$old" "$queued" "$old" > "$scratch/prior/done.tsv"
date -u +%FT%TZ > "$scratch/prior/cursor"
touch "$scratch/prior/rej.tsv" "$scratch/prior/verdicts.jsonl"
(cd "$scratch/prior" && zip -q "$scratch/prior.zip" done.tsv rej.tsv verdicts.jsonl cursor)
printf 'b1-%s.3\nb2-%s.3\nb3-%s.3\npr.2.%s\n' "${lost:0:12}" "${reviewed:0:12}" "${queued:0:12}" "$reviewed" > "$scratch/markers"
printf '99\t%s\t1\trun\tdate\tsuccess\tcheck-proof #3\n' "$queued" > "$scratch/queue"
cat > "$scratch/bin/gh" <<'MOCK'
#!/bin/sh
case "$*" in
  *'artifacts?name=bcensus'*) printf '1\t42\n' ;;
  *'actions/runs/42 '*) echo 42 ;;
  *'artifacts/1/zip') cat "$FIXTURE/prior.zip" ;;
  *'branches/merger-state '*) printf '%040d\t%s\n' 1 "$SAVED" ;;
  *'contents/done.list?'*) cat "$FIXTURE/markers" ;;
  *'contents/queue.tsv?'*) [ "${NO_QUEUE:-0}" = 0 ] && cat "$FIXTURE/queue" ;;
  *'check-proof.yml/runs?'*|*'search/issues?'*) exit 0 ;;
  *) echo "unexpected API request $*" >&2; exit 1 ;;
esac
MOCK
chmod +x "$scratch/bin/gh"
export SAVED
SAVED=$(date -u -d "@$((now - 3600))" +%FT%TZ)
bash "$repo/tools/batch_census.sh"
[[ ! -s "$BC/recheck.tsv" ]]
SAVED=$(date -u -d "@$now" +%FT%TZ)
NO_QUEUE=1 bash "$repo/tools/batch_census.sh"
[[ ! -s "$BC/recheck.tsv" ]]
bash "$repo/tools/batch_census.sh"
[[ $(cat "$BC/recheck.tsv") = "$(printf '1\t%s\t%s' "$lost" "$old")" ]]
[[ $(cat "$BC/reviewed.tsv") = "$(printf '2\t%s' "$reviewed")" ]]

printf '1\t%s\tm1\n2\t%s\tm2\n' "$lost" "$reviewed" > "$BC/open.txt"
printf 'm1\t%s\t1\t1\tstatements/a.lean\t1\nm2\t%s\t2\t1\tstatements/b.lean\t1\n' "$lost" "$reviewed" > "$BC/meta.tsv"
sed '/^case "$CMD" in/,$d' "$repo/tools/batch_check.sh" > "$scratch/shard.sh"
source "$scratch/shard.sh"
declare -A LANE_ITEM=()
[[ $(pick 2) = "1 $lost m1" ]]
mkdir "$BC/result"
echo '{"verdict":"rejected","reason":"fixture rejection"}' > "$BC/result/verdict.json"
record "$BC/result" 1 m1 "$lost"
jq -e --arg head "$lost" '.pr == 1 and .head == $head and .rechecked and .verdict == "rejected"' "$BC/verdicts.jsonl" >/dev/null
[[ -z $(pick 2) ]]
echo 'Only the lost decision was checked again, and the new receipt drained it.'

# The discovery step fetches only unseen, eligible merge refs. A different
# revision of the same PR and an undelivered batch receipt still need review.
(
  mkdir -p "$scratch/offline"
  printf '#!/bin/sh\nexit 0\n' > "$scratch/offline/git"
  chmod +x "$scratch/offline/git"; export PATH="$scratch/offline:$PATH"
  : > "$BC/meta.tsv"
  printf '1 %s m1\n2 %s m2\n2 %s m3\n3 %s m4\n4 %s m5\n' \
    "$lost" "$reviewed" "$lost" "$queued" "$lost" > "$BC/open.txt"
  printf '3\t%s\twhen\n' "$queued" > "$BC/rej.tsv"
  printf 'm5\t%s\t1\t1\tstatements/seen.lean\t1\n' "$lost" > "$BC/meta.tsv"
  describe
  printf '1 %s m1\n2 %s m3\n' "$lost" "$lost" > "$BC/expected"
  cmp "$BC/expected" "$BC/new.txt"
  mv "$BC/reviewed.tsv" "$BC/saved-reviewed"
  describe
  printf '1 %s m1\n2 %s m2\n2 %s m3\n' "$lost" "$reviewed" "$lost" > "$BC/expected"
  cmp "$BC/expected" "$BC/new.txt"
)

# Two shards exchange only complete, unambiguous file routes. Even on a
# consumer, pick() sees only metadata derived from that shard's own Git refs.
(
  export PATH="$scratch/offline:$PATH"
  m1=$(printf '%040d' 11); m2=$(printf '%040d' 12)
  path=proofs/a.lean
  own=$(python3 -I -c 'import sys,zlib;print(zlib.crc32(sys.argv[1].encode())%2)' "$path")
  other=$((1-own))
  printf '%s\t%s\t2\t1\t%s\t1\n' "$m1" "$lost" "$path" > "$BC/meta.tsv"
  printf '%s\t%s\t2\t1\t%s\t1' "$m2" "$lost" "$path" >> "$BC/meta.tsv"
  python3 -I "$repo/tools/batch_routes.py" publish "$BC/meta.tsv" "$BC/routes.tsv" "$own" 2
  printf '%s\t%s\t%s\n' "$m1" "$lost" "$path" > "$BC/expected"
  cmp "$BC/expected" "$BC/routes.tsv"
  python3 -I "$repo/tools/batch_routes.py" load "$BC/routes.tsv" "$BC/other_routes.tsv" "$own" 2
  [[ ! -s "$BC/other_routes.tsv" ]]
  python3 -I "$repo/tools/batch_routes.py" load "$BC/routes.tsv" "$BC/other_routes.tsv" "$other" 2
  printf '%s\t%s\n' "$m1" "$lost" > "$BC/expected"; cmp "$BC/expected" "$BC/other_routes.tsv"
  : > "$BC/meta.tsv"; : > "$BC/rej.tsv"; : > "$BC/reviewed.tsv"
  printf '1 %s %s\n2 %s %s\n3 %s %s\n' "$lost" "$m1" "$queued" "$m1" "$lost" "$m2" > "$BC/open.txt"
  describe
  tail -n +2 "$BC/open.txt" > "$BC/expected"; cmp "$BC/expected" "$BC/new.txt"
  printf '%s\t%s\tproofs/other.lean\n' "$m1" "$lost" >> "$BC/routes.tsv"
  python3 -I "$repo/tools/batch_routes.py" load "$BC/routes.tsv" "$BC/other_routes.tsv" "$other" 2
  [[ ! -s "$BC/other_routes.tsv" ]]
  describe; cmp "$BC/open.txt" "$BC/new.txt"
)

# A green individual check only changes the order of fresh picks on the trial shards.
# Two filings for the same file still compete in filing order, even when the later one is new.
(
  path1=$(python3 -I -c 'import zlib; print(next(p for i in range(2000) if zlib.crc32((p := f"proofs/a{i}.lean").encode()) % 64 == 32))')
  path2=$(python3 -I -c 'import zlib; print(next(p for i in range(2000) if zlib.crc32((p := f"proofs/b{i}.lean").encode()) % 64 == 32))')
  head1=$(printf '%040d' 11); head2=$(printf '%040d' 12); head3=$(printf '%040d' 13)
  url=https://github.com/fixture/repo/actions/runs/99
  printf '99\t%s\t1\t%s\tdate\tsuccess\tcheck-proof #11\t\n' "$head1" "$url" > "$scratch/queue"
  printf '99\t%s\t1\t%s\tdate\tfailure\tcheck-proof #12\t\n' "$head2" "$url" >> "$scratch/queue"
  printf '99\t%s\t1\t%s\tdate\tsuccess\tbatch #13\t\n' "$head3" "$url" >> "$scratch/queue"
  printf '99\t%s\t1\twrong-repo\tdate\tsuccess\tcheck-proof #12\t\n' "$head2" >> "$scratch/queue"
  bash "$repo/tools/batch_census.sh"
  printf '%s\n11\t%s\n' "$now" "$head1" > "$scratch/expected-green"
  cmp "$BC/green-queue.tsv" "$scratch/expected-green"
  export BATCH_CENSUS="$OUT"
  SHARD=32; SHARDS=64
  printf '11 %s m1\n12 %s m2\n13 %s m3\n' "$head1" "$head2" "$head3" > "$BC/open.txt"
  printf 'm1\t%s\t1\t1\t%s\t1\nm2\t%s\t2\t1\t%s\t1\nm3\t%s\t3\t1\t%s\t1\n' "$head1" "$path1" "$head2" "$path2" "$head3" "$path1" > "$BC/meta.tsv"
  [[ $(pick 0) == "12 $head2 m2" ]]
  [[ $(pick 2) == "11 $head1 m1" ]]
  LANE_ITEM[1]="12 $head2 m2"
  [[ $(pick 1) == "11 $head1 m1" ]]
  unset 'LANE_ITEM[1]'
  printf '12\t%s\n' "$head2" >> "$BC/green-queue.tsv"
  [[ $(pick 0) == "11 $head1 m1" ]]
  printf '%s\n11\t%s\n' "$now" "$head3" > "$BC/green-queue.tsv"
  [[ $(pick 0) == "11 $head1 m1" ]]
  printf '%s\n11\t%s\n' "$old" "$head1" > "$BC/green-queue.tsv"
  [[ $(pick 0) == "11 $head1 m1" ]]
  NO_QUEUE=1 bash "$repo/tools/batch_census.sh"
  [[ ! -s "$BC/green-queue.tsv" ]]
  [[ $(pick 0) == "11 $head1 m1" ]]
)

# An unavailable pinned commit sends only its chunk through named refs. A ref
# that moved during either fetch is never described as the earlier merge.
(
  remote="$scratch/remote"; WS="$scratch/fetcher"; SHARDS=8; SHARD=0
  git init -q "$remote"; git init -q "$WS"
  git -C "$remote" config user.name Replay; git -C "$remote" config user.email replay@example.com
  git -C "$remote" commit -q --allow-empty -m base
  git -C "$remote" checkout -q -b submitted
  mkdir "$remote/proofs"; echo proof > "$remote/proofs/example.lean"
  git -C "$remote" add proofs && git -C "$remote" commit -qm submission
  head=$(git -C "$remote" rev-parse HEAD)
  git -C "$remote" checkout -q --detach HEAD^
  git -C "$remote" merge -q --no-ff submitted -m merge
  merged=$(git -C "$remote" rev-parse HEAD)
  git -C "$remote" update-ref refs/pull/10/merge "$merged"
  git -C "$remote" update-ref refs/pull/11/merge "$merged"
  git -C "$WS" remote add origin "file://$remote"
  : > "$BC/meta.tsv"; : > "$BC/rej.tsv"; : > "$BC/reviewed.tsv"; : > "$BC/other_routes.tsv"
  printf '10 %s %s\n' "$head" "$merged" > "$BC/open.txt"
  describe
  [[ $(git -C "$WS" rev-parse refs/oma/m/10) = "$merged" ]]
  cut -f1,2,4,5,6 "$BC/meta.tsv" > "$BC/actual"
  printf '%s\t%s\t1\tproofs/example.lean\t1\n' "$merged" "$head" > "$BC/expected"
  cmp "$BC/expected" "$BC/actual"
  git -C "$WS" update-ref -d refs/oma/m/10
  : > "$BC/meta.tsv"
  absent=$(printf '%040d' 999)
  printf '11 %s %s\n' "$head" "$absent" >> "$BC/open.txt"
  describe
  [[ $(git -C "$WS" rev-parse refs/oma/m/10) = "$merged" && $(git -C "$WS" rev-parse refs/oma/m/11) = "$merged" ]]
  [[ $(cat "$BC/new_m.txt") = "$merged" ]]
  cut -f1,2,4,5,6 "$BC/meta.tsv" > "$BC/actual"; cmp "$BC/expected" "$BC/actual"
  # One interrupted tree read must not turn the first file of a two-file PR
  # into a reusable route. Other complete diffs and the later retry survive.
  git -C "$remote" checkout -q submitted
  echo second > "$remote/proofs/second.lean"
  git -C "$remote" add proofs/second.lean && git -C "$remote" commit -qm second
  two_head=$(git -C "$remote" rev-parse HEAD)
  git -C "$remote" checkout -q --detach "$merged^1"
  git -C "$remote" merge -q --no-ff submitted -m two
  two_merge=$(git -C "$remote" rev-parse HEAD)
  git -C "$remote" update-ref refs/pull/12/merge "$two_merge"
  printf '10 %s %s\n12 %s %s\n' "$head" "$merged" "$two_head" "$two_merge" > "$BC/open.txt"
  : > "$BC/meta.tsv"
  git() {
    if [[ " $* " != *" diff-tree "* ]]; then command git "$@"; return; fi
    local pairs; pairs=$(cat)
    if grep -q "^$two_merge " <<< "$pairs"; then
      command git "$@" <<< "$(grep "^$two_merge " <<< "$pairs")" | sed -n '1,2p'
      return 1
    fi
    command git "$@" <<< "$pairs"
  }
  describe
  cut -f1,2,4,5,6 "$BC/meta.tsv" > "$BC/actual"; cmp "$BC/expected" "$BC/actual"
  unset -f git
  describe
  [[ $(awk -F'\t' -v m="$two_merge" '$1 == m {print $4}' "$BC/meta.tsv") == 2 ]]
  python3 -I "$repo/tools/batch_routes.py" publish "$BC/meta.tsv" "$BC/routes.tsv" 0 1
  [[ $(cut -f1 "$BC/routes.tsv") == "$merged" ]]

)

# A terminal receipt can precede a batch result for the same revision. A cold
# runner still hydrates the result for legacy rows restored from its checkpoint.
(
  export ROOT="$scratch/batch-reader" START=0 FLOOR=0
  mkdir -p "$ROOT/bin" "$ROOT/base/tools" "$ROOT/batchv/art" "$ROOT/done"
  date +%s > "$ROOT/batchv/last_full"
  cat > "$ROOT/bin/gh" <<'MOCK'
#!/bin/sh
case "$2" in
  *'actions/artifacts?per_page='*) printf '24\tbv-0\t42\n' ;;
  *'actions/runs/42') echo 'https://github.com/fixture/repo/actions/runs/42' ;;
  *) exit 1 ;;
esac
MOCK
  printf '#!/bin/sh\ncat "$ROOT/refs"\n' > "$ROOT/bin/git"
  chmod +x "$ROOT/bin/"*
  export PATH="$ROOT/bin:$PATH"
  for n in 10 11 12; do
    printf '%s\trefs/pull/%s/head\n' "$reviewed" "$n"
    printf '%s\trefs/pull/%s/merge\n' "$queued" "$n"
  done > "$ROOT/refs"
  for n in 10 11 12; do
    printf '{"pr":%s,"head":"%s","t":1,"verdict":"accepted"}\n' "$n" "$reviewed"
  done > "$ROOT/batchv/art/24.jsonl"
  touch "$ROOT/done/pr.10.$reviewed" "$ROOT/done/pr.12.$lost"
  read_batch() { bash "$repo/tools/batch_verdicts.sh"; }
  read_batch > "$ROOT/rows"
  [[ $(cut -f7 "$ROOT/rows") == $'batch #11\nbatch #12' ]]
  for n in 10 11 12; do
    dest="$ROOT/batch/b$n-${reviewed:0:12}"
    [[ $(cat "$dest/pr.txt") == "$n" ]]
    jq -e '.verdict == "accepted"' "$dest/verdict.json" > /dev/null
  done
  [[ ! -e "$ROOT/done/b10-${reviewed:0:12}.3" ]]
  dest="$ROOT/batch/b11-${reviewed:0:12}"
  # Hard links expose both a redundant replacement and an in-place partial write.
  ln "$dest/verdict.json" "$ROOT/old-verdict"
  read_batch > "$ROOT/repeated"
  cmp "$ROOT/rows" "$ROOT/repeated"
  [[ "$dest/verdict.json" -ef "$ROOT/old-verdict" ]]
  sed 's/"accepted"/"fault"/' "$ROOT/batchv/art/24.jsonl" > "$ROOT/changed"
  mv "$ROOT/changed" "$ROOT/batchv/art/24.jsonl"
  read_batch > "$ROOT/rows"
  jq -e '.verdict == "fault"' "$dest/verdict.json" > /dev/null
  jq -e '.verdict == "accepted"' "$ROOT/old-verdict" > /dev/null
)

# The PR's merge base already has its reduction, but the sandbox was prepared
# from older main. Keep the exact head eligible and test the fresh tree again.
(
  WS="$scratch/stale-checkout"; BC="$scratch/prerequisite-state"; W="$BC/work"
  mkdir -p "$W/root" "$BC" && touch "$BC/done.tsv" "$BC/verdicts.jsonl"
  git init -q -b main "$WS"
  git -C "$WS" config user.name Replay; git -C "$WS" config user.email replay@example.com
  git -C "$WS" commit -qm start --allow-empty
  stale=$(git -C "$WS" rev-parse HEAD)
  mkdir -p "$WS/reductions" "$WS/statements"
  dep=reductions/sample.R1.lean
  echo reduction > "$WS/$dep"; echo statement > "$WS/statements/sample.lean"
  git -C "$WS" add . && git -C "$WS" commit -qm prerequisites
  base=$(git -C "$WS" rev-parse HEAD)
  git -C "$WS" switch -qc submission
  mkdir "$WS/proofs"; echo proof > "$WS/proofs/sample.R1.H2.lean"
  git -C "$WS" add proofs && git -C "$WS" commit -qm proof
  head=$(git -C "$WS" rev-parse HEAD)
  git -C "$WS" checkout -q --detach "$base"
  git -C "$WS" merge -q --no-ff submission -m merge
  merge=$(git -C "$WS" rev-parse HEAD)
  git clone -q --bare "$WS" "$scratch/prerequisites.git"
  git -C "$WS" remote add origin "file://$scratch/prerequisites.git"
  git -C "$WS" checkout -q --detach "$stale"
  reject() {
    printf '%s' "$1" > "$W/file"
    jq -n --arg dep "$2" '{verdict:"rejected",reason:"missing prerequisite",missingPrerequisite:$dep}' > "$W/verdict.json"
  }
  # Use prepare() to write the path exactly as it will appear on a real worker.
  mkdir -p "$WS/tools" "$WS/data" "$WS/reductions" "$WS/statements"
  (
    cp() { return 1; }
    prepare "$W" 11 "$merge"
    jq -e '.verdict == "fault"' "$W/verdict.json" >/dev/null
  )
  if prepare "$W" 11 "$merge"; then echo "expected a sandbox check" >&2; exit 1; fi
  jq -n --arg dep "$dep" '{verdict:"rejected",reason:"missing prerequisite",missingPrerequisite:$dep}' > "$W/verdict.json"
  record "$W" 11 "$merge" "$head"
  [[ $RECORDED == 0 && ! -s "$BC/done.tsv" && ! -s "$BC/verdicts.jsonl" && -f "$WS/$dep" ]]
  # The retry still has to pass. Any new compile rejection records the usual result.
  printf '{"verdict":"rejected","reason":"does not compile"}\n' > "$W/verdict.json"
  record "$W" 11 "$merge" "$head"
  [[ $RECORDED == 1 ]]; jq -e '.head == $h and .reason == "does not compile"' --arg h "$head" "$BC/verdicts.jsonl" >/dev/null
  reject proofs/sample.lean statements/sample.lean
  record "$W" 12 "$merge" "$head"; [[ $RECORDED == 0 ]]
  reject proofs/other.lean statements/other.lean
  record "$W" 13 "$merge" "$head"; [[ $RECORDED == 1 ]]
  reject proofs/other.lean "$dep"
  record "$W" 14 "$merge" "$head"; [[ $RECORDED == 1 ]]
  # A removal on current main is authoritative. A failed refresh is a bounded checker fault.
  git --git-dir="$scratch/prerequisites.git" update-ref refs/heads/main "$stale"
  git -C "$WS" checkout -q --detach "$stale"
  reject proofs/sample.R1.H2.lean "$dep"
  record "$W" 15 "$merge" "$head"; [[ $RECORDED == 1 ]]
  git -C "$WS" remote set-url origin "file://$scratch/missing-remote"
  for attempt in 1 2 3; do record "$W" 16 "$merge" "$head"; done
  tail -1 "$BC/verdicts.jsonl" | jq -e '.pr == 16 and .verdict == "fault"' >/dev/null
)
