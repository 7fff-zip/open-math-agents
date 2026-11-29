#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
source "$repo/tools/merger_step_read.sh"
ROOT=$(mktemp -d); export ROOT
trap 'rm -rf "$ROOT"' EXIT
cd "$ROOT"
mkdir -p base/.github base_1/tools done
export OMA_TOKEN_FILE="$ROOT/installation" REPO=owner/repo
echo fixture > "$OMA_TOKEN_FILE"
policy=base/.github/merger-step-reads
echo 'shadow 1 4102444800' > "$policy"
now=$(date +%s)
step_read_budget "$now" 9900 10000 "$((now+1800))" 100
[[ $(step_read_mode 1) == shadow ]] && ! step_read_mode 2
# A small allowance, incomplete sample or changed installation credential falls back.
step_read_budget "$now" 500 1000 "$((now+1800))" 500; [[ ! -e step-read-until ]]
step_read_budget "$((now+15))" 9900 10000 "$((now+1800))" 100; [[ ! -e step-read-until ]]
unset STEP_READ_PAUSE
step_read_budget "$now" 9900 10000 "$((now+1800))" 99; [[ ! -e step-read-until ]]
unset STEP_READ_PAUSE
step_read_budget "$now" 9900 10000 "$((now+1800))" 100
echo replacement > new-token; mv new-token "$OMA_TOKEN_FILE"; ! step_read_mode 1
step_read_budget "$now" 9900 10000 "$((now+1800))" 100
touch budget_low; ! step_read_mode 1; rm budget_low

head=0123456789abcdef0123456789abcdef01234567
url=https://github.com/owner/repo/actions/runs/100
jq -n --arg head "$head" --arg url "$url" '
  def full($rows): {pageInfo:{hasNextPage:false},totalCount:($rows|length),nodes:$rows};
  {data:{resource:{__typename:"WorkflowRun",databaseId:100,url:$url,runAttempt:1,event:"pull_request",displayTitle:"check-proof #7",
    file:{path:".github/workflows/check-proof.yml"},workflow:{resourcePath:"/owner/repo/actions/workflows/check-proof.yml"},
    checkSuite:{status:"COMPLETED",conclusion:"SUCCESS",app:{slug:"github-actions"},repository:{nameWithOwner:"owner/repo"},
      commit:{oid:$head},checkRuns:full([{name:"check",status:"COMPLETED",conclusion:"SUCCESS",
        steps:full([{name:"Fail unless accepted",status:"COMPLETED",conclusion:"SUCCESS"}])}])}}}}' > original.json

gh() {
  if [[ $1 == api && $2 == graphql ]]; then
    echo graph >> "$ROOT/calls"; cat "$ROOT/response.json"
  elif [[ $1 == api && $2 == repos/owner/repo/actions/runs/100/jobs ]]; then
    echo rest >> "$ROOT/calls"; cat "$ROOT/rest-result"
  elif [[ $1 == run && $2 == download ]]; then
    echo artifact >> "$ROOT/calls"; local destination="${!#}"
    mkdir -p "$destination"; echo 7 > "$destination/pr.txt"; echo '{"verdict":"rejected"}' > "$destination/verdict.json"
  else return 1
  fi
}
export -f gh
cp original.json response.json
verified_workflow_step 100 "$head" 'check-proof #7'
for change in \
    '.errors=[{message:"partial"}]' '.data.resource=null' '.data.resource.databaseId=101' \
    '.data.resource.runAttempt=2' '.data.resource.event="push"' '.data.resource.displayTitle="other"' \
    '.data.resource.file.path="other"' '.data.resource.workflow.resourcePath="other"' \
    '.data.resource.checkSuite.commit.oid="other"' '.data.resource.checkSuite.repository.nameWithOwner="other"' \
    '.data.resource.checkSuite.app.slug="other"' '.data.resource.checkSuite.conclusion="FAILURE"' \
    '.data.resource.checkSuite.checkRuns.pageInfo.hasNextPage=true' '.data.resource.checkSuite.checkRuns.totalCount=2' \
    '.data.resource.checkSuite.checkRuns.nodes[0].steps.totalCount=2' '.data.resource.checkSuite.checkRuns.nodes[0].status="SKIPPED"' \
    '.data.resource.checkSuite.checkRuns.nodes[0].steps.nodes[0].name="other"'; do
  jq "$change" original.json > response.json
  if verified_workflow_step 100 "$head" 'check-proof #7'; then echo "unexpected acceptance for $change" >&2; exit 1; fi
done

# Run the production selector through artifact setup and its normal worker call.
sed -n '/^verdict() {/,/^}/p' "$repo/tools/merger_loop.sh" > verdict.sh
source verdict.sh
cat > base_1/tools/verdict_one.sh <<'WORKER'
jq -r .verdict artifact/verdict.json > "$ROOT/observed"
echo 'Tphases=pr=0 end=0'
WORKER
check() {
  local attempt=$1 rest=$2 expected=$3 reads=$4
  rm -f done/pr.*; : > calls; echo "$rest" > rest-result
  (set +e; verdict 100 "$head" "$attempt" "$url" 0 1 success 'check-proof #7' '') >/dev/null
  [[ $(cat observed) == "$expected" && $(paste -sd, calls) == "$reads" ]]
}
cp original.json response.json
check 1 0 rejected graph,rest,artifact
check 1 1 accepted graph,rest
echo 'use 1 4102444800' > "$policy"
check 1 0 accepted graph
jq '.data.resource.checkSuite.checkRuns.nodes[0].steps.nodes[0].conclusion="FAILURE"' original.json > response.json
check 1 0 rejected graph,rest,artifact
check 1 1 accepted graph,rest
check 2 0 rejected rest,artifact
echo 'use 1 1000000000' > "$policy"
check 1 0 rejected rest,artifact
rm -f "$policy"
check 1 1 accepted rest
echo 'Passed bounded workflow step verification, budget and ordinary fallback.'
