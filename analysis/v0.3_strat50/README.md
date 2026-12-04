# v0.3 STRAT-50 panel

This directory defines the reproducible 50-task evaluation panel for benchmark
v0.3.

## Frozen identity

| Field | Value |
|---|---|
| Benchmark version | `0.3` |
| Execution commit | `d46684dcaf04a8d24dabee3330df1aea517c3a54` |
| Lean | `4.31.0` |
| Full manifest | `benchmark-versions/v0.3.json` — 263 tasks |
| Task set | `sha256:ad4a77b5d7176edf532b7baab1a376df92416dee9ecd973eaffe3525bd88072b` |
| Environment | `sha256:c2b6593676b790a2ce3e0ba258b70438e286b809ff26811fe4099ff6d8dd897a` |
| Harness | `sha256:98bbe897aa65ec83d32d577a183cea1a21ba6122851048d4c591f3f55c10c729` |
| Panel | 50 tasks, seed 42, all 41 cases covered |
| Panel SHA-256 | `6921cc27d522ecbfd0798e9bca9251526f10923855cc28dde4b22507f92eaf25` |
| Recommended effort | `p4_normal`: 16 attempts, 120 tool calls |

The panel is a direct evaluation set. Its solve rate is not an unweighted
estimate of FULL-263 performance.

## Selection algorithm

`scripts/generate_stratified_panel.py` implements
`case-stratified-largest-remainder-sha256-v1`:

1. Group every v0.3 task by `case_id`.
2. Allocate one slot to every case, guaranteeing 41/41 case coverage.
3. Allocate the nine remaining slots proportionally to each case's remaining
   task count with the largest-remainder method.
4. Break allocation ties and rank tasks with SHA-256 over a versioned domain,
   seed 42, and the task reference.
5. Sort the selected task references lexicographically for stable execution order.

No runtime PRNG is used, so selection is stable across Python versions.

Regenerate it from the repository root:

```bash
python3 scripts/generate_stratified_panel.py \
  --manifest benchmark-versions/v0.3.json \
  --panel analysis/v0.3_strat50/panel.json \
  --metadata analysis/v0.3_strat50/panel-metadata.json \
  --size 50 \
  --seed 42
```

The command must reproduce the frozen panel hash above with no diff.

## Running a cohort

Create an immutable execution checkout at the manifest's declared source commit:

```bash
# Required for shallow or single-branch clones: fetch the frozen commit explicitly.
git fetch origin d46684dcaf04a8d24dabee3330df1aea517c3a54
git cat-file -e d46684dcaf04a8d24dabee3330df1aea517c3a54^{commit}
git worktree add --detach /tmp/benchmark-v0.3 \
  d46684dcaf04a8d24dabee3330df1aea517c3a54
```

Do not substitute the current `main` head: it may contain a different task set,
environment, or harness identity. The explicit fetch was verified from a fresh
`--single-branch` clone, where the commit is otherwise absent.

Run the controller from a checkout containing the v0.3 panel and current runner:

```bash
python3 scripts/run_strat50.py \
  --workdir /tmp/benchmark-v0.3 \
  --benchmark-head d46684dcaf04a8d24dabee3330df1aea517c3a54 \
  --benchmark-manifest benchmark-versions/v0.3.json \
  --panel analysis/v0.3_strat50/panel.json \
  --output results/v0.3-strat50/<cohort-id> \
  --model <exact-model-id> \
  --max-attempts 16 \
  --max-tool-calls 120
```

Provider-specific request-shape flags and protocol identity must be explicit in
the cohort provenance. Chat Completions, Responses, Anthropic Messages, and Chat
with provider reasoning-field replay are different cohorts.

## Campaign gate

Before a paid 50-task run:

1. Verify the exact provider model ID and capability response.
2. Send one minimal request in the campaign's actual request shape.
3. Run one verifier-backed Lean task canary under the intended protocol.
4. Record model, provider, protocol, request-shape policy, benchmark commit,
   task-set/environment/harness IDs, panel hash, and p4 budget.
5. Run tasks sequentially per model and serialize memory-heavy Lean verification.
6. Retry only `INFRA_INVALID`; never count infrastructure failures as model failures.
7. Publish only after 50 distinct terminal verifier verdicts belong exactly to
   this panel.

## v0.2 lifecycle

v0.2 remains immutable and reproducible at Lean 4.24. It is no longer a target
for new benchmark campaigns after the existing sweep closes.

Do not delete its manifest, panel, release artifacts, runner compatibility, or
toolchain pin: those are required to audit published v0.2 results. Product and
documentation defaults should point to v0.3; invoking v0.2 should require an
explicit version/commit selection and should never silently fall back from v0.3.

## Multi-Model Campaign Results (`p4_normal`, `reasoning_effort=low`)

Thirteen complete 50-task cohorts and one quota-blocked cohort (`kimi/k3-256k`) were evaluated on the frozen v0.3 STRAT-50 panel under `p4_normal` (`max_attempts=16`, `max_tool_calls=120`, `max_turns=50`) with `reasoning_effort="low"` (the three Mistral cohorts use provider-default sampling because the Mistral route rejects `reasoning_effort`). Across all evaluated models, **31 / 50 tasks (62.0%)** were solved by at least one model.

### Complete Cohorts (50/50 valid verifier verdicts, 0 `INFRA_INVALID`)

| Rank | Model | Solved | Valid Verdicts | Solve Rate | Total Tokens | Total Requests | Cum. Time (s) | Notes |
|---:|---|---:|---:|---:|---:|---:|---:|---|
| 1 | **`google/gemini-4-argon`** | **27** | 50/50 | **54.0%** | 3,280,792 | 475 | 13,134.5 | Evaluated on fixed harness (`a05b165` + `a8843ba`; pre-fix baseline was `20/50 = 40.0%`). |
| 1 (tie) | **`anthropic/claude-opus-5-5`** | **27** | 50/50 | **54.0%** | 4,666,790 | 502 | 9,835.3 | Evaluated on fixed harness (`a05b165` + `a8843ba`; pre-fix baseline was `8/50 = 16.0%`). |
| 3 | **`openai/gpt-6-astra`** | **23** | 50/50 | **46.0%** | 2,610,899 | 593 | 28,909.6 | Native provider route, evaluated on fixed harness. |
| 4 | **`openai/gpt-6.1-sol`** | **22** | 50/50 | **44.0%** | 2,180,066 | 560 | 24,340.0 | Native provider route (re-verified with skeleton theorem resolution). |
| 5 | **`muse-code/muse-wonder-1.0`** | **19** | 50/50 | **38.0%** | 3,625,999 | 531 | 10,883.9 | Muse Code subscription route (`muse_code_subscription`). |
| 6 | **`openai/gpt-6-luna`** | **12** | 50/50 | **24.0%** | 2,150,310 | 596 | 17,743.4 | Native provider route. |
| 6 (tie) | **`zai/glm-5.3`** | **12** | 50/50 | **24.0%** | 3,741,342 | 702 | 16,994.3 | Native provider route. |
| 8 | **`muse-spark-1.3`** | **11** | 50/50 | **22.0%** | 4,333,453 | 690 | 19,451.3 | Unified 50/50 cohort across 35 preserved `muse/muse-spark-1.3` tasks (9 solved) and 15 `muse-code/muse-spark-1.3` subscription tasks (2 solved). |
| 8 (tie) | **`minimax/MiniMax-M4`** | **11** | 50/50 | **22.0%** | 5,625,696 | 687 | 23,819.9 | Orb routing API (`orb_routing`), `p4_normal`. |
| 10 | **`xai/grok-4.7`** | **9** | 50/50 | **18.0%** | 2,792,065 | 443 | 10,495.9 | Native provider route. |
| 11 | **`mistral/mistral-small-latest`** | **4** | 50/50 | **8.0%** | 2,218,522 | 428 | 13,193.7 | Provider-default sampling (the Mistral route rejects `reasoning_effort`). |
| 12 | **`mistral/mistral-medium-latest`** | **3** | 50/50 | **6.0%** | 2,675,100 | 488 | 11,087.8 | Provider-default sampling (the Mistral route rejects `reasoning_effort`). |
| 13 | **`mistral/labs-leanstral-1-5-1`** | **2** | 50/50 | **4.0%** | 3,269,160 | 547 | 6,683.5 | Provider-default sampling (the Mistral route rejects `reasoning_effort`). |

### Quota-Blocked Cohorts

| Model / Route | Status | Valid Verdicts | Solved | Genuine Fail | Solve Rate (Valid) | Solve Rate (/50) | Total Tokens | Notes |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `kimi/k3-256k` | `stopped_quota_exhausted` | 0/50 | **0** | 0 | 0.00% | 0.00% | 0 | Blocked by upstream Kimi 7-day weekly quota limit (`HTTP 403/429`). |

### Committed Campaign Artifacts

- [`leaderboard.json`](./leaderboard.json) — machine-readable v0.3 STRAT-50 leaderboard, solved task lists per model, and union of solved tasks (`31/50`).
- [`summary.json`](./summary.json) — per-model aggregate metrics and lane status.
- [`results.json`](./results.json) — deduplicated per-task outcomes across evaluated models (with per-task `provider_model` and `route_label` provenance).
- Two `mistral/mistral-medium-latest` runs (`paladin_votes/.../both_matches_independent_claims`, `uniswap_v2/.../swap_sets_reserve1`) were first classified `INFRA_INVALID` because the 120 s verifier check timed out under machine load. Their submitted proofs were re-verified on an idle machine with a 900 s timeout and fail with Lean errors, so they count as `GENUINE_FAIL` (see `reverification_note` in their `run.json`).
- [`results_muse_code_subscription.json`](./results_muse_code_subscription.json) — subscription route records for `muse-code/muse-spark-1.3` and `muse-code/muse-wonder-1.0`.
