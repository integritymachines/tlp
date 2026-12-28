# TLP compilation baseline — repair candidate (2026-12-11)

**Ambition** Obtain a reproducible Lean build of the reconstruction while preserving the statements under review.

**State · 2026-12-28** The [L1 build record](ledger.txt) supersedes the original static assessment. Under Lean and Mathlib v4.33.0 the uncapped run reported 671 errors and 233 warnings. The original source remains at the repository root.

## Steps

Proposed responsibilities follow the project strategy.

| Owner | Step | State |
|---|---|---|
| Builder | Resolve the reserved Π field name and the first dependent elimination failure. | Open |
| Builder | Rebuild the candidate and record the log with the pinned versions. | After repair |
| Independent reviewer | Inspect axioms, theorem parameters and correspondence with the written claims. | After a clean build |

[Build log](build_full.log) · [Manifest](lake-manifest.json) · [Strategy](../strategy.txt)

---

**Original static assessment** The initial repair pass could not run Lean. The subsequent L1 result is summarized above.

## Build on Windows (PowerShell)

Prerequisites: Git, elan/Lean installed and on PATH, network access to GitHub and Mathlib cache. See https://lean-lang.org/install/ if needed. Extract this archive into a separate directory, not over the existing project. Open PowerShell in that directory. Run:

```powershell
lean --version
lake update
lake exe cache get
lake build 2>&1 | Tee-Object -FilePath build.log
```

If the build succeeds, run:

```powershell
lake env lean Audit.lean 2>&1 | Tee-Object -FilePath audit.log
```

Alternatively, `./build.ps1` runs the full sequence and logs each Lake command, stopping at its first failure. If Windows blocks script execution, use the manual commands. Keep `lake-manifest.json` after resolution for reproducibility. If cache download fails, that is an environment failure, not a proof failure; preserve the log.

## Version decision

Lean and Mathlib v4.33.0 are a matching, released pair (https://github.com/leanprover-community/mathlib4/releases/tag/v4.33.0). Chosen provisionally because the uploaded single file does not specify a toolchain or Mathlib revision. This is not a claim that the original file was written against that version or that all its API names are compatible. Prefer an existing known original pin, if available. The project is version-pinned; transitive commits are resolved by `lake update`, not claimed to be already locked here.

## Patch scope

- Move `DefTable.defSyms` ahead of `DefTable`, retaining its public name and updating the nested helper reference.
- Introduce constructor/list-cell count `Expr.shapeSize`, a renaming-invariant termination measure. Keep the existing freshening equations, and add termination annotations to the definition and two downstream proofs. These proofs and equation lemmas require compiler confirmation.
- Replace six nondependent list-length conjuncts by dependent existential witnesses, making index bounds available in scope. Intended meaning is unchanged.
- Use a local ordinal successor helper and explicitly named dependent premises in `refEval`.
- Simplify D10's proof transports using proof irrelevance after substituting the form variable; elaboration remains to be tested.
- Remove the extra closing parenthesis in `phi_descB_uniq`.
- Replace the unverified `List.eraseDups_map_of_injective` name by a local lemma with a length-decreasing recursion. Verify its proof and BEq instances on the pinned version.
- Keep `LangInterface` universe polymorphic. Mathlib `Primcodable (α : Type u)` supports arbitrary universes.

The `IsTLPModel` axiom declaration and the entire abstract compiler/PreservationSpec/A11 bridge section are unchanged. No admissions, new axioms, or `partial`/`unsafe` definitions were added. `source.patch` documents every change. Source `TLP.lean` is the candidate renamed to the Lake module name.

## Remaining issues (do not confuse compilation with adequacy)

- Further parser, typeclass, termination, API drift, and proof-elaboration errors may remain. No claims are made about the count of errors.
- The current `expandDef` fuel appears semantically inadequate independently of compilation: `maxRank (.jNeg [.raw e]) = 0`, so `go 1` reaches `go 0 (.raw e)` and returns `none` even with no defined references. This is a concrete separate semantic defect; left unchanged for this baseline. Fixing it needs a well-founded measure that includes syntax traversal and rank-decreasing symbol expansion, with a correctness theorem.
- `Expr.freshenBinders` still relies on the offset being chosen to avoid collisions. This pass only changes the termination measure, not the hygiene algorithm or its preconditions.
- `RecordAlgebra` and `PreservationSpec` are abstract. `A11_of_computable_decider` remains conditional on computability and correctness. A successful build would not establish A11 or model existence.
- `Audit.lean` lists selected dependency checks and the conditional A11 statement. This script is also untested. `#print axioms` does not expose ordinary theorem parameters as extra axioms; inspecting the statement is necessary as well.

## Verification after repairs

Record a fresh build log, version and resolved manifest after repairs. Do not repair by adding `sorry` or weakening statements. First obtain a clean build; then inspect axiomatic dependencies and audit semantic fidelity.
