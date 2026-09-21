# Provenance and model disclosure

## Current development

The maintainer requested a namespace `ScoRe` formalization for countably infinite vocabularies, almost-surely finite stopping times, unbiasedness of SCOPE and REACH, Rao–Blackwellization, and a variance proof that uses Rao–Blackwellization. The maintainer confirmed both sampling-law termination assumptions and the almost-sure no-tie assumption, and designated all six paper authors as project authors.

**Astra** is the model used for this Codex session. One primary agent performed the work; no subagent, other model, or external proof-generation service was invoked. Lean and Mathlib served as deterministic checking tools.

The user explicitly asked for the existing formalizations to be examined. Public prior proof code was reused and adapted, as detailed below.

## Existing proof material

The public [Formalized SCOPE and REACH estimators mission](https://prove2.me/missions/Formalized_SCOPE_and_REACH_estimators) contains accepted submissions by `burkh4rt` (Michael C. Burkhart), licensed under Apache-2.0. Their precise source records and SHA-256 hashes are in `reports/reference-sources.json`.

- `ScoRe/Support.lean` adapts the common supporting development contained in accepted SCOPE submission **1e959544-ad86-4de3-b65c-ed6246941dbf**. The proof architecture, many lemmas and substantial tactic text are reused. Changes include namespace and definition integration, simplified duplicate rewrites, and removal of the old moment-expansion variance-comparison route.
- `ScoRe/Results.lean` adapts the public unbiasedness arguments and the conditional-expectation characterization in accepted Rao–Blackwell submission **71dd4a40-7190-4989-8ab8-b39525799083**. Its main statements explicitly include `Infinite V`.
- `ScoRe/Definitions.lean` was assembled for this package from the paper and the mission's inspected statements and readbacks. Its stopped-list, weighted-law, and Bernoulli-pool design follows that mission.
- `ScoRe/Stopping.lean` supplies the explicit natural-prefix filtration and a proof of Mathlib's `IsStoppingTime` property.
- `ScoRe/Variance.lean` supplies the requested route through the checked Rao–Blackwell identity and Mathlib's law of total variance, including the marginal-law and variance-transfer arguments. It does not invoke the reference's direct second-moment variance bound.
- `ScoRe/Bridge.lean` gives the equal-probabilities argument and adds a checked `IdentDistrib` statement for the one-sample indicators.
- The statement module, metadata, documentation, checks, and packaging were prepared in this session.

The prior Prove2Me proof-generation model is not established by the downloaded accepted-source records. Their readback metadata says “GPT-6 (Codex independent sub-agent)”, which identifies a readback reviewer, not necessarily the proof generator. Accordingly, the package does not assign a specific generating model to the reused proofs.

## Review and checking

The agent inspected arXiv version 2, the current Palomar submission instructions and mechanical policy, the mission description, all five accepted mission proof files, and the finite-horizon predecessor. Source references are versioned or identified by submission UUID where possible. The new statement file is compared with the solution, and proof axioms are audited; exact results are recorded in `reports/VERIFICATION.md`.

Human input in this session settled scope, hypotheses, authorship, and maintenance. On 2026-09-21, M.C.B. confirmed that he personally read the definitions and theorem statements of this repository. The metadata records this human review as author verification. Independent peer review and Palomar's mechanical and editorial review are separate, future actions.

## Submission support material

The bundled metadata schema is the official [formalization.yaml v0.4 schema](https://github.com/mathlib-initiative/formalization.yaml/blob/main/schema/v0.4.schema.json), retrieved on 2026-09-21. `scripts/landrun-wrapper.sh` was copied from [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/scripts/landrun-wrapper.sh) on the same date. Both projects use Apache-2.0 and are credited in `NOTICE`. The CI setup follows the template's pinned action examples; it has not yet run on a hosted Linux runner. The locally checked tool revisions and the separate Linux verification procedure are recorded in `reports/VERIFICATION.md`.
