# Erdős Problem #1188 (JSP-000993) — Pure-Mathlib Lean 4 Verification (`FtpEvalBench.E1188`)

Companion MathDB auto-verification repository for **Erdős Problem #1188** (`JSP-000993` — *Minimal Distinct Covering Systems*, proposed 1952, resolved asymptotically by Hunter–Sawhney 2026 and Martins 2026, `arXiv:2604.04195`).

- **Pure Mathlib (`0 sorry`, `0 admit`, `0 custom axiom`, `0 meta/opaque`)**: `#print axioms Submission.solution` depends solely on `[propext, Classical.choice, Quot.sound]`.
- **MathDB Official Entry Point**: Root `Submission.lean` imports `FtpEvalBench.E1188` and exports `theorem Submission.solution : Problem.Target`.
- **Primary Archive**: Companion to [`Drag0ndddd1118/jsp-000993-formalization`](https://github.com/Drag0ndddd1118/jsp-000993-formalization) (frozen at commit `ce96df4356f35fa9d5622c60c68d517f1c48e57a`).
