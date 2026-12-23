import FtpEvalBench.E1188
import JSP993

namespace Submission

open scoped Classical

private lemma coveringSystemsUpTo_eq (x : ℕ) :
    (Problem.ClassesUpTo x).powerset.filter Problem.IsMinimalDistinctCoveringSystem =
      JSP993.coveringSystemsUpTo x := by
  ext S
  rw [Finset.mem_filter, Finset.mem_powerset, JSP993.mem_coveringSystemsUpTo]
  constructor
  · rintro ⟨hsub, _, hdist, hcov, hmin⟩
    refine ⟨?_, ?_, hcov, hmin⟩
    · intro c hc
      exact JSP993.mem_allClassesUpTo.mp (hsub hc)
    · intro c₁ hc₁ c₂ hc₂ hmod
      exact hdist hc₁ hc₂ hmod
  · rintro ⟨hvalid_le, hdist, hcov, hmin⟩
    refine ⟨?_, ?_, ?_, hcov, hmin⟩
    · intro c hc
      exact JSP993.mem_allClassesUpTo.mpr (hvalid_le c hc)
    · intro c hc
      rcases hvalid_le c hc with ⟨⟨h1, h2⟩, _⟩
      exact ⟨by omega, h2⟩
    · intro c₁ hc₁ c₂ hc₂ hmod
      exact hdist c₁ hc₁ c₂ hc₂ hmod

private lemma coveringCount_eq (x : ℕ) : Problem.coveringCount x = JSP993.F x := by
  unfold Problem.coveringCount JSP993.F
  exact congrArg Finset.card (coveringSystemsUpTo_eq x)

/-- Official MathDB `E1188` entry point (`Submission.solution : Problem.Target`). -/
theorem solution : Problem.Target := by
  simpa only [Problem.Target, coveringCount_eq] using JSP993.erdos_1188_tendsto_one

end Submission
