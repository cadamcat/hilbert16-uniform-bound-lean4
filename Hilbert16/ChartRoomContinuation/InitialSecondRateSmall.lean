import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.Uniform
/-! # A common modulus for the second real rate estimate -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.FlagPaths

/-- A common second-jet bound and half-log lower rate give small relative
second derivatives on the forward range. The exponential floor comes from
the smallest logarithm and the positive gaps to it.
Source: `02-flags.tex:288–295,366–387`, `04-calculus.tex:46–57`. -/
theorem initialSecondRateSmall_exists {B : ℝ} (nonnegative : 0 ≤ B) (p N : ℕ)
    (order : 2 ≤ N) :
    ∃ ω : VanishingModulus, ∀ {m k : ℕ} {F : FlagSignature m k}
      (P : FreePath F) (u : ℝ) (i : Fin m), P.start < u →
      (∀ j, i < j → 0 ≤ P.referenceLog i u - P.referenceLog j u) →
      1 ≤ P.referenceLog i u → P.referenceLog i u / 2 ≤ P.rate i u →
      JetsAt N B p (P.referenceLog i) u →
      |deriv (P.rate i) u| ≤ ω.value u * (P.rate i u) ^ 2 := by
  obtain ⟨D, DOne, exponential⟩ := exists_poly_exp_half p
  let ω := expModulus (4 * B * D) (by positivity) id tendsto_id
  refine ⟨ω, ?_⟩
  intro m k F P u i past gaps one rate jets
  have last : i ≤ P.smallestNode := by
    rw [Fin.le_def]
    have size := i.isLt
    have smallest := P.smallest_last
    omega
  have floor : Real.exp u ≤ P.referenceLog i u := by
    rw [← P.smallest_log u past]
    rcases last.eq_or_lt with same | lt
    · simp [same]
    · linarith only [gaps P.smallestNode lt]
  have poly := plog_le_mul_exp exponential one floor
  have derivative : deriv (P.rate i) u = iteratedDeriv 2 (P.referenceLog i) u := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    rfl
  have ⟨_, _, bound⟩ := arith_node (w := 0) (W := 0) nonnegative one rate le_rfl
    (by simp) (plog_nonneg one p) poly
  rw [derivative]
  exact (jets 2 (by norm_num) order).trans bound

#print axioms initialSecondRateSmall_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
