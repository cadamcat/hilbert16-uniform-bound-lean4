import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BranchGraph
import Hilbert16.CleanRoom.SolveGraphs
/-! # Pointwise inputs of the root comparison

At one lifted source point the comparison of the two roots needs: the
distance of the roots, which is twice the corrected residual of the lifted
equation at the center root, where the center equation vanishes; and the
distance of the field jets at the two graph points, which is the jet of
the field difference at one of them plus the variation of the center
jets along the segment between them.
Source: `04-calculus.tex:675–687`, `05-elimination.tex:319–332,528–556`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The variation of a jet along a convex set is bounded by the next jet. -/
theorem norm_iteratedFDeriv_sub_le_segment {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} {S : Set E}
    (hS : Convex ℝ S) {j : ℕ} (hf : ∀ z ∈ S, ContDiffAt ℝ (j + 1) f z) {M : ℝ}
    (bound : ∀ z ∈ S, ‖iteratedFDeriv ℝ (j + 1) f z‖ ≤ M) {x y : E} (hx : x ∈ S)
    (hy : y ∈ S) :
    ‖iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j f y‖ ≤ M * ‖x - y‖ :=
  hS.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hf z hz).differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j))
    (fun z hz => by rw [norm_fderiv_iteratedFDeriv]; exact bound z hz) hy hx

/-- Jets of two fields at two points: the jet of the difference at the
first point plus the variation of the second field between them. -/
theorem norm_iteratedFDeriv_sub_two_points {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {F₁ F₂ : E → G} {S : Set E}
    (hS : Convex ℝ S) {j : ℕ} (hF₂ : ∀ z ∈ S, ContDiffAt ℝ (j + 1) F₂ z) {M ε₀ : ℝ}
    (bound : ∀ z ∈ S, ‖iteratedFDeriv ℝ (j + 1) F₂ z‖ ≤ M) {p₁ p₂ : E} (h₁ : p₁ ∈ S)
    (h₂ : p₂ ∈ S) (hc₁ : ContDiffAt ℝ j F₁ p₁)
    (leaf : ‖iteratedFDeriv ℝ j (fun z => F₁ z - F₂ z) p₁‖ ≤ ε₀) :
    ‖iteratedFDeriv ℝ j F₁ p₁ - iteratedFDeriv ℝ j F₂ p₂‖ ≤ ε₀ + M * ‖p₁ - p₂‖ := by
  have hc₂ : ContDiffAt ℝ j F₂ p₁ := (hF₂ p₁ h₁).of_le (by exact_mod_cast Nat.le_succ j)
  have e : iteratedFDeriv ℝ j (fun z => F₁ z - F₂ z) p₁ =
      iteratedFDeriv ℝ j F₁ p₁ - iteratedFDeriv ℝ j F₂ p₁ := iteratedFDeriv_sub_apply hc₁ hc₂
  calc ‖iteratedFDeriv ℝ j F₁ p₁ - iteratedFDeriv ℝ j F₂ p₂‖
      = ‖(iteratedFDeriv ℝ j F₁ p₁ - iteratedFDeriv ℝ j F₂ p₁) +
          (iteratedFDeriv ℝ j F₂ p₁ - iteratedFDeriv ℝ j F₂ p₂)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖iteratedFDeriv ℝ j F₁ p₁ - iteratedFDeriv ℝ j F₂ p₁‖ +
          ‖iteratedFDeriv ℝ j F₂ p₁ - iteratedFDeriv ℝ j F₂ p₂‖ := norm_add_le _ _
    _ ≤ ε₀ + M * ‖p₁ - p₂‖ := by
        rw [← e]
        exact add_le_add leaf (norm_iteratedFDeriv_sub_le_segment hS hF₂ bound h₁ h₂)

/-- A point of the unknown ball where another equation vanishes is within
twice the corrected difference of the equations of the branch. -/
theorem branch_dist_le_of_zero {p q : ℕ} {P : RealRegularImplicitProblem p q}
    (B : RealOrdinaryBranch P) {y : Space p} (hy : y ∈ P.sourceDomain) {x : Space q}
    (hx : x ∈ closedBall P.root P.radius) {G : Space (p + q) → Space q}
    (hG : G (Fin.append y x) = 0) :
    ‖x - B.value y‖ ≤ 2 * ‖P.linearization.symm.toContinuousLinearMap‖ *
      ‖P.equation (Fin.append y x) - G (Fin.append y x)‖ := by
  refine (branch_dist_le_residual B hy hx).trans ?_
  rw [hG, sub_zero, mul_assoc]
  exact mul_le_mul_of_nonneg_left (P.linearization.symm.toContinuousLinearMap.le_opNorm _)
    zero_le_two

#print axioms norm_iteratedFDeriv_sub_le_segment
#print axioms norm_iteratedFDeriv_sub_two_points
#print axioms branch_dist_le_of_zero

end Hilbert16.CleanRoom
