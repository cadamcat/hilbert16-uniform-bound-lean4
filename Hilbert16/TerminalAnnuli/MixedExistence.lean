import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedLipschitz
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.ScalarExistence
/-!
# Clamped Picard construction of undamped mixed passages

A fixed numerical room for the undamped mixed kernel: amplitudes small
enough that the total state variation is a quarter of the gap between the
input radius and the state radius. The clamped field is bounded and
Lipschitz, so a Picard solution exists; the variation bound keeps it away
from the clamps, so it solves the actual mixed equation.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set
open scoped NNReal

/-- Numerical room for an undamped mixed kernel of a fixed spec. -/
structure MixedRoom (S : MixedSpec) where
  amp : ℝ
  inRad : ℝ
  pSlack : ℝ
  maxSlope : ℝ
  amp_pos : 0 < amp
  amp_small : amp < S.profileRadius / 2
  inRad_pos : 0 < inRad
  inRad_small : inRad < S.stateRadius
  pSlack_pos : 0 < pSlack
  pSlack_small : pSlack < S.parameterRadius
  maxSlope_large : S.slopeLimit + 1 < maxSlope
  variation : (2 * S.field.bound / S.profileRadius) *
    ((S.left.fast.card + S.right.fast.card) * (2 * amp / S.fastLower)) ≤
      (S.stateRadius - inRad) / 4

namespace MixedRoom

variable {S : MixedSpec} (M : MixedRoom S)

/-- The admitted domain of the room. -/
def domain : Set (MixedPoint S) := undampedMixedDomain S M.amp M.inRad M.pSlack M.maxSlope

theorem amp_lt_profile : M.amp < S.profileRadius := by
  linarith [M.amp_small, S.profileRadius_positive]

end MixedRoom

/-- Membership in the state domain at admitted arguments, normalized times
and states of the state disk. -/
theorem mixedStateDomain_mem (S : MixedSpec) (amp inRad pSlack maxSlope : ℝ)
    (hampS : amp < S.profileRadius) (x : MixedPoint S)
    (hx : x ∈ undampedMixedDomain S amp inRad pSlack maxSlope)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (w : ℝ) (hw : |w - S.stateCenter| < S.stateRadius) :
    (x, s, w) ∈ mixedStateDomain S amp inRad pSlack maxSlope := by
  have hL := (undampedMixedDomain_facts S amp inRad pSlack maxSlope x hx).1
  obtain ⟨hP1, hP2⟩ := mixedProfiles_mem S amp inRad pSlack maxSlope hampS x hx s hs
  have eL : mixedLinLeft S x s = mixedProfiles S.left
      (mixedLength S.left.count S.right.count S.ordinaryDimension x)
      (mixedSlope S.left.count S.right.count S.ordinaryDimension x) s
      (mixedLeft S.left.count S.right.count S.ordinaryDimension x) :=
    funext fun j => (mixedTrue_eqLin S x hL.ne' s j).symm
  have eR : mixedLinRight S x (1 - s) = mixedProfiles S.right
      (mixedLength S.left.count S.right.count S.ordinaryDimension x)
      (mixedSlope S.left.count S.right.count S.ordinaryDimension x) (1 - s)
      (mixedRight S.left.count S.right.count S.ordinaryDimension x) :=
    funext fun j => (mixedTrue_eqLin_right S x hL.ne' (1 - s) j).symm
  refine ⟨hx, hw, ?_, ?_⟩
  · show ‖mixedLinLeft S x s‖ < S.profileRadius
    rw [eL]; exact hP1
  · show ‖mixedLinRight S x (1 - s)‖ < S.profileRadius
    rw [eR]; exact hP2

/-- Existence of the actual mixed passage, with its displacement bound. -/
theorem mixed_exists_solution {S : MixedSpec} (M : MixedRoom S) (x : MixedPoint S)
    (hx : x ∈ M.domain) :
    ∃ y : ℝ → ℝ, y 0 = mixedInput S.left.count S.right.count S.ordinaryDimension x ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (mixedField S x t (y t)) t ∧
        |y t - y 0| ≤ (S.stateRadius - M.inRad) / 4 := by
  have hampS := M.amp_lt_profile
  obtain ⟨hL, _, _, _, _, _, _, hz0, _⟩ :=
    undampedMixedDomain_facts S M.amp M.inRad M.pSlack M.maxSlope x hx
  set c := S.stateCenter with hc
  set R' := (S.stateRadius + M.inRad) / 2 with hR'
  have hR'R : R' < S.stateRadius := by rw [hR']; linarith [M.inRad_small]
  have hab : c - R' ≤ c + R' := by rw [hR']; linarith [M.inRad_pos, S.stateRadius_positive]
  set cl : ℝ → ℝ := scalarClamp (c - R') (c + R') hab with hcl
  set tc : ℝ → ℝ := scalarClamp 0 1 zero_le_one with htc
  have hcl_mem : ∀ v, |cl v - c| ≤ R' := by
    intro v
    have h := scalarClamp_mem (c - R') (c + R') hab v
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have hcl_lt : ∀ v, |cl v - c| < S.stateRadius := fun v => (hcl_mem v).trans_lt hR'R
  have htc_mem : ∀ t, tc t ∈ Icc (0 : ℝ) 1 := scalarClamp_mem 0 1 zero_le_one
  set g : ℝ → ℝ → ℝ := fun t v => mixedField S x (tc t) (cl v) with hg
  set Lx := mixedLength S.left.count S.right.count S.ordinaryDimension x with hLx
  have hB := S.field.bound_positive
  have hδ : 0 < S.stateRadius - R' := by linarith
  -- Lipschitz in the state
  set K : ℝ≥0 := ⟨Lx * (2 * S.field.bound / (S.stateRadius - R')), by positivity⟩ with hK
  have hLip : ∀ t ∈ Icc (-1 : ℝ) 2, LipschitzWith K (g t) := by
    intro t _
    apply LipschitzWith.of_dist_le_mul
    intro v₁ v₂
    obtain ⟨hP1, hP2⟩ := mixedProfiles_mem S M.amp M.inRad M.pSlack M.maxSlope hampS x hx
      (tc t) (htc_mem t)
    have hη := (undampedMixedDomain_facts S M.amp M.inRad M.pSlack M.maxSlope x hx).2.2.2.2.2.2.2.2
    have h := mixedField_state_lipschitz S _ _ _ hP1 hP2 (hη.trans M.pSlack_small) R' hR'R
      (cl v₁) (cl v₂) (hcl_mem v₁) (hcl_mem v₂)
    have hclip : |cl v₁ - cl v₂| ≤ |v₁ - v₂| := by
      have := (scalarClamp_lipschitz (c - R') (c + R') hab).dist_le_mul v₁ v₂
      simpa [Real.dist_eq] using this
    show |g t v₁ - g t v₂| ≤ Lx * (2 * S.field.bound / (S.stateRadius - R')) * |v₁ - v₂|
    simp only [hg, mixedField]
    rw [← mul_sub, abs_mul, abs_of_pos hL, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hL.le
    exact h.trans (mul_le_mul_of_nonneg_left hclip (by positivity))
  -- continuity in time
  have hcont : ∀ v, ContinuousOn (fun t => g t v) (Icc (-1 : ℝ) 2) := by
    intro v
    have hF : ContinuousOn (fun s => mixedField S x s (cl v)) (Icc (0 : ℝ) 1) := by
      intro s hs
      have hmem := mixedStateDomain_mem S M.amp M.inRad M.pSlack M.maxSlope hampS x hx s hs
        (cl v) (hcl_lt v)
      have han := mixedField_analytic S M.amp M.inRad M.pSlack M.maxSlope hampS
        M.pSlack_small _ hmem
      have hpath : AnalyticAt ℝ (fun s : ℝ => (x, s, cl v)) s :=
        analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
      exact (AnalyticAt.comp (g := fun w : MixedPoint S × ℝ × ℝ => mixedField S w.1 w.2.1 w.2.2)
        (f := fun s : ℝ => (x, s, cl v)) han hpath).continuousAt.continuousWithinAt
    have htcc : Continuous tc := (scalarClamp_lipschitz 0 1 zero_le_one).continuous
    exact (hF.comp_continuous htcc htc_mem).continuousOn
  -- global bound
  set Lb : ℝ≥0 := ⟨Lx * S.field.bound, by positivity⟩ with hLb
  have hbound : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ v, |g t v| ≤ Lb := by
    intro t _ v
    show |g t v| ≤ Lx * S.field.bound
    exact mixedField_abs_le_bound S M.amp M.inRad M.pSlack M.maxSlope hampS M.pSlack_small
      x hx (tc t) (htc_mem t) (cl v) (hcl_lt v)
  obtain ⟨y, hy0, hy⟩ := exists_scalar_solution_on_unit_interval g Lb K hLip hcont hbound
    (mixedInput S.left.count S.right.count S.ordinaryDimension x)
  have htc_id : ∀ t ∈ Icc (0 : ℝ) 1, tc t = t := fun t ht => scalarClamp_eq_self 0 1 _ ht
  -- displacement bound of the clamped solution
  have hvar := mixed_solution_variation S M.amp M.inRad M.pSlack M.maxSlope M.amp_pos
    M.amp_small M.pSlack_small x hx 1 le_rfl y (fun t => g t (y t)) hy
    (fun t ht => ⟨cl (y t), hcl_lt (y t), by simp only [hg, htc_id t ht]; exact le_rfl⟩)
  have hdisp : ∀ t ∈ Icc (0 : ℝ) 1, |y t - y 0| ≤ (S.stateRadius - M.inRad) / 4 :=
    fun t ht => (hvar t ht).trans M.variation
  refine ⟨y, hy0, fun t ht => ⟨?_, hdisp t ht⟩⟩
  have hin : y t ∈ Icc (c - R') (c + R') := by
    have h1 := hdisp t ht
    rw [hy0] at h1
    have h2 := abs_le.mp h1
    have h3 := abs_lt.mp hz0
    rw [hR']
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, M.inRad_small]
  have hgy : g t (y t) = mixedField S x t (y t) := by
    simp only [hg, htc_id t ht, hcl, scalarClamp_eq_self _ _ hab hin]
  rw [← hgy]
  exact hy t ht

#print axioms mixedStateDomain_mem
#print axioms mixed_exists_solution

end Hilbert16.TerminalAnnuli
