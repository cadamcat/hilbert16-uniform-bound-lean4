import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.DampedMixed.Domain
import Hilbert16.BoxKernels.DampedMixed.Room
import Hilbert16.Flows.ODEDependence
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedLipschitz
import Hilbert16.TerminalAnnuli.MixedProjections
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
import Hilbert16.TerminalAnnuli.MixedUnique
import Hilbert16.TerminalAnnuli.ScalarExistence
/-!
# Damped mixed passages: existence, uniqueness and analytic transfer

A numerical room for a damped mixed spec: amplitudes small enough that the
variation bound is a quarter of the gap between the input radius and the
state radius. The clamped damped field is Lipschitz and bounded, so it has a
Picard solution; the barrier bound keeps it inside the clamps, so it solves
the damped mixed equation. Every solution in the state disk with the same
input is this passage, and the transfer is analytic on the admitted domain.
Source: 08-mixed.tex:3-65.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter
open scoped Topology NNReal

/-- Numerical room for a damped mixed kernel of a fixed spec. -/
structure DampedRoom (S : MixedSpec) where
  amp : ℝ
  inRad : ℝ
  pSlack : ℝ
  amp_pos : 0 < amp
  amp_small : amp < S.profileRadius / 2
  inRad_pos : 0 < inRad
  inRad_small : inRad < S.stateRadius
  pSlack_pos : 0 < pSlack
  pSlack_small : pSlack < S.parameterRadius
  variation : mixedVariation S amp ≤ (S.stateRadius - inRad) / 4
  center : S.stateCenter = 0

namespace DampedRoom

variable {S : MixedSpec} (M : DampedRoom S)

/-- The admitted domain of the room. -/
def domain : Set (MixedPoint S) := dampedMixedDomain S M.amp M.inRad M.pSlack

theorem amp_lt_profile : M.amp < S.profileRadius := by
  linarith [M.amp_small, S.profileRadius_positive]

theorem variation_nonneg : 0 ≤ mixedVariation S M.amp := by
  unfold mixedVariation
  have := S.field.bound_positive
  have := S.profileRadius_positive
  have := S.fastLower_positive
  have := M.amp_pos
  positivity

theorem input_lt (x : MixedPoint S) (hx : x ∈ M.domain) :
    |mixedInput S.left.count S.right.count S.ordinaryDimension x| < M.inRad := by
  have h := (dampedMixedDomain_facts S M.amp M.inRad M.pSlack x hx).2.2.2.2.2.2.2.1
  rwa [M.center, sub_zero] at h

/-- Existence of the damped mixed passage with its barrier bound. -/
theorem exists_solution (x : MixedPoint S) (hx : x ∈ M.domain) :
    ∃ y : ℝ → ℝ, y 0 = mixedInput S.left.count S.right.count S.ordinaryDimension x ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (dampedField S x t (y t)) t ∧
        |y t| ≤ |y 0| + mixedVariation S M.amp := by
  have hampS := M.amp_lt_profile
  obtain ⟨m, hm⟩ := mem_iUnion.mp hx
  obtain ⟨hL, _, _, _, _, _, _, _, hη⟩ :=
    undampedMixedDomain_facts S M.amp M.inRad M.pSlack m x hm
  have hW := dampedMixedDomain_slope S M.amp M.inRad M.pSlack x hx
  have hz0 := M.input_lt x hx
  have hV0 := M.variation_nonneg
  set R' := (S.stateRadius + M.inRad) / 2 with hR'
  have hR'R : R' < S.stateRadius := by rw [hR']; linarith [M.inRad_small]
  have hR'0 : 0 < R' := by rw [hR']; linarith [M.inRad_pos, S.stateRadius_positive]
  have hab : -R' ≤ R' := by linarith
  set cl : ℝ → ℝ := scalarClamp (-R') R' hab with hcl
  set tc : ℝ → ℝ := scalarClamp 0 1 zero_le_one with htc
  have hcl_mem : ∀ v, |cl v - S.stateCenter| ≤ R' := by
    intro v
    have h := scalarClamp_mem (-R') R' hab v
    rw [M.center, sub_zero, abs_le]
    exact ⟨h.1, h.2⟩
  have hcl_lt : ∀ v, |cl v - S.stateCenter| < S.stateRadius :=
    fun v => (hcl_mem v).trans_lt hR'R
  have hcl_abs : ∀ v, |cl v| ≤ R' := fun v => by
    have := hcl_mem v; rwa [M.center, sub_zero] at this
  have htc_mem : ∀ t, tc t ∈ Icc (0 : ℝ) 1 := scalarClamp_mem 0 1 zero_le_one
  set Lx := mixedLength S.left.count S.right.count S.ordinaryDimension x with hLx
  set Wx := mixedSlope S.left.count S.right.count S.ordinaryDimension x with hWx
  set g : ℝ → ℝ → ℝ := fun t v => -Wx * cl v + mixedField S x (tc t) (cl v) with hg
  have hB := S.field.bound_positive
  have hδ : 0 < S.stateRadius - R' := by linarith
  set K : ℝ≥0 := ⟨Wx + Lx * (2 * S.field.bound / (S.stateRadius - R')), by positivity⟩ with hK
  have hclip : ∀ v₁ v₂, |cl v₁ - cl v₂| ≤ |v₁ - v₂| := fun v₁ v₂ => by
    have := (scalarClamp_lipschitz (-R') R' hab).dist_le_mul v₁ v₂
    simpa [Real.dist_eq] using this
  have hLip : ∀ t ∈ Icc (-1 : ℝ) 2, LipschitzWith K (g t) := by
    intro t _
    apply LipschitzWith.of_dist_le_mul
    intro v₁ v₂
    obtain ⟨hP1, hP2⟩ := mixedProfiles_mem S M.amp M.inRad M.pSlack m hampS x hm
      (tc t) (htc_mem t)
    have h := mixedField_state_lipschitz S _ _ _ hP1 hP2 (hη.trans M.pSlack_small) R' hR'R
      (cl v₁) (cl v₂) (hcl_mem v₁) (hcl_mem v₂)
    show |g t v₁ - g t v₂| ≤ (Wx + Lx * (2 * S.field.bound / (S.stateRadius - R'))) * |v₁ - v₂|
    have hmix : |mixedField S x (tc t) (cl v₁) - mixedField S x (tc t) (cl v₂)| ≤
        Lx * (2 * S.field.bound / (S.stateRadius - R')) * |v₁ - v₂| := by
      simp only [mixedField]
      rw [← mul_sub, abs_mul, abs_of_pos hL, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hL.le
      exact h.trans (mul_le_mul_of_nonneg_left (hclip v₁ v₂) (by positivity))
    have hlin : |-Wx * cl v₁ - -Wx * cl v₂| ≤ Wx * |v₁ - v₂| := by
      rw [show -Wx * cl v₁ - -Wx * cl v₂ = -Wx * (cl v₁ - cl v₂) by ring, abs_mul, abs_neg,
        abs_of_pos hW]
      exact mul_le_mul_of_nonneg_left (hclip v₁ v₂) hW.le
    calc |g t v₁ - g t v₂|
        = |(-Wx * cl v₁ - -Wx * cl v₂) +
            (mixedField S x (tc t) (cl v₁) - mixedField S x (tc t) (cl v₂))| := by
          simp only [hg]; ring_nf
      _ ≤ |-Wx * cl v₁ - -Wx * cl v₂| +
            |mixedField S x (tc t) (cl v₁) - mixedField S x (tc t) (cl v₂)| := abs_add_le _ _
      _ ≤ _ := by nlinarith [hlin, hmix]
  have hcont : ∀ v, ContinuousOn (fun t => g t v) (Icc (-1 : ℝ) 2) := by
    intro v
    have hF : ContinuousOn (fun s => mixedField S x s (cl v)) (Icc (0 : ℝ) 1) := by
      intro s hs
      have hmem := mixedStateDomain_mem S M.amp M.inRad M.pSlack m hampS x hm s hs
        (cl v) (hcl_lt v)
      have han := mixedField_analytic S M.amp M.inRad M.pSlack m hampS
        M.pSlack_small _ hmem
      have hpath : AnalyticAt ℝ (fun s : ℝ => (x, s, cl v)) s :=
        analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
      exact (AnalyticAt.comp (g := fun w : MixedPoint S × ℝ × ℝ => mixedField S w.1 w.2.1 w.2.2)
        (f := fun s : ℝ => (x, s, cl v)) han hpath).continuousAt.continuousWithinAt
    have htcc : Continuous tc := (scalarClamp_lipschitz 0 1 zero_le_one).continuous
    exact continuousOn_const.add (hF.comp_continuous htcc htc_mem).continuousOn
  set Lb : ℝ≥0 := ⟨Wx * R' + Lx * S.field.bound, by positivity⟩ with hLb
  have hbound : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ v, |g t v| ≤ Lb := by
    intro t _ v
    show |g t v| ≤ Wx * R' + Lx * S.field.bound
    have h1 := mixedField_abs_le_bound S M.amp M.inRad M.pSlack m hampS M.pSlack_small
      x hm (tc t) (htc_mem t) (cl v) (hcl_lt v)
    have h2 : |-Wx * cl v| ≤ Wx * R' := by
      rw [abs_mul, abs_neg, abs_of_pos hW]
      exact mul_le_mul_of_nonneg_left (hcl_abs v) hW.le
    calc |g t v| ≤ |-Wx * cl v| + |mixedField S x (tc t) (cl v)| := abs_add_le _ _
      _ ≤ _ := add_le_add h2 h1
  obtain ⟨y, hy0, hy⟩ := exists_scalar_solution_on_unit_interval g Lb K hLip hcont hbound
    (mixedInput S.left.count S.right.count S.ordinaryDimension x)
  have htc_id : ∀ t ∈ Icc (0 : ℝ) 1, tc t = t := fun t ht => scalarClamp_eq_self 0 1 _ ht
  have hcl_id : ∀ v, |v| ≤ R' → cl v = v := fun v hv =>
    scalarClamp_eq_self _ _ hab ⟨(abs_le.mp hv).1, (abs_le.mp hv).2⟩
  set κ := R' - M.inRad - mixedVariation S M.amp with hκ
  have hκ0 : 0 < κ := by
    rw [hκ, hR']; linarith [M.variation, M.inRad_small]
  have hbd := damped_state_bound S M.amp M.inRad M.pSlack M.amp_pos M.amp_small M.pSlack_small
    x hx 1 zero_le_one le_rfl R' κ hκ0 y (fun t => g t (y t)) hy
    (fun t ht hlt => ⟨y t, by rw [M.center, sub_zero]; exact hlt.trans hR'R, by
      simp only [hg, htc_id t (Ico_subset_Icc_self ht), hcl_id (y t) hlt.le]; rfl⟩)
    (by rw [hy0, hκ]; linarith)
  refine ⟨y, hy0, fun t ht => ⟨?_, hbd t ht⟩⟩
  have hin : |y t| ≤ R' := by
    have := hbd t ht
    rw [hy0] at this
    linarith [M.variation, M.inRad_small]
  have hgy : g t (y t) = dampedField S x t (y t) := by
    simp only [hg, htc_id t ht, hcl_id (y t) hin, dampedField]; rfl
  rw [← hgy]
  exact hy t ht

/-- The chosen damped passage (zero outside the admitted domain). -/
def solution (x : MixedPoint S) : ℝ → ℝ := by
  classical
  exact if hx : x ∈ M.domain then Classical.choose (M.exists_solution x hx) else fun _ => 0

theorem solution_spec (x : MixedPoint S) (hx : x ∈ M.domain) :
    M.solution x 0 = mixedInput S.left.count S.right.count S.ordinaryDimension x ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (M.solution x) (dampedField S x t (M.solution x t)) t ∧
        |M.solution x t| ≤ |M.solution x 0| + mixedVariation S M.amp := by
  classical
  have h := Classical.choose_spec (M.exists_solution x hx)
  simp only [solution, hx, dite_true]
  exact h

/-- The chosen passage stays within the input radius plus a quarter-gap. -/
theorem solution_center (x : MixedPoint S) (hx : x ∈ M.domain) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    |M.solution x t - S.stateCenter| < M.inRad + (S.stateRadius - M.inRad) / 4 := by
  obtain ⟨h0, h⟩ := M.solution_spec x hx
  have h1 := (h t ht).2
  rw [h0] at h1
  rw [M.center, sub_zero]
  linarith [M.input_lt x hx, M.variation]

/-- Uniqueness in the state disk. -/
theorem solution_unique (x : MixedPoint S) (hx : x ∈ M.domain) (y : ℝ → ℝ)
    (hy0 : y 0 = mixedInput S.left.count S.right.count S.ordinaryDimension x)
    (hroom : ∀ t ∈ Icc (0 : ℝ) 1, |y t - S.stateCenter| < S.stateRadius)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (dampedField S x t (y t)) t) :
    EqOn y (M.solution x) (Icc 0 1) := by
  have hampS := M.amp_lt_profile
  obtain ⟨m, hm⟩ := mem_iUnion.mp hx
  obtain ⟨hs0, hs⟩ := M.solution_spec x hx
  obtain ⟨hL, _, _, _, _, _, _, _, hη⟩ :=
    undampedMixedDomain_facts S M.amp M.inRad M.pSlack m x hm
  have hW := dampedMixedDomain_slope S M.amp M.inRad M.pSlack x hx
  have hz0 := M.input_lt x hx
  set R' := (S.stateRadius + M.inRad) / 2 with hR'
  have hR'R : R' < S.stateRadius := by rw [hR']; linarith [M.inRad_small]
  have hδ : 0 < S.stateRadius - R' := by linarith
  set κ := S.stateRadius - M.inRad - mixedVariation S M.amp with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith [M.variation, M.inRad_small]
  have hbd := damped_state_bound S M.amp M.inRad M.pSlack M.amp_pos M.amp_small M.pSlack_small
    x hx 1 zero_le_one le_rfl S.stateRadius κ hκ0 y (fun t => dampedField S x t (y t)) hy
    (fun t ht hlt => ⟨y t, by rw [M.center, sub_zero]; exact hlt, by simp only [dampedField]⟩)
    (by rw [hy0, hκ]; linarith)
  have hyt : ∀ t ∈ Icc (0 : ℝ) 1, |y t - S.stateCenter| ≤ R' := by
    intro t ht
    have := hbd t ht
    rw [hy0] at this
    rw [M.center, sub_zero, hR']
    linarith [M.variation, M.inRad_small]
  have hst : ∀ t ∈ Icc (0 : ℝ) 1, |M.solution x t - S.stateCenter| ≤ R' := by
    intro t ht
    have := (hs t ht).2
    rw [hs0] at this
    rw [M.center, sub_zero, hR']
    linarith [M.variation, M.inRad_small]
  set Lx := mixedLength S.left.count S.right.count S.ordinaryDimension x with hLx
  set Wx := mixedSlope S.left.count S.right.count S.ordinaryDimension x with hWx
  set K : ℝ≥0 := ⟨Wx + Lx * (2 * S.field.bound / (S.stateRadius - R')), by
      have := S.field.bound_positive; positivity⟩ with hK
  have hLip : ∀ t ∈ Ico (0 : ℝ) 1, LipschitzOnWith K (fun z => dampedField S x t z)
      {z | |z - S.stateCenter| ≤ R'} := by
    intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro z₁ h₁ z₂ h₂
    obtain ⟨hP1, hP2⟩ := mixedProfiles_mem S M.amp M.inRad M.pSlack m hampS x hm t
      (Ico_subset_Icc_self ht)
    have h := mixedField_state_lipschitz S _ _ _ hP1 hP2 (hη.trans M.pSlack_small) R' hR'R
      z₁ z₂ h₁ h₂
    show |dampedField S x t z₁ - dampedField S x t z₂| ≤
      (Wx + Lx * (2 * S.field.bound / (S.stateRadius - R'))) * |z₁ - z₂|
    have hmix : |mixedField S x t z₁ - mixedField S x t z₂| ≤
        Lx * (2 * S.field.bound / (S.stateRadius - R')) * |z₁ - z₂| := by
      simp only [mixedField]
      rw [← mul_sub, abs_mul, abs_of_pos hL, mul_assoc]
      exact mul_le_mul_of_nonneg_left h hL.le
    have hlin : |-Wx * z₁ - -Wx * z₂| = Wx * |z₁ - z₂| := by
      rw [show -Wx * z₁ - -Wx * z₂ = -Wx * (z₁ - z₂) by ring, abs_mul, abs_neg, abs_of_pos hW]
    calc |dampedField S x t z₁ - dampedField S x t z₂|
        = |(-Wx * z₁ - -Wx * z₂) + (mixedField S x t z₁ - mixedField S x t z₂)| := by
          rw [hWx]; simp only [dampedField]; ring_nf
      _ ≤ |-Wx * z₁ - -Wx * z₂| + |mixedField S x t z₁ - mixedField S x t z₂| := abs_add_le _ _
      _ ≤ _ := by rw [hlin]; nlinarith [hmix]
  have hyc : ContinuousOn y (Icc 0 1) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have hsc : ContinuousOn (M.solution x) (Icc 0 1) :=
    fun t ht => (hs t ht).1.continuousAt.continuousWithinAt
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => {z | |z - S.stateCenter| ≤ R'})
    hLip hyc (fun t ht => (hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hyt t (Ico_subset_Icc_self ht))
    hsc (fun t ht => (hs t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => hst t (Ico_subset_Icc_self ht)) (by rw [hy0, hs0])

/-- Every solution with the admitted input is the chosen passage. -/
theorem actual_unique (x : MixedPoint S) (hx : x ∈ M.domain) (y : ℝ → ℝ)
    (hy0 : y 0 = mixedInput S.left.count S.right.count S.ordinaryDimension x)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (dampedField S x t (y t)) t) :
    EqOn y (M.solution x) (Icc 0 1) := by
  have hz0 := M.input_lt x hx
  have hgc : ContinuousOn (fun t => |y t - S.stateCenter|) (Icc 0 1) := fun t ht =>
    ((hy t ht).continuousAt.sub continuousAt_const).abs.continuousWithinAt
  have hR' : M.inRad + (S.stateRadius - M.inRad) / 4 < S.stateRadius := by
    linarith [M.inRad_small]
  have hroom := stays_below hR' hgc
    (by show |y 0 - S.stateCenter| < S.stateRadius
        rw [hy0, M.center, sub_zero]; linarith [M.inRad_small])
    (fun b hb hin t ht => by
      set κ := S.stateRadius - M.inRad - mixedVariation S M.amp with hκ
      have hκ0 : 0 < κ := by rw [hκ]; linarith [M.variation, M.inRad_small]
      have hbd := damped_state_bound S M.amp M.inRad M.pSlack M.amp_pos M.amp_small
        M.pSlack_small x hx b hb.1 hb.2 S.stateRadius κ hκ0 y (fun t => dampedField S x t (y t))
        (fun t ht => hy t ⟨ht.1, ht.2.trans hb.2⟩)
        (fun t ht hlt => ⟨y t, by rw [M.center, sub_zero]; exact hlt, by simp only [dampedField]⟩)
        (by rw [hy0, hκ]; linarith) t ht
      rw [hy0] at hbd
      rw [M.center, sub_zero]
      linarith [M.variation])
  exact M.solution_unique x hx y hy0 hroom hy

/-- The state-domain lift to vector states of dimension one. -/
def vecDomain : Set (MixedPoint S × ℝ × Space 1) :=
  {w | (w.1, w.2.1, w.2.2 0) ∈ dampedStateDomain S M.amp M.inRad M.pSlack}

theorem vecDomain_open : IsOpen M.vecDomain :=
  (dampedStateDomain_open S M.amp M.inRad M.pSlack).preimage
    (continuous_iff_continuousAt.mpr fun w => (mixedVecProj_analytic w).continuousAt)

/-- The transfer of the chosen passage is analytic on the admitted domain.
Uses the analytic ODE dependence package as a named input. -/
theorem transfer_analytic : AnalyticOnNhd ℝ (fun x => M.solution x 1) M.domain := by
  intro x₀ hx₀
  have hampS := M.amp_lt_profile
  obtain ⟨hs0, hs⟩ := M.solution_spec x₀ hx₀
  set f : MixedPoint S × ℝ × Space 1 → Space 1 :=
    fun w _ => dampedField S w.1 w.2.1 (w.2.2 0) with hf
  have hfan : AnalyticOnNhd ℝ f M.vecDomain := by
    intro w hw
    apply AnalyticAt.pi
    intro _
    exact AnalyticAt.comp (g := fun w : MixedPoint S × ℝ × ℝ => dampedField S w.1 w.2.1 w.2.2)
      (f := fun w : MixedPoint S × ℝ × Space 1 => (w.1, w.2.1, w.2.2 0))
      (dampedField_analytic S M.amp M.inRad M.pSlack hampS M.pSlack_small _ hw)
      (mixedVecProj_analytic w)
  have hroom : ∀ t ∈ Icc (0 : ℝ) 1,
      (x₀, t, fun _ : Fin 1 => M.solution x₀ t) ∈ M.vecDomain := by
    intro t ht
    show (x₀, t, M.solution x₀ t) ∈ dampedStateDomain S M.amp M.inRad M.pSlack
    refine dampedStateDomain_mem S M.amp M.inRad M.pSlack hampS x₀ hx₀ t ht _ ?_
    have := M.solution_center x₀ hx₀ t ht
    linarith [M.inRad_small]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s (_ : Fin 1) => M.solution x₀ s)
      (f (x₀, t, fun _ : Fin 1 => M.solution x₀ t)) t := by
    intro t ht
    apply hasDerivAt_pi.mpr
    intro _
    exact (hs t ht).1
  obtain ⟨U, Φ, hU, hbase, hΦ, hinit, hode⟩ :=
    Packages.analytic_ode_dependence_proof _ 1 M.vecDomain M.vecDomain_open f hfan
      x₀ (fun s _ => M.solution x₀ s) hroom hderiv
  set inp : MixedPoint S → Space 1 :=
    fun x _ => mixedInput S.left.count S.right.count S.ordinaryDimension x with hinp
  have hinp_an : ∀ x, AnalyticAt ℝ (fun x : MixedPoint S => (x, inp x)) x := by
    intro x
    apply analyticAt_id.prod
    apply AnalyticAt.pi
    intro _
    exact mixedInput_analytic _ _ _ x (Set.mem_univ _)
  have hinp_c : Continuous (fun x : MixedPoint S => (x, inp x)) :=
    continuous_iff_continuousAt.mpr fun x => (hinp_an x).continuousAt
  set V : Set (MixedPoint S) := M.domain ∩ (fun x => (x, inp x)) ⁻¹' U with hV
  have hVopen : IsOpen V :=
    (dampedMixedDomain_open S M.amp M.inRad M.pSlack).inter (hU.preimage hinp_c)
  have hx₀V : x₀ ∈ V := by
    refine ⟨hx₀, ?_⟩
    show (x₀, inp x₀) ∈ U
    have : inp x₀ = fun _ : Fin 1 => M.solution x₀ 0 := by
      funext _
      rw [hs0]
    rw [this]
    exact hbase
  have hloc : (fun x => Φ ((x, inp x), 1) 0) =ᶠ[𝓝 x₀] fun x => M.solution x 1 := by
    filter_upwards [hVopen.mem_nhds hx₀V] with x hx
    obtain ⟨hxD, hxU⟩ := hx
    have hxU' : (x, inp x) ∈ U := hxU
    have huniq := M.solution_unique x hxD (fun s => Φ ((x, inp x), s) 0)
      (by rw [hinit x (inp x) hxU'])
      (fun t ht => by
        obtain ⟨m', hm'⟩ := mem_iUnion.mp (hode x (inp x) hxU' t ht).1
        exact hm'.2.1)
      (fun t ht => hasDerivAt_pi.mp (hode x (inp x) hxU' t ht).2 0)
    exact huniq (right_mem_Icc.mpr zero_le_one)
  have han : AnalyticAt ℝ (fun x => Φ ((x, inp x), 1) 0) x₀ := by
    have hpair : AnalyticAt ℝ (fun x : MixedPoint S => ((x, inp x), (1 : ℝ))) x₀ :=
      (hinp_an x₀).prod analyticAt_const
    have hcomp := AnalyticAt.comp (g := Φ) (f := fun x : MixedPoint S => ((x, inp x), (1 : ℝ)))
      (hΦ _ ⟨hx₀V.2, right_mem_Icc.mpr zero_le_one⟩) hpair
    exact analyticAt_pi_iff.mp hcomp 0
  exact han.congr hloc

end DampedRoom

end Hilbert16.BoxKernels
