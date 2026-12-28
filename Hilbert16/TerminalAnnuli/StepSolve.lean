import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.ODEDependence
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedLipschitz
import Hilbert16.TerminalAnnuli.MixedProjections
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.ScalarExistence
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# Existence, uniqueness and analyticity of short two-sided mixed flows

On the doubled step box the linear-profile mixed field is bounded by the
length times the field bound and Lipschitz in the state on a tube inside the
state disk. Hence the passage from the input state exists on the normalized
interval, stays in the tube, is unique among solutions in the state disk, and
its time-one value is analytic on the box (by analytic dependence on
parameters, a named input).
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology NNReal

variable {S : MixedSpec}

theorem linArgs_analytic (w : MixedPoint S × ℝ × ℝ) :
    AnalyticAt ℝ (fun w : MixedPoint S × ℝ × ℝ => linArgs S w.1 w.2.1 w.2.2) w := by
  have hL : AnalyticAt ℝ (fun w : MixedPoint S × ℝ × ℝ => sLen S w.1) w :=
    (mixedLength_analytic _ _ _ _ (mem_univ _)).comp analyticAt_fst
  have hW : AnalyticAt ℝ (fun w : MixedPoint S × ℝ × ℝ => sSl S w.1) w :=
    (mixedSlope_analytic _ _ _ _ (mem_univ _)).comp analyticAt_fst
  have hT : AnalyticAt ℝ (fun w : MixedPoint S × ℝ × ℝ => w.2.1) w :=
    analyticAt_fst.comp analyticAt_snd
  have hZ : AnalyticAt ℝ (fun w : MixedPoint S × ℝ × ℝ => w.2.2) w :=
    analyticAt_snd.comp analyticAt_snd
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · simp only [linArgs, Fin.append_left, mixedLinLeft]
        have hE : AnalyticAt ℝ (fun w : MixedPoint S × ℝ × ℝ => sE S w.1 k) w :=
          ((mixedLeft_coord_analytic _ _ _ k) _ (mem_univ _)).comp analyticAt_fst
        exact hE.mul ((((analyticAt_const.mul hL).add (analyticAt_const.mul hW)).neg.mul
          hT).rexp')
      · simp only [linArgs, Fin.append_left, Fin.append_right, mixedLinRight]
        have hH : AnalyticAt ℝ (fun w : MixedPoint S × ℝ × ℝ => sH S w.1 k) w :=
          ((mixedRight_coord_analytic _ _ _ k) _ (mem_univ _)).comp analyticAt_fst
        exact hH.mul ((((analyticAt_const.mul hL).add (analyticAt_const.mul hW)).neg.mul
          (analyticAt_const.sub hT)).rexp')
    · simp only [linArgs, Fin.append_left, Fin.append_right]
      exact hZ
  · simp only [linArgs, Fin.append_right]
    exact ((mixedParam_coord_analytic _ _ _ k) _ (mem_univ _)).comp analyticAt_fst

namespace StepBox

variable (B : StepBox S)

/-- The factor arguments of box points are in the field domain. -/
theorem args_mem {x : MixedPoint S} (hx : x ∈ B.big) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {z : ℝ} (hz : |z - S.stateCenter| < S.stateRadius) :
    complexify (linArgs S x t z) ∈ S.field.domain := by
  obtain ⟨h1, h2⟩ := B.profiles_mem hx ht
  have hη : ‖sPar S x - S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le hx.2.2.2.2.2 B.param
  have nzC : ‖((z : ℝ) : ℂ) - ((S.stateCenter : ℝ) : ℂ)‖ < S.stateRadius := by
    have e : ((z : ℝ) : ℂ) - ((S.stateCenter : ℝ) : ℂ) = ((z - S.stateCenter : ℝ) : ℂ) := by
      simp [Complex.ofReal_sub]
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact hz
  have nPc : ‖complexify (sPar S x) - complexify S.parameterCenter‖ < S.parameterRadius := by
    have heq : complexify (sPar S x) - complexify S.parameterCenter =
        complexify (sPar S x - S.parameterCenter) := by
      funext j
      simp [complexify, Pi.sub_apply, Complex.ofReal_sub]
    rw [heq, norm_complexify]
    exact hη
  have base := S.larger_room (complexify (mixedLinLeft S x t))
    (complexify (mixedLinRight S x (1 - t))) ((z : ℝ) : ℂ) (complexify (sPar S x))
    (by rw [norm_complexify]; exact h1) (by rw [norm_complexify]; exact h2) nzC nPc
  have hz_eq : complexify (fun _ : Fin 1 => z) = (fun _ : Fin 1 => ((z : ℝ) : ℂ)) := rfl
  simpa only [linArgs, complexify_append, hz_eq] using base

/-- The field is bounded by the length times the field bound. -/
theorem field_le {x : MixedPoint S} (hx : x ∈ B.big) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {z : ℝ} (hz : |z - S.stateCenter| < S.stateRadius) :
    |linField S x t z| ≤ |sLen S x| * S.field.bound := by
  have hm := B.args_mem hx ht hz
  have hb := S.field.bounded _ hm
  simp only [linField, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc |S.field.realValue (linArgs S x t z)|
      = |(S.field.value (complexify (linArgs S x t z))).re| := rfl
    _ ≤ ‖S.field.value (complexify (linArgs S x t z))‖ := Complex.abs_re_le_norm _
    _ ≤ S.field.bound := hb

/-- The field is Lipschitz in the state on closed tubes inside the disk. -/
theorem field_lipschitz {x : MixedPoint S} (hx : x ∈ B.big) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {R' : ℝ} (hR' : R' < S.stateRadius) (z₁ z₂ : ℝ) (h₁ : |z₁ - S.stateCenter| ≤ R')
    (h₂ : |z₂ - S.stateCenter| ≤ R') :
    |linField S x t z₁ - linField S x t z₂| ≤
      |sLen S x| * (2 * S.field.bound / (S.stateRadius - R')) * |z₁ - z₂| := by
  obtain ⟨hp1, hp2⟩ := B.profiles_mem hx ht
  have hη : ‖sPar S x - S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le hx.2.2.2.2.2 B.param
  have h := mixedField_state_lipschitz S _ _ _ hp1 hp2 hη R' hR' z₁ z₂ h₁ h₂
  simp only [linField, linArgs]
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- The open state set of the box family. -/
def stateSet : Set (MixedPoint S × ℝ × ℝ) :=
  {w | w.1 ∈ B.big ∧ |w.2.2 - S.stateCenter| < S.stateRadius ∧
    ‖mixedLinLeft S w.1 w.2.1‖ < S.profileRadius ∧
    ‖mixedLinRight S w.1 (1 - w.2.1)‖ < S.profileRadius}

theorem stateSet_open : IsOpen B.stateSet := by
  have c1 : Continuous fun w : MixedPoint S × ℝ × ℝ => w.1 := continuous_fst
  have cA : Continuous fun w : MixedPoint S × ℝ × ℝ => linArgs S w.1 w.2.1 w.2.2 :=
    continuous_iff_continuousAt.mpr fun w => (linArgs_analytic w).continuousAt
  have cLL : Continuous fun w : MixedPoint S × ℝ × ℝ => mixedLinLeft S w.1 w.2.1 := by
    refine continuous_pi fun j => ?_
    have := (continuous_apply (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1
      (Fin.castAdd S.right.count j)))).comp cA
    simpa [linArgs, Function.comp_def, Fin.append_left] using this
  have cLR : Continuous fun w : MixedPoint S × ℝ × ℝ => mixedLinRight S w.1 (1 - w.2.1) := by
    refine continuous_pi fun j => ?_
    have := (continuous_apply (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1
      (Fin.natAdd S.left.count j)))).comp cA
    simpa [linArgs, Function.comp_def, Fin.append_left, Fin.append_right] using this
  exact (B.big_open.preimage c1).inter
    ((isOpen_lt (continuous_abs.comp ((continuous_snd.comp continuous_snd).sub continuous_const))
      continuous_const).inter
    ((isOpen_lt (continuous_norm.comp cLL) continuous_const).inter
      (isOpen_lt (continuous_norm.comp cLR) continuous_const)))

theorem field_analytic : AnalyticOnNhd ℝ (fun w : MixedPoint S × ℝ × ℝ =>
    linField S w.1 w.2.1 w.2.2) B.stateSet := by
  intro w hw
  obtain ⟨hx, hz, h1, h2⟩ := hw
  have hη : ‖sPar S w.1 - S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le hx.2.2.2.2.2 B.param
  have hm : complexify (linArgs S w.1 w.2.1 w.2.2) ∈ S.field.domain := by
    have nzC : ‖((w.2.2 : ℝ) : ℂ) - ((S.stateCenter : ℝ) : ℂ)‖ < S.stateRadius := by
      have e : ((w.2.2 : ℝ) : ℂ) - ((S.stateCenter : ℝ) : ℂ) =
          ((w.2.2 - S.stateCenter : ℝ) : ℂ) := by simp [Complex.ofReal_sub]
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      exact hz
    have nPc : ‖complexify (sPar S w.1) - complexify S.parameterCenter‖ < S.parameterRadius := by
      have heq : complexify (sPar S w.1) - complexify S.parameterCenter =
          complexify (sPar S w.1 - S.parameterCenter) := by
        funext j
        simp [complexify, Pi.sub_apply, Complex.ofReal_sub]
      rw [heq, norm_complexify]
      exact hη
    have base := S.larger_room (complexify (mixedLinLeft S w.1 w.2.1))
      (complexify (mixedLinRight S w.1 (1 - w.2.1))) ((w.2.2 : ℝ) : ℂ) (complexify (sPar S w.1))
      (by rw [norm_complexify]; exact h1) (by rw [norm_complexify]; exact h2) nzC nPc
    have hz_eq : complexify (fun _ : Fin 1 => w.2.2) = (fun _ : Fin 1 => ((w.2.2 : ℝ) : ℂ)) := rfl
    simpa only [linArgs, complexify_append, hz_eq] using base
  have hg := bounded_field_real_analytic S.field _ hm
  have hc := AnalyticAt.comp (g := S.field.realValue)
    (f := fun w : MixedPoint S × ℝ × ℝ => linArgs S w.1 w.2.1 w.2.2) hg (linArgs_analytic w)
  have hL : AnalyticAt ℝ (fun w : MixedPoint S × ℝ × ℝ => sLen S w.1) w :=
    (mixedLength_analytic _ _ _ _ (mem_univ _)).comp analyticAt_fst
  exact hL.mul hc

/-- Existence of the short passage from the input state. -/
theorem exists_solution {x : MixedPoint S} (hx : x ∈ B.big) :
    ∃ y : ℝ → ℝ, y 0 = sIn S x ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt y (linField S x t (y t)) t ∧ |y t - S.stateCenter| < B.tube := by
  set c := S.stateCenter with hc
  set R' := B.tube with hR'
  have hR'R : R' < S.stateRadius := B.tube_lt
  have hR'0 : 0 < R' := by
    have h1 := B.wZ_pos
    have h2 := B.wL_pos
    have h3 := S.field.bound_positive
    have h4 : 0 < 2 * B.wZ + 2 * B.wL * S.field.bound := by positivity
    linarith [B.tube_gt]
  have hab : c - R' ≤ c + R' := by linarith
  set cl : ℝ → ℝ := scalarClamp (c - R') (c + R') hab with hcl
  set tc : ℝ → ℝ := scalarClamp 0 1 zero_le_one with htc
  have hcl_mem : ∀ v, |cl v - c| ≤ R' := by
    intro v
    have h := scalarClamp_mem (c - R') (c + R') hab v
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have hcl_lt : ∀ v, |cl v - c| < S.stateRadius := fun v => (hcl_mem v).trans_lt hR'R
  have htc_mem : ∀ t, tc t ∈ Icc (0 : ℝ) 1 := scalarClamp_mem 0 1 zero_le_one
  set g : ℝ → ℝ → ℝ := fun t v => linField S x (tc t) (cl v) with hg
  have hδ : 0 < S.stateRadius - R' := by linarith
  set K : ℝ≥0 := ⟨|sLen S x| * (2 * S.field.bound / (S.stateRadius - R')), by
    have := S.field.bound_positive; positivity⟩ with hK
  have hLip : ∀ t ∈ Icc (-1 : ℝ) 2, LipschitzWith K (g t) := by
    intro t _
    apply LipschitzWith.of_dist_le_mul
    intro v₁ v₂
    have h := B.field_lipschitz hx (htc_mem t) hR'R (cl v₁) (cl v₂) (hcl_mem v₁) (hcl_mem v₂)
    have hclip : |cl v₁ - cl v₂| ≤ |v₁ - v₂| := by
      have := (scalarClamp_lipschitz (c - R') (c + R') hab).dist_le_mul v₁ v₂
      simpa [Real.dist_eq] using this
    show |g t v₁ - g t v₂| ≤ |sLen S x| * (2 * S.field.bound / (S.stateRadius - R')) * |v₁ - v₂|
    exact h.trans (mul_le_mul_of_nonneg_left hclip (by have := S.field.bound_positive; positivity))
  have hcont : ∀ v, ContinuousOn (fun t => g t v) (Icc (-1 : ℝ) 2) := by
    intro v
    have hF : ContinuousOn (fun s => linField S x s (cl v)) (Icc (0 : ℝ) 1) := by
      intro s hs
      have hmem : (x, s, cl v) ∈ B.stateSet :=
        ⟨hx, hcl_lt v, (B.profiles_mem hx hs).1, (B.profiles_mem hx hs).2⟩
      have han := B.field_analytic _ hmem
      have hpath : AnalyticAt ℝ (fun s : ℝ => (x, s, cl v)) s :=
        analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
      exact (AnalyticAt.comp (g := fun w : MixedPoint S × ℝ × ℝ => linField S w.1 w.2.1 w.2.2)
        (f := fun s : ℝ => (x, s, cl v)) han hpath).continuousAt.continuousWithinAt
    have htcc : Continuous tc := (scalarClamp_lipschitz 0 1 zero_le_one).continuous
    exact (hF.comp_continuous htcc htc_mem).continuousOn
  set Lb : ℝ≥0 := ⟨|sLen S x| * S.field.bound, by have := S.field.bound_positive; positivity⟩
    with hLb
  have hbound : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ v, |g t v| ≤ Lb := by
    intro t _ v
    exact B.field_le hx (htc_mem t) (hcl_lt v)
  obtain ⟨y, hy0, hy⟩ := exists_scalar_solution_on_unit_interval g Lb K hLip hcont hbound (sIn S x)
  have htc_id : ∀ t ∈ Icc (0 : ℝ) 1, tc t = t := fun t ht => scalarClamp_eq_self 0 1 _ ht
  have hdisp : ∀ t ∈ Icc (0 : ℝ) 1, ‖y t - y 0‖ ≤ (Lb : ℝ) * (t - 0) := by
    apply norm_image_sub_le_of_norm_deriv_le_segment'
    · intro t ht; exact (hy t ht).hasDerivWithinAt
    · intro t _; rw [Real.norm_eq_abs]; exact hbound t ⟨by linarith [‹t ∈ Ico (0:ℝ) 1›.1],
        by linarith [‹t ∈ Ico (0:ℝ) 1›.2]⟩ (y t)
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, |y t - c| < R' := by
    intro t ht
    have h1 := hdisp t ht
    rw [Real.norm_eq_abs, hy0, sub_zero] at h1
    have hz0 : |sIn S x - c| < 2 * B.wZ := hx.2.2.2.2.1
    have hLb' : (Lb : ℝ) * t ≤ 2 * B.wL * S.field.bound := by
      show |sLen S x| * S.field.bound * t ≤ 2 * B.wL * S.field.bound
      have hLx : |sLen S x| ≤ 2 * B.wL := hx.1.le
      have hBf := S.field.bound_positive
      have e1 : |sLen S x| * S.field.bound * t ≤ |sLen S x| * S.field.bound :=
        mul_le_of_le_one_right (by positivity) ht.2
      have e2 : |sLen S x| * S.field.bound ≤ 2 * B.wL * S.field.bound :=
        mul_le_mul_of_nonneg_right hLx hBf.le
      linarith
    calc |y t - c| ≤ |y t - sIn S x| + |sIn S x - c| := abs_sub_le _ _ _
      _ < 2 * B.wL * S.field.bound + 2 * B.wZ := by linarith
      _ < R' := by linarith [B.tube_gt, hR']
  refine ⟨y, hy0, fun t ht => ⟨?_, hin t ht⟩⟩
  have hmem : y t ∈ Icc (c - R') (c + R') := by
    have h := abs_lt.mp (hin t ht)
    constructor <;> linarith [h.1, h.2]
  have hgy : g t (y t) = linField S x t (y t) := by
    simp only [hg, htc_id t ht, hcl, scalarClamp_eq_self _ _ hab hmem]
  rw [← hgy]
  exact hy t ht

/-- The chosen short passage (zero outside the box). -/
def sol (x : MixedPoint S) : ℝ → ℝ := by
  classical
  exact if hx : x ∈ B.big then Classical.choose (B.exists_solution hx) else fun _ => 0

theorem sol_spec {x : MixedPoint S} (hx : x ∈ B.big) :
    B.sol x 0 = sIn S x ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (B.sol x) (linField S x t (B.sol x t)) t ∧
        |B.sol x t - S.stateCenter| < B.tube := by
  classical
  have h := Classical.choose_spec (B.exists_solution hx)
  simp only [sol, hx, dite_true]
  exact h

/-- Uniqueness among solutions in the state disk. -/
theorem sol_unique {x : MixedPoint S} (hx : x ∈ B.big) (y : ℝ → ℝ) (hy0 : y 0 = sIn S x)
    (hroom : ∀ t ∈ Icc (0 : ℝ) 1, |y t - S.stateCenter| < S.stateRadius)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (linField S x t (y t)) t) :
    EqOn y (B.sol x) (Icc 0 1) := by
  obtain ⟨hs0, hs⟩ := B.sol_spec hx
  set R' := B.tube with hR'
  have hR'R : R' < S.stateRadius := B.tube_lt
  have hdisp : ∀ t ∈ Icc (0 : ℝ) 1, ‖y t - y 0‖ ≤ (|sLen S x| * S.field.bound) * (t - 0) := by
    apply norm_image_sub_le_of_norm_deriv_le_segment'
    · intro t ht; exact (hy t ht).hasDerivWithinAt
    · intro t ht
      rw [Real.norm_eq_abs]
      exact B.field_le hx (Ico_subset_Icc_self ht) (hroom t (Ico_subset_Icc_self ht))
  have hyt : ∀ t ∈ Icc (0 : ℝ) 1, |y t - S.stateCenter| ≤ R' := by
    intro t ht
    have h1 := hdisp t ht
    rw [Real.norm_eq_abs, hy0, sub_zero] at h1
    have hz0 : |sIn S x - S.stateCenter| < 2 * B.wZ := hx.2.2.2.2.1
    have hLb' : |sLen S x| * S.field.bound * t ≤ 2 * B.wL * S.field.bound := by
      have hLx : |sLen S x| ≤ 2 * B.wL := hx.1.le
      have hBf := S.field.bound_positive
      have e1 : |sLen S x| * S.field.bound * t ≤ |sLen S x| * S.field.bound :=
        mul_le_of_le_one_right (by positivity) ht.2
      have e2 : |sLen S x| * S.field.bound ≤ 2 * B.wL * S.field.bound :=
        mul_le_mul_of_nonneg_right hLx hBf.le
      linarith
    have := B.tube_gt
    calc |y t - S.stateCenter| ≤ |y t - sIn S x| + |sIn S x - S.stateCenter| := abs_sub_le _ _ _
      _ ≤ R' := by linarith [hR']
  have hst : ∀ t ∈ Icc (0 : ℝ) 1, |B.sol x t - S.stateCenter| ≤ R' :=
    fun t ht => ((hs t ht).2).le
  set K : ℝ≥0 := ⟨|sLen S x| * (2 * S.field.bound / (S.stateRadius - R')), by
    have := S.field.bound_positive; have : 0 < S.stateRadius - R' := by linarith
    positivity⟩ with hK
  have hLip : ∀ t ∈ Ico (0 : ℝ) 1, LipschitzOnWith K (fun z => linField S x t z)
      {z | |z - S.stateCenter| ≤ R'} := by
    intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro z₁ h₁ z₂ h₂
    exact B.field_lipschitz hx (Ico_subset_Icc_self ht) hR'R z₁ z₂ h₁ h₂
  have hyc : ContinuousOn y (Icc 0 1) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have hsc : ContinuousOn (B.sol x) (Icc 0 1) :=
    fun t ht => (hs t ht).1.continuousAt.continuousWithinAt
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => {z | |z - S.stateCenter| ≤ R'})
    hLip hyc (fun t ht => (hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hyt t (Ico_subset_Icc_self ht))
    hsc (fun t ht => (hs t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => hst t (Ico_subset_Icc_self ht)) (by rw [hy0, hs0])

/-- The step map: the time-one value of the short passage. -/
def map (x : MixedPoint S) : ℝ := B.sol x 1

/-- The vector-state lift of the state set. -/
def vecSet : Set (MixedPoint S × ℝ × Space 1) := {w | (w.1, w.2.1, w.2.2 0) ∈ B.stateSet}

theorem vecProj_analytic (w : MixedPoint S × ℝ × Space 1) :
    AnalyticAt ℝ (fun w : MixedPoint S × ℝ × Space 1 => (w.1, w.2.1, w.2.2 0)) w := by
  apply analyticAt_fst.prod
  apply (analyticAt_fst.comp analyticAt_snd).prod
  exact ((ContinuousLinearMap.proj 0 : Space 1 →L[ℝ] ℝ).analyticAt _).comp
    (analyticAt_snd.comp analyticAt_snd)

theorem vecSet_open : IsOpen B.vecSet :=
  B.stateSet_open.preimage
    (continuous_iff_continuousAt.mpr fun w => (vecProj_analytic w).continuousAt)

/-- The step map is analytic on the doubled box. -/
theorem map_analytic : AnalyticOnNhd ℝ B.map B.big := by
  intro x₀ hx₀
  obtain ⟨hs0, hs⟩ := B.sol_spec hx₀
  set f : MixedPoint S × ℝ × Space 1 → Space 1 :=
    fun w _ => linField S w.1 w.2.1 (w.2.2 0) with hf
  have hfan : AnalyticOnNhd ℝ f B.vecSet := by
    intro w hw
    apply AnalyticAt.pi
    intro _
    exact AnalyticAt.comp (g := fun w : MixedPoint S × ℝ × ℝ => linField S w.1 w.2.1 w.2.2)
      (f := fun w : MixedPoint S × ℝ × Space 1 => (w.1, w.2.1, w.2.2 0))
      (B.field_analytic _ hw) (vecProj_analytic w)
  have hroom : ∀ t ∈ Icc (0 : ℝ) 1, (x₀, t, fun _ : Fin 1 => B.sol x₀ t) ∈ B.vecSet := by
    intro t ht
    exact ⟨hx₀, ((hs t ht).2).trans B.tube_lt, (B.profiles_mem hx₀ ht).1,
      (B.profiles_mem hx₀ ht).2⟩
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s (_ : Fin 1) => B.sol x₀ s)
      (f (x₀, t, fun _ : Fin 1 => B.sol x₀ t)) t := by
    intro t ht
    apply hasDerivAt_pi.mpr
    intro _
    exact (hs t ht).1
  obtain ⟨U, Φ, hU, hbase, hΦ, hinit, hode⟩ :=
    Packages.analytic_ode_dependence_proof _ 1 B.vecSet B.vecSet_open f hfan
      x₀ (fun s _ => B.sol x₀ s) hroom hderiv
  set inp : MixedPoint S → Space 1 := fun x _ => sIn S x with hinp
  have hinp_an : ∀ x, AnalyticAt ℝ (fun x : MixedPoint S => (x, inp x)) x := by
    intro x
    apply analyticAt_id.prod
    apply AnalyticAt.pi
    intro _
    exact mixedInput_analytic _ _ _ x (Set.mem_univ _)
  have hinp_c : Continuous (fun x : MixedPoint S => (x, inp x)) :=
    continuous_iff_continuousAt.mpr fun x => (hinp_an x).continuousAt
  set V : Set (MixedPoint S) := B.big ∩ (fun x => (x, inp x)) ⁻¹' U with hV
  have hVopen : IsOpen V := B.big_open.inter (hU.preimage hinp_c)
  have hx₀V : x₀ ∈ V := by
    refine ⟨hx₀, ?_⟩
    show (x₀, inp x₀) ∈ U
    have : inp x₀ = fun _ : Fin 1 => B.sol x₀ 0 := by
      funext _
      rw [hs0]
    rw [this]
    exact hbase
  have hloc : (fun x => Φ ((x, inp x), 1) 0) =ᶠ[𝓝 x₀] fun x => B.sol x 1 := by
    filter_upwards [hVopen.mem_nhds hx₀V] with x hx
    obtain ⟨hxD, hxU⟩ := hx
    have hxU' : (x, inp x) ∈ U := hxU
    have huniq := B.sol_unique hxD (fun s => Φ ((x, inp x), s) 0)
      (by rw [hinit x (inp x) hxU'])
      (fun t ht => ((hode x (inp x) hxU' t ht).1).2.1)
      (fun t ht => hasDerivAt_pi.mp (hode x (inp x) hxU' t ht).2 0)
    exact huniq (right_mem_Icc.mpr zero_le_one)
  have han : AnalyticAt ℝ (fun x => Φ ((x, inp x), 1) 0) x₀ := by
    have hpair : AnalyticAt ℝ (fun x : MixedPoint S => ((x, inp x), (1 : ℝ))) x₀ :=
      (hinp_an x₀).prod analyticAt_const
    have hcomp := AnalyticAt.comp (g := Φ) (f := fun x : MixedPoint S => ((x, inp x), (1 : ℝ)))
      (hΦ _ ⟨hx₀V.2, right_mem_Icc.mpr zero_le_one⟩) hpair
    exact analyticAt_pi_iff.mp hcomp 0
  exact han.congr hloc

end StepBox

#print axioms StepBox.sol_unique
#print axioms StepBox.map_analytic

end Hilbert16.TerminalAnnuli
