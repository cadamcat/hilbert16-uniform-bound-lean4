import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedProjections
/-!
# Real analyticity of bounded fields and fast-layer profile bounds

The real restriction of a bounded holomorphic field is jointly analytic on
its domain, and complexification preserves norms. Mixed profiles with
positive rates stay inside their amplitude room over the normalized interval.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

/-- Real vectors embed linearly into complex vectors. -/
def complexifyLinear (n : ℕ) : Space n →L[ℝ] ComplexSpace n :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

@[simp] theorem complexifyLinear_apply {n : ℕ} (x : Space n) :
    complexifyLinear n x = complexify x := by
  ext i
  simp [complexifyLinear, complexify]

/-- The real restriction of a bounded holomorphic field is analytic at every
point of its complex domain. -/
theorem bounded_field_real_analytic {n : ℕ} (f : BoundedAnalyticField n)
    (c : Space n) (hc : complexify c ∈ f.domain) : AnalyticAt ℝ f.realValue c := by
  have hfc : AnalyticAt ℝ f.value (complexifyLinear n c) := by
    simpa only [complexifyLinear_apply] using (f.analytic _ hc).restrictScalars (𝕜 := ℝ)
  have hcomp : AnalyticAt ℝ (fun x => f.value (complexifyLinear n x)) c :=
    hfc.comp ((complexifyLinear n).analyticAt c)
  have hreal : AnalyticAt ℝ (fun x => Complex.reCLM (f.value (complexifyLinear n x))) c :=
    (Complex.reCLM.analyticAt _).comp hcomp
  have heq : (fun x => Complex.reCLM (f.value (complexifyLinear n x))) = f.realValue := by
    funext x
    simp [BoundedAnalyticField.realValue, complexify]
    rfl
  rwa [heq] at hreal

/-- Complexification preserves norms. -/
theorem norm_complexify {n : ℕ} (x : Space n) : ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using
      norm_le_pi_norm (complexify x) j

/-- Mixed profiles with positive rates never leave the amplitude room over
the normalized interval: every exponential layer is at most one. -/
theorem mixedProfiles_norm_le (R : MixedRateList) (L W : ℝ) (e : Space R.count)
    (t : ℝ) (ht0 : 0 ≤ t) (hL : 0 < L)
    (hrate : ∀ j, 0 < R.rate (W / L) j) :
    ‖mixedProfiles R L W t e‖ ≤ ‖e‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  have harg : -R.rate (W / L) j * L * t ≤ 0 := by
    have hnn : 0 ≤ R.rate (W / L) j * L * t :=
      mul_nonneg (mul_nonneg (le_of_lt (hrate j)) hL.le) ht0
    have heqneg : -R.rate (W / L) j * L * t = -(R.rate (W / L) j * L * t) := by
      ring
    rw [heqneg]
    exact neg_nonpos.mpr hnn
  have hexp : Real.exp (-R.rate (W / L) j * L * t) ≤ 1 := by
    calc Real.exp (-R.rate (W / L) j * L * t) ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr harg
      _ = 1 := Real.exp_zero
  have hEq : mixedProfiles R L W t e j =
      e j * Real.exp (-R.rate (W / L) j * L * t) := rfl
  calc ‖mixedProfiles R L W t e j‖
      = ‖e j‖ * Real.exp (-R.rate (W / L) j * L * t) := by
        rw [hEq, norm_mul]
        simp only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    _ ≤ ‖e j‖ * 1 :=
        mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
    _ = ‖e j‖ := mul_one _
    _ ≤ ‖e‖ := norm_le_pi_norm _ _

#print axioms bounded_field_real_analytic
#print axioms norm_complexify
#print axioms mixedProfiles_norm_le

section MixedStateDomain

open Set

variable (S : MixedSpec) (amp inRad pSlack maxSlope : ℝ)

/-- Linear-exponent left profiles: rate cleared, globally continuous. -/
def mixedLinLeft (S : MixedSpec)
    (x : Space (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))))
    (t : ℝ) : Space S.left.count :=
  fun j => (mixedLeft S.left.count S.right.count S.ordinaryDimension x j) *
    Real.exp (-((S.left.intercept j : ℝ) *
      mixedLength S.left.count S.right.count S.ordinaryDimension x +
      (S.left.slope j : ℝ) *
        mixedSlope S.left.count S.right.count S.ordinaryDimension x) * t)

/-- Linear-exponent right profiles. -/
def mixedLinRight (S : MixedSpec)
    (x : Space (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))))
    (t : ℝ) : Space S.right.count :=
  fun j => (mixedRight S.left.count S.right.count S.ordinaryDimension x j) *
    Real.exp (-((S.right.intercept j : ℝ) *
      mixedLength S.left.count S.right.count S.ordinaryDimension x +
      (S.right.slope j : ℝ) *
        mixedSlope S.left.count S.right.count S.ordinaryDimension x) * t)

/-- The state domain: admitted parameters, state in the spec tube, and linear
profile rooms (division-free, hence open). -/
def mixedStateDomain :
    Set (Space (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) ×
      ℝ × ℝ) :=
  {w | w.1 ∈ undampedMixedDomain S amp inRad pSlack maxSlope ∧
    |w.2.2 - S.stateCenter| < S.stateRadius ∧
    ‖mixedLinLeft S w.1 w.2.1‖ < S.profileRadius ∧
    ‖mixedLinRight S w.1 (1 - w.2.1)‖ < S.profileRadius}

/-- Joint continuity of the scalar projections pulled back to the product. -/
theorem mixedLengthFst_cont :
    Continuous fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
        mixedLength S.left.count S.right.count S.ordinaryDimension w.1 :=
  (mixedLength_cont _ _ _).comp continuous_fst

theorem mixedSlopeFst_cont :
    Continuous fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
        mixedSlope S.left.count S.right.count S.ordinaryDimension w.1 :=
  (mixedSlope_cont _ _ _).comp continuous_fst

theorem mixedLeftCoordFst_cont (j : Fin S.left.count) :
    Continuous fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
        mixedLeft S.left.count S.right.count S.ordinaryDimension w.1 j :=
  (continuous_apply j).comp ((mixedLeft_cont _ _ _).comp continuous_fst)

theorem mixedRightCoordFst_cont (j : Fin S.right.count) :
    Continuous fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
        mixedRight S.left.count S.right.count S.ordinaryDimension w.1 j :=
  (continuous_apply j).comp ((mixedRight_cont _ _ _).comp continuous_fst)

theorem mixedTimeFst_cont :
    Continuous fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
        w.2.1 :=
  continuous_fst.comp continuous_snd

/-- Linear-exponent profiles are jointly continuous. -/
theorem mixedLinLeft_cont :
    Continuous fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
        mixedLinLeft S w.1 w.2.1 := by
  rw [continuous_pi_iff]
  intro j
  simp only [mixedLinLeft]
  have hlin : Continuous fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
        (S.left.intercept j : ℝ) *
          mixedLength S.left.count S.right.count S.ordinaryDimension w.1 +
        (S.left.slope j : ℝ) *
          mixedSlope S.left.count S.right.count S.ordinaryDimension w.1 :=
    (continuous_const.mul (mixedLengthFst_cont S)).add
      (continuous_const.mul (mixedSlopeFst_cont S))
  have hexp : Continuous fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
        Real.exp (-((S.left.intercept j : ℝ) *
          mixedLength S.left.count S.right.count S.ordinaryDimension w.1 +
        (S.left.slope j : ℝ) *
          mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) * w.2.1) :=
    Real.continuous_exp.comp (by
      have h := ((hlin.mul (mixedTimeFst_cont S)).neg)
      exact h.congr (fun w => by simp only [Pi.neg_apply, Pi.mul_apply, ← neg_mul]))
  exact (mixedLeftCoordFst_cont S j).mul hexp

theorem mixedLinRight_cont :
    Continuous fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
        mixedLinRight S w.1 w.2.1 := by
  rw [continuous_pi_iff]
  intro j
  simp only [mixedLinRight]
  have hlin : Continuous fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
        (S.right.intercept j : ℝ) *
          mixedLength S.left.count S.right.count S.ordinaryDimension w.1 +
        (S.right.slope j : ℝ) *
          mixedSlope S.left.count S.right.count S.ordinaryDimension w.1 :=
    (continuous_const.mul (mixedLengthFst_cont S)).add
      (continuous_const.mul (mixedSlopeFst_cont S))
  have hexp : Continuous fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
        Real.exp (-((S.right.intercept j : ℝ) *
          mixedLength S.left.count S.right.count S.ordinaryDimension w.1 +
        (S.right.slope j : ℝ) *
          mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) * w.2.1) :=
    Real.continuous_exp.comp (by
      have h := ((hlin.mul (mixedTimeFst_cont S)).neg)
      exact h.congr (fun w => by simp only [Pi.neg_apply, Pi.mul_apply, ← neg_mul]))
  exact (mixedRightCoordFst_cont S j).mul hexp

/-- Right linear profiles at mirrored time are jointly continuous. -/
theorem mixedLinRightOneMinus_cont :
    Continuous fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
        mixedLinRight S w.1 (1 - w.2.1) := by
  rw [continuous_pi_iff]
  intro j
  simp only [mixedLinRight]
  have hlin : Continuous fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
        (S.right.intercept j : ℝ) *
          mixedLength S.left.count S.right.count S.ordinaryDimension w.1 +
        (S.right.slope j : ℝ) *
          mixedSlope S.left.count S.right.count S.ordinaryDimension w.1 :=
    (continuous_const.mul (mixedLengthFst_cont S)).add
      (continuous_const.mul (mixedSlopeFst_cont S))
  have htime : Continuous fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
        (1 : ℝ) - w.2.1 :=
    continuous_const.sub (mixedTimeFst_cont S)
  have hexp : Continuous fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
        Real.exp (-((S.right.intercept j : ℝ) *
          mixedLength S.left.count S.right.count S.ordinaryDimension w.1 +
        (S.right.slope j : ℝ) *
          mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) * (1 - w.2.1)) :=
    Real.continuous_exp.comp (by
      have h := ((hlin.mul htime).neg)
      exact h.congr (fun w => by simp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply,
        ← neg_mul]))
  exact (mixedRightCoordFst_cont S j).mul hexp

theorem mixedStateDomain_open : IsOpen (mixedStateDomain S amp inRad pSlack maxSlope) := by
  unfold mixedStateDomain
  refine IsOpen.inter ?_ ?_
  · exact (undampedMixedDomain_open S amp inRad pSlack maxSlope).preimage
      continuous_fst
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt
        (((continuous_snd.comp continuous_snd).sub continuous_const).abs)
        continuous_const
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt (mixedLinLeft_cont S).norm
      continuous_const
  · exact isOpen_lt (mixedLinRightOneMinus_cont S).norm
      continuous_const

/-- Profiles at admitted parameters over the normalized interval stay in the
analytic room, given amplitude smallness. -/
theorem mixedProfiles_mem (hampS : amp < S.profileRadius)
    (x : Space (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))))
    (hx : x ∈ undampedMixedDomain S amp inRad pSlack maxSlope)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖mixedProfiles S.left (mixedLength S.left.count S.right.count S.ordinaryDimension x)
        (mixedSlope S.left.count S.right.count S.ordinaryDimension x) t
        (mixedLeft S.left.count S.right.count S.ordinaryDimension x)‖ < S.profileRadius ∧
    ‖mixedProfiles S.right (mixedLength S.left.count S.right.count S.ordinaryDimension x)
        (mixedSlope S.left.count S.right.count S.ordinaryDimension x) (1 - t)
        (mixedRight S.left.count S.right.count S.ordinaryDimension x)‖ < S.profileRadius := by
  obtain ⟨hLpos, hWpos, hSlope, hleft, hright, hfastL, hfastR, hE, hD, hz, hη⟩ := hx
  have hL : (0 : ℝ) < mixedLength S.left.count S.right.count S.ordinaryDimension x :=
    hLpos
  have hrateL : ∀ j, 0 < S.left.rate
      (mixedSlope S.left.count S.right.count S.ordinaryDimension x /
        mixedLength S.left.count S.right.count S.ordinaryDimension x) j :=
    fun j => (mixed_rate_pos_iff S.left _ _ hL _).mpr ((Set.mem_iInter.mp hleft) j)
  have hrateR : ∀ j, 0 < S.right.rate
      (mixedSlope S.left.count S.right.count S.ordinaryDimension x /
        mixedLength S.left.count S.right.count S.ordinaryDimension x) j :=
    fun j => (mixed_rate_pos_iff S.right _ _ hL _).mpr ((Set.mem_iInter.mp hright) j)
  have h1mt : (0 : ℝ) ≤ 1 - t := sub_nonneg.mpr ht.2
  constructor
  · exact lt_of_le_of_lt
      (mixedProfiles_norm_le S.left _ _ _ _ ht.1 hL hrateL)
      (hE.trans hampS)
  · exact lt_of_le_of_lt
      (mixedProfiles_norm_le S.right _ _ _ _ h1mt hL hrateR)
      (hD.trans hampS)

/-- The undamped mixed field: length times the bounded factor on profiles. -/
def mixedField
    (x : Space (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))))
    (t z : ℝ) : ℝ :=
  mixedLength S.left.count S.right.count S.ordinaryDimension x *
    S.field.realValue (Fin.append (Fin.append (Fin.append
      (mixedProfiles S.left (mixedLength S.left.count S.right.count S.ordinaryDimension x)
        (mixedSlope S.left.count S.right.count S.ordinaryDimension x) t
        (mixedLeft S.left.count S.right.count S.ordinaryDimension x))
      (mixedProfiles S.right (mixedLength S.left.count S.right.count S.ordinaryDimension x)
        (mixedSlope S.left.count S.right.count S.ordinaryDimension x) (1 - t)
        (mixedRight S.left.count S.right.count S.ordinaryDimension x)))
      (fun _ : Fin 1 => z))
      (mixedParam S.left.count S.right.count S.ordinaryDimension x))

/-- True profiles agree with linear profiles wherever the length is nonzero. -/
theorem mixedTrue_eqLin (x : Space (1 + (1 + (S.left.count +
    (S.right.count + (1 + S.ordinaryDimension))))))
    (hLne : mixedLength S.left.count S.right.count
      S.ordinaryDimension x ≠ 0) (t : ℝ) (j : Fin S.left.count) :
    mixedProfiles S.left (mixedLength S.left.count S.right.count S.ordinaryDimension x)
      (mixedSlope S.left.count S.right.count S.ordinaryDimension x) t
      (mixedLeft S.left.count S.right.count S.ordinaryDimension x) j =
    mixedLinLeft S x t j := by
  have hrate : S.left.rate (mixedSlope S.left.count S.right.count S.ordinaryDimension x /
      mixedLength S.left.count S.right.count S.ordinaryDimension x) j *
      mixedLength S.left.count S.right.count S.ordinaryDimension x =
      (S.left.intercept j : ℝ) *
        mixedLength S.left.count S.right.count S.ordinaryDimension x +
      (S.left.slope j : ℝ) * mixedSlope S.left.count S.right.count S.ordinaryDimension x := by
    rw [mul_comm]
    exact (mixed_linear_rate_eq S.left _ _ hLne j).symm
  simp only [mixedProfiles, mixedLinLeft, neg_mul, hrate]

theorem mixedTrue_eqLin_right (x : Space (1 + (1 + (S.left.count +
    (S.right.count + (1 + S.ordinaryDimension))))))
    (hLne : mixedLength S.left.count S.right.count
      S.ordinaryDimension x ≠ 0) (t : ℝ) (j : Fin S.right.count) :
    mixedProfiles S.right (mixedLength S.left.count S.right.count S.ordinaryDimension x)
      (mixedSlope S.left.count S.right.count S.ordinaryDimension x) t
      (mixedRight S.left.count S.right.count S.ordinaryDimension x) j =
    mixedLinRight S x t j := by
  have hrate : S.right.rate (mixedSlope S.left.count S.right.count S.ordinaryDimension x /
      mixedLength S.left.count S.right.count S.ordinaryDimension x) j *
      mixedLength S.left.count S.right.count S.ordinaryDimension x =
      (S.right.intercept j : ℝ) *
        mixedLength S.left.count S.right.count S.ordinaryDimension x +
      (S.right.slope j : ℝ) * mixedSlope S.left.count S.right.count S.ordinaryDimension x := by
    rw [mul_comm]
    exact (mixed_linear_rate_eq S.right _ _ hLne j).symm
  simp only [mixedProfiles, mixedLinRight, neg_mul, hrate]

/-- Complexification distributes over block appends. -/
theorem complexify_append {m n : ℕ} (A : Space m) (B : Space n) :
    complexify (Fin.append A B) = Fin.append (complexify A) (complexify B) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
    simp only [complexify, Fin.append_left, Fin.append_right]

/-- The undamped mixed field is analytic on the state domain. -/
theorem mixedField_analytic (hampS : amp < S.profileRadius)
    (hpSlackS : pSlack < S.parameterRadius) :
    AnalyticOnNhd ℝ (fun w : Space (1 + (1 + (S.left.count +
      (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
        mixedField S w.1 w.2.1 w.2.2)
      (mixedStateDomain S amp inRad pSlack maxSlope) := by
  intro w hw
  obtain ⟨hxdom, hz, hElin, hHlin⟩ := hw
  obtain ⟨hLpos, hWpos, hSlope, hleft, hright, hfastL, hfastR, hE, hD, hzp, hη⟩ := hxdom
  have hLne : mixedLength S.left.count S.right.count S.ordinaryDimension w.1 ≠ 0 :=
    ne_of_gt hLpos
  have hLatL : AnalyticAt ℝ (fun w : Space (1 + (1 + (S.left.count +
      (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
      mixedLength S.left.count S.right.count S.ordinaryDimension w.1) w :=
    ((mixedLength_analytic _ _ _ _ (Set.mem_univ _)).comp analyticAt_fst)
  have hWatW : AnalyticAt ℝ (fun w : Space (1 + (1 + (S.left.count +
      (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
      mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) w :=
    ((mixedSlope_analytic _ _ _ _ (Set.mem_univ _)).comp analyticAt_fst)
  have hT : AnalyticAt ℝ (fun w : Space (1 + (1 + (S.left.count +
      (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ => w.2.1) w :=
    analyticAt_fst.comp analyticAt_snd
  have hZ : AnalyticAt ℝ (fun w : Space (1 + (1 + (S.left.count +
      (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ => w.2.2) w :=
    analyticAt_snd.comp analyticAt_snd
  have hCat : AnalyticAt ℝ (fun w : Space (1 + (1 + (S.left.count +
      (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
      mixedSlope S.left.count S.right.count S.ordinaryDimension w.1 /
        mixedLength S.left.count S.right.count S.ordinaryDimension w.1) w :=
    hWatW.div hLatL hLne
  have hRateL : ∀ j : Fin S.left.count, AnalyticAt ℝ (fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
      S.left.rate (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1 /
        mixedLength S.left.count S.right.count S.ordinaryDimension w.1) j) w := by
    intro j
    simp only [MixedRateList.rate]
    exact (analyticAt_const.add ((analyticAt_const.mul hCat)))
  have hRateR : ∀ j : Fin S.right.count, AnalyticAt ℝ (fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
      S.right.rate (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1 /
        mixedLength S.left.count S.right.count S.ordinaryDimension w.1) j) w := by
    intro j
    simp only [MixedRateList.rate]
    exact (analyticAt_const.add ((analyticAt_const.mul hCat)))
  have hEat : ∀ j : Fin S.left.count, AnalyticAt ℝ (fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
      mixedLeft S.left.count S.right.count S.ordinaryDimension w.1 j) w := fun j =>
    (((mixedLeft_coord_analytic _ _ _ j) _ (Set.mem_univ _)).comp analyticAt_fst)
  have hDat : ∀ j : Fin S.right.count, AnalyticAt ℝ (fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
      mixedRight S.left.count S.right.count S.ordinaryDimension w.1 j) w := fun j =>
    (((mixedRight_coord_analytic _ _ _ j) _ (Set.mem_univ _)).comp analyticAt_fst)
  have hPat : ∀ k : Fin S.ordinaryDimension, AnalyticAt ℝ (fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
      mixedParam S.left.count S.right.count S.ordinaryDimension w.1 k) w := fun k =>
    (((mixedParam_coord_analytic _ _ _ k) _ (Set.mem_univ _)).comp analyticAt_fst)
  have hProfL : ∀ k : Fin S.left.count, AnalyticAt ℝ (fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
      mixedProfiles S.left (mixedLength S.left.count S.right.count S.ordinaryDimension w.1)
        (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) w.2.1
        (mixedLeft S.left.count S.right.count S.ordinaryDimension w.1) k) w := by
    intro k
    show AnalyticAt ℝ (fun w : Space (1 + (1 + (S.left.count +
        (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
      mixedLeft S.left.count S.right.count S.ordinaryDimension w.1 k *
        Real.exp (-S.left.rate (mixedSlope S.left.count S.right.count
          S.ordinaryDimension w.1 /
          mixedLength S.left.count S.right.count S.ordinaryDimension w.1) k *
          mixedLength S.left.count S.right.count S.ordinaryDimension w.1 * w.2.1)) w
    have hexpArg : AnalyticAt ℝ (fun w : Space (1 + (1 + (S.left.count +
        (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
        -S.left.rate (mixedSlope S.left.count S.right.count
          S.ordinaryDimension w.1 /
          mixedLength S.left.count S.right.count S.ordinaryDimension w.1) k *
          mixedLength S.left.count S.right.count S.ordinaryDimension w.1 * w.2.1) w := by
      refine (((hRateL k).mul hLatL).mul hT).neg.congr ?_
      filter_upwards with v
      simp only [Pi.neg_apply, Pi.mul_apply, neg_mul]
    exact (hEat k).mul (AnalyticAt.rexp' hexpArg)
  have hProfR : ∀ k : Fin S.right.count, AnalyticAt ℝ (fun w : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
      mixedProfiles S.right (mixedLength S.left.count S.right.count S.ordinaryDimension w.1)
        (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) (1 - w.2.1)
        (mixedRight S.left.count S.right.count S.ordinaryDimension w.1) k) w := by
    intro k
    show AnalyticAt ℝ (fun w : Space (1 + (1 + (S.left.count +
        (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
      mixedRight S.left.count S.right.count S.ordinaryDimension w.1 k *
        Real.exp (-S.right.rate (mixedSlope S.left.count S.right.count
          S.ordinaryDimension w.1 /
          mixedLength S.left.count S.right.count S.ordinaryDimension w.1) k *
          mixedLength S.left.count S.right.count S.ordinaryDimension w.1 * (1 - w.2.1))) w
    have hexpArg : AnalyticAt ℝ (fun w : Space (1 + (1 + (S.left.count +
        (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
        -S.right.rate (mixedSlope S.left.count S.right.count
          S.ordinaryDimension w.1 /
          mixedLength S.left.count S.right.count S.ordinaryDimension w.1) k *
          mixedLength S.left.count S.right.count S.ordinaryDimension w.1 * (1 - w.2.1)) w := by
      refine (((hRateR k).mul hLatL).mul ((analyticAt_const (v := (1 : ℝ))).sub hT)).neg.congr ?_
      filter_upwards with v
      simp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply, neg_mul]
    exact (hDat k).mul (AnalyticAt.rexp' hexpArg)
  have hargs : AnalyticAt ℝ (fun w : Space (1 + (1 + (S.left.count +
      (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
      Fin.append (Fin.append (Fin.append
        (mixedProfiles S.left (mixedLength S.left.count S.right.count S.ordinaryDimension w.1)
          (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) w.2.1
          (mixedLeft S.left.count S.right.count S.ordinaryDimension w.1))
        (mixedProfiles S.right (mixedLength S.left.count S.right.count S.ordinaryDimension w.1)
          (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) (1 - w.2.1)
          (mixedRight S.left.count S.right.count S.ordinaryDimension w.1)))
        (fun _ : Fin 1 => w.2.2))
        (mixedParam S.left.count S.right.count S.ordinaryDimension w.1)) w := by
    refine AnalyticAt.pi fun i => ?_
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
        · simp only [Fin.append_left]
          exact hProfL k
        · simp only [Fin.append_left, Fin.append_right]
          exact hProfR k
      · simp only [Fin.append_left, Fin.append_right, Fin.append_right]
        have hZ1 : AnalyticAt ℝ (fun w : Space (1 + (1 + (S.left.count +
            (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
            (fun _ : Fin 1 => w.2.2) k) w := by
          fin_cases k
          simpa using hZ
        exact hZ1
    · simp only [Fin.append_right, Fin.append_right, Fin.append_right]
      exact hPat k
  have hmem : complexify (Fin.append (Fin.append (Fin.append
      (mixedProfiles S.left (mixedLength S.left.count S.right.count S.ordinaryDimension w.1)
        (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) w.2.1
        (mixedLeft S.left.count S.right.count S.ordinaryDimension w.1))
      (mixedProfiles S.right (mixedLength S.left.count S.right.count S.ordinaryDimension w.1)
        (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) (1 - w.2.1)
        (mixedRight S.left.count S.right.count S.ordinaryDimension w.1)))
      (fun _ : Fin 1 => w.2.2))
      (mixedParam S.left.count S.right.count S.ordinaryDimension w.1)) ∈ S.field.domain := by
    have eL : mixedProfiles S.left (mixedLength S.left.count S.right.count
        S.ordinaryDimension w.1)
        (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) w.2.1
        (mixedLeft S.left.count S.right.count S.ordinaryDimension w.1) =
        mixedLinLeft S w.1 w.2.1 :=
      funext fun j => mixedTrue_eqLin S w.1 hLne w.2.1 j
    have eR : mixedProfiles S.right (mixedLength S.left.count S.right.count
        S.ordinaryDimension w.1)
        (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) (1 - w.2.1)
        (mixedRight S.left.count S.right.count S.ordinaryDimension w.1) =
        mixedLinRight S w.1 (1 - w.2.1) :=
      funext fun j => mixedTrue_eqLin_right S w.1 hLne (1 - w.2.1) j
    have nL : ‖mixedProfiles S.left (mixedLength S.left.count S.right.count
        S.ordinaryDimension w.1)
        (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) w.2.1
        (mixedLeft S.left.count S.right.count S.ordinaryDimension w.1)‖ < S.profileRadius := by
      rw [eL]
      exact hElin
    have nR : ‖mixedProfiles S.right (mixedLength S.left.count S.right.count
        S.ordinaryDimension w.1)
        (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) (1 - w.2.1)
        (mixedRight S.left.count S.right.count S.ordinaryDimension w.1)‖ < S.profileRadius := by
      rw [eR]
      exact hHlin
    have nLc : ‖complexify (mixedProfiles S.left
        (mixedLength S.left.count S.right.count S.ordinaryDimension w.1)
        (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) w.2.1
        (mixedLeft S.left.count S.right.count S.ordinaryDimension w.1))‖ <
        S.profileRadius := by
      rw [norm_complexify]
      exact nL
    have nRc : ‖complexify (mixedProfiles S.right
        (mixedLength S.left.count S.right.count S.ordinaryDimension w.1)
        (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) (1 - w.2.1)
        (mixedRight S.left.count S.right.count S.ordinaryDimension w.1))‖ <
        S.profileRadius := by
      rw [norm_complexify]
      exact nR
    have nzC : ‖((w.2.2 : ℝ) : ℂ) - ((S.stateCenter : ℝ) : ℂ)‖ < S.stateRadius := by
      have h1 : ((w.2.2 : ℝ) : ℂ) - ((S.stateCenter : ℝ) : ℂ) =
          ((w.2.2 - S.stateCenter : ℝ) : ℂ) := by
        simp [Complex.ofReal_sub]
      rw [h1, Complex.norm_real, Real.norm_eq_abs]
      exact hz
    have nPc : ‖complexify (mixedParam S.left.count S.right.count S.ordinaryDimension w.1) -
        complexify S.parameterCenter‖ < S.parameterRadius := by
      have heq : complexify (mixedParam S.left.count S.right.count S.ordinaryDimension w.1) -
          complexify S.parameterCenter =
          complexify (mixedParam S.left.count S.right.count S.ordinaryDimension w.1 -
            S.parameterCenter) := by
        funext j
        simp [complexify, Pi.sub_apply, Complex.ofReal_sub]
      rw [heq, norm_complexify]
      exact hη.trans hpSlackS
    have base := S.larger_room
      (complexify (mixedProfiles S.left (mixedLength S.left.count S.right.count
        S.ordinaryDimension w.1)
        (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) w.2.1
        (mixedLeft S.left.count S.right.count S.ordinaryDimension w.1)))
      (complexify (mixedProfiles S.right (mixedLength S.left.count S.right.count
        S.ordinaryDimension w.1)
        (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) (1 - w.2.1)
        (mixedRight S.left.count S.right.count S.ordinaryDimension w.1)))
      ((w.2.2 : ℝ) : ℂ)
      (complexify (mixedParam S.left.count S.right.count S.ordinaryDimension w.1))
      nLc nRc nzC nPc
    have hz_eq : complexify (fun _ : Fin 1 => w.2.2) =
        (fun _ : Fin 1 => ((w.2.2 : ℝ) : ℂ)) := rfl
    simpa only [complexify_append, hz_eq] using base
  have hg : AnalyticAt ℝ S.field.realValue ((fun w : Space (1 + (1 + (S.left.count +
      (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
      Fin.append (Fin.append (Fin.append
        (mixedProfiles S.left (mixedLength S.left.count S.right.count S.ordinaryDimension w.1)
          (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) w.2.1
          (mixedLeft S.left.count S.right.count S.ordinaryDimension w.1))
        (mixedProfiles S.right (mixedLength S.left.count S.right.count S.ordinaryDimension w.1)
          (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) (1 - w.2.1)
          (mixedRight S.left.count S.right.count S.ordinaryDimension w.1)))
        (fun _ : Fin 1 => w.2.2))
        (mixedParam S.left.count S.right.count S.ordinaryDimension w.1)) w) :=
    bounded_field_real_analytic S.field _ hmem
  have hRV : AnalyticAt ℝ ((S.field.realValue) ∘ fun w : Space (1 + (1 + (S.left.count +
      (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
      Fin.append (Fin.append (Fin.append
        (mixedProfiles S.left (mixedLength S.left.count S.right.count S.ordinaryDimension w.1)
          (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) w.2.1
          (mixedLeft S.left.count S.right.count S.ordinaryDimension w.1))
        (mixedProfiles S.right (mixedLength S.left.count S.right.count S.ordinaryDimension w.1)
          (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) (1 - w.2.1)
          (mixedRight S.left.count S.right.count S.ordinaryDimension w.1)))
        (fun _ : Fin 1 => w.2.2))
        (mixedParam S.left.count S.right.count S.ordinaryDimension w.1)) w :=
    AnalyticAt.comp (f := fun w : Space (1 + (1 + (S.left.count +
      (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
      Fin.append (Fin.append (Fin.append
        (mixedProfiles S.left (mixedLength S.left.count S.right.count S.ordinaryDimension w.1)
          (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) w.2.1
          (mixedLeft S.left.count S.right.count S.ordinaryDimension w.1))
        (mixedProfiles S.right (mixedLength S.left.count S.right.count S.ordinaryDimension w.1)
          (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) (1 - w.2.1)
          (mixedRight S.left.count S.right.count S.ordinaryDimension w.1)))
        (fun _ : Fin 1 => w.2.2))
        (mixedParam S.left.count S.right.count S.ordinaryDimension w.1)) (x := w)
      hg hargs
  show AnalyticAt ℝ (fun w : Space (1 + (1 + (S.left.count +
      (S.right.count + (1 + S.ordinaryDimension))))) × ℝ × ℝ =>
      mixedLength S.left.count S.right.count S.ordinaryDimension w.1 *
        S.field.realValue (Fin.append (Fin.append (Fin.append
          (mixedProfiles S.left (mixedLength S.left.count S.right.count S.ordinaryDimension w.1)
            (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) w.2.1
            (mixedLeft S.left.count S.right.count S.ordinaryDimension w.1))
          (mixedProfiles S.right (mixedLength S.left.count S.right.count S.ordinaryDimension w.1)
            (mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) (1 - w.2.1)
            (mixedRight S.left.count S.right.count S.ordinaryDimension w.1)))
          (fun _ : Fin 1 => w.2.2))
          (mixedParam S.left.count S.right.count S.ordinaryDimension w.1))) w
  exact hLatL.mul hRV

end MixedStateDomain

#print axioms mixedStateDomain_open
#print axioms mixedProfiles_mem
#print axioms mixedField_analytic

end Hilbert16.TerminalAnnuli
