import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditivePrimitives.InwardIntegral
import Hilbert16.AdditivePrimitives.JetLeibniz
import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowProfileEuler
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordForcing
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordPolynomials
import Hilbert16.Blueprint.Elimination.FormalPrimitives.Truncation
import Hilbert16.Blueprint.Elimination.RadialPrimitives.Box
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialArguments
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfiles
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowPartial
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialWordPartial
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Outer-normalized radial primitives

On an inward radial interval `q ≤ w ≤ R` the triangular word system
`dY_e/dw = w^(d_e - 1) c_e(w) Y_tail` is integrated inward from the outer
anchor `R`, where every word is normalized by its formal truncation of
proportional optimal order `max 1 ⌊ε R⌋`. The independent box variables enter
analytically; the solution is jointly continuous and analytic in them.
Source: `06-additive.tex:813–826,836–968`.
-/

noncomputable section

namespace Hilbert16.AdditivePrimitives

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology BigOperators Interval

section Scales

variable (S : SlowProfileList)

/-- The real scale of a profile slot along the radial path. -/
def radialScale (q w : ℝ) (i : Fin (S.count + 1)) : ℝ :=
  if 0 < additiveSlowWeight S i then Real.rpow w (additiveSlowWeight S i : ℝ)
  else Real.rpow (w / q) (additiveSlowWeight S i : ℝ)

/-- The scale at the outer anchor used by the box. -/
def boxScale (R : ℝ) (i : Fin (S.count + 1)) : ℝ :=
  if 0 < additiveSlowWeight S i then Real.rpow R (additiveSlowWeight S i : ℝ) else 1

theorem radialProfiles_apply (q w : ℝ) (z : ComplexSpace (S.count + 1)) (i : Fin (S.count + 1)) :
    radialProfiles S q w z i = z i * (radialScale S q w i : ℂ) := by
  unfold radialProfiles radialScale
  split_ifs <;> simp

theorem radialScale_nonneg {q w : ℝ} (hq : 0 < q) (hw : 0 < w) (i : Fin (S.count + 1)) :
    0 ≤ radialScale S q w i := by
  unfold radialScale
  split_ifs
  · exact Real.rpow_nonneg hw.le _
  · exact Real.rpow_nonneg (div_pos hw hq).le _

theorem radialScale_le_boxScale {q w R : ℝ} (hq : 0 < q) (hqw : q ≤ w) (hwR : w ≤ R)
    (i : Fin (S.count + 1)) : radialScale S q w i ≤ boxScale S R i := by
  unfold radialScale boxScale
  split_ifs with h
  · exact Real.rpow_le_rpow (hq.le.trans hqw) hwR (by exact_mod_cast h.le)
  · apply Real.rpow_le_one_of_one_le_of_nonpos
    · rw [le_div_iff₀ hq]; linarith
    · have : additiveSlowWeight S i ≤ 0 := not_lt.mp h
      exact_mod_cast this

/-- The scales on the profile slots and `1` on the ordinary slots, as a vector. -/
def radialScaleVec {p : ℕ} (q w : ℝ) : ComplexSpace (S.count + 1 + p) :=
  Fin.append (fun i => (radialScale S q w i : ℂ)) (fun _ : Fin p => 1)

theorem radialArguments_eq {p : ℕ} (q w : ℝ) (z : ComplexSpace (S.count + 1 + p)) :
    radialArguments S q w z = fun i => radialScaleVec S q w i * z i := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [radialArguments, radialScaleVec, radialProfiles_apply, mul_comm]
  · simp [radialArguments, radialScaleVec]

end Scales

section Boxes

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} (C : RadialSlowCoefficients A B D)

/-- Points whose profile and ordinary parts lie in the radii of `C`. -/
def coefInnerBox : Set (ComplexSpace (S.count + 1 + p)) :=
  {x | ‖fun a : Fin (S.count + 1) => x (Fin.castAdd p a)‖ < C.profileRadius ∧
    ‖(fun a : Fin p => x (Fin.natAdd (S.count + 1) a)) - A.parameterCenter‖ < C.parameterRadius}

/-- The box of the formal primitives. -/
def primBox (B : FormalSlowPrimitives A) : Set (ComplexSpace (S.count + 1 + p)) :=
  {x | ‖fun a : Fin (S.count + 1) => x (Fin.castAdd p a)‖ < B.profileRadius ∧
    ‖(fun a : Fin p => x (Fin.natAdd (S.count + 1) a)) - A.parameterCenter‖ < B.parameterRadius}

/-- The margin between the radii of `C` and of the formal primitives. -/
def coefMargin : ℝ :=
  min (B.profileRadius - C.profileRadius) (B.parameterRadius - C.parameterRadius)

theorem coefMargin_pos : 0 < coefMargin C :=
  lt_min (by linarith [C.profileRadius_smaller]) (by linarith [C.parameterRadius_smaller])

theorem norm_profile_sub_le (x y : ComplexSpace (S.count + 1 + p)) :
    ‖(fun a : Fin (S.count + 1) => y (Fin.castAdd p a)) -
      (fun a : Fin (S.count + 1) => x (Fin.castAdd p a))‖ ≤ ‖y - x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => by
    simpa using norm_le_pi_norm (y - x) (Fin.castAdd p a)

theorem norm_param_sub_le (x y : ComplexSpace (S.count + 1 + p)) :
    ‖(fun a : Fin p => y (Fin.natAdd (S.count + 1) a)) -
      (fun a : Fin p => x (Fin.natAdd (S.count + 1) a))‖ ≤ ‖y - x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => by
    simpa using norm_le_pi_norm (y - x) (Fin.natAdd (S.count + 1) a)

theorem closedBall_subset_primBox {x : ComplexSpace (S.count + 1 + p)}
    (hx : x ∈ coefInnerBox C) : Metric.closedBall x (coefMargin C) ⊆ primBox B := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have h1 := norm_profile_sub_le x y
  have h2 := norm_param_sub_le x y
  have hm1 : coefMargin C ≤ B.profileRadius - C.profileRadius := min_le_left _ _
  have hm2 : coefMargin C ≤ B.parameterRadius - C.parameterRadius := min_le_right _ _
  refine ⟨?_, ?_⟩
  · calc ‖fun a : Fin (S.count + 1) => y (Fin.castAdd p a)‖
        ≤ ‖fun a : Fin (S.count + 1) => x (Fin.castAdd p a)‖ +
          ‖(fun a : Fin (S.count + 1) => y (Fin.castAdd p a)) -
            (fun a : Fin (S.count + 1) => x (Fin.castAdd p a))‖ := norm_le_norm_add_norm_sub' _ _
      _ < C.profileRadius + (B.profileRadius - C.profileRadius) := by
          apply add_lt_add_of_lt_of_le hx.1; linarith
      _ = B.profileRadius := by ring
  · calc ‖(fun a : Fin p => y (Fin.natAdd (S.count + 1) a)) - A.parameterCenter‖
        ≤ ‖(fun a : Fin p => x (Fin.natAdd (S.count + 1) a)) - A.parameterCenter‖ +
          ‖(fun a : Fin p => y (Fin.natAdd (S.count + 1) a)) -
            (fun a : Fin p => x (Fin.natAdd (S.count + 1) a))‖ := by
          rw [show (fun a : Fin p => y (Fin.natAdd (S.count + 1) a)) - A.parameterCenter =
            ((fun a : Fin p => x (Fin.natAdd (S.count + 1) a)) - A.parameterCenter) +
            ((fun a : Fin p => y (Fin.natAdd (S.count + 1) a)) -
              (fun a : Fin p => x (Fin.natAdd (S.count + 1) a))) by abel]
          exact norm_add_le _ _
      _ < C.parameterRadius + (B.parameterRadius - C.parameterRadius) := by
          apply add_lt_add_of_lt_of_le hx.2; linarith
      _ = B.parameterRadius := by ring

theorem coefInnerBox_subset : coefInnerBox C ⊆ primBox B := fun x hx =>
  closedBall_subset_primBox C hx (Metric.mem_closedBall_self (coefMargin_pos C).le)

theorem isOpen_radialProfileBox (η : ComplexSpace p) (r σ R : ℝ) :
    IsOpen (radialProfileBox S η r σ R) := by
  have h1 : Continuous fun z : ComplexSpace (S.count + 1 + p) =>
      fun i : Fin (S.count + 1) => z (Fin.castAdd p i) *
        (if 0 < additiveSlowWeight S i then
          (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1) :=
    continuous_pi fun i => (continuous_apply _).mul continuous_const
  have h2 : Continuous fun z : ComplexSpace (S.count + 1 + p) =>
      (fun i : Fin p => z (Fin.natAdd (S.count + 1) i)) - η :=
    (continuous_pi fun i => continuous_apply _).sub continuous_const
  exact (isOpen_lt (continuous_norm.comp h1) continuous_const).inter
    (isOpen_lt (continuous_norm.comp h2) continuous_const)

theorem isOpen_coefBox (R : ℝ) : IsOpen (C.box R) :=
  isOpen_radialProfileBox _ _ _ _

theorem radialArguments_mem_innerBox {q w R : ℝ} (hq : 0 < q) (hqw : q ≤ w) (hwR : w ≤ R)
    {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.box R) :
    radialArguments S q w z ∈ coefInnerBox C := by
  have hprof : (fun a : Fin (S.count + 1) => radialArguments S q w z (Fin.castAdd p a)) =
      radialProfiles S q w (fun i => z (Fin.castAdd p i)) := by
    funext a; simp [radialArguments]
  have hpar : (fun a : Fin p => radialArguments S q w z (Fin.natAdd (S.count + 1) a)) =
      fun a => z (Fin.natAdd (S.count + 1) a) := by
    funext a; simp [radialArguments]
  refine ⟨?_, ?_⟩
  · rw [hprof]
    refine lt_of_le_of_lt ?_ hz.1
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    rw [radialProfiles_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (radialScale_nonneg S hq (hq.trans_le hqw) i)]
    have hb := norm_le_pi_norm (fun i : Fin (S.count + 1) => z (Fin.castAdd p i) *
        (if 0 < additiveSlowWeight S i then
          (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)) i
    have hbs : ‖(if 0 < additiveSlowWeight S i then
        (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ = boxScale S R i := by
      unfold boxScale
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_of_nonneg (Real.rpow_nonneg (hq.le.trans (hqw.trans hwR)) _)
      · simp
    simp only [norm_mul, hbs] at hb
    calc ‖z (Fin.castAdd p i)‖ * radialScale S q w i ≤ ‖z (Fin.castAdd p i)‖ * boxScale S R i :=
          mul_le_mul_of_nonneg_left (radialScale_le_boxScale S hq hqw hwR i) (norm_nonneg _)
      _ ≤ _ := hb
  · rw [hpar]; exact hz.2

end Boxes

section Formal

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} (C : RadialSlowCoefficients A B D)

theorem analyticOnNhd_radialArguments (q w : ℝ) :
    AnalyticOnNhd ℂ (radialArguments S (p := p) q w) univ := by
  intro z _
  rw [show radialArguments S (p := p) q w = fun z => fun i => radialScaleVec S q w i * z i from
    funext fun z => radialArguments_eq S q w z]
  exact AnalyticAt.pi fun i => analyticAt_const.mul
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (S.count + 1 + p) => ℂ) i).analyticAt z)

theorem continuousOn_radialScale {q : ℝ} (hq : 0 < q) (i : Fin (S.count + 1)) :
    ContinuousOn (fun w => radialScale S q w i) (Ioi 0) := by
  unfold radialScale
  split_ifs
  · exact continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
  · exact (continuousOn_id.div_const q).rpow_const fun x hx => Or.inl (div_pos hx hq).ne'

theorem continuousOn_radialArguments {q : ℝ} (hq : 0 < q) :
    ContinuousOn (fun wz : ℝ × ComplexSpace (S.count + 1 + p) => radialArguments S q wz.1 wz.2)
      (Ioi 0 ×ˢ univ) := by
  simp_rw [radialArguments_eq]
  refine continuousOn_pi.2 fun i => ?_
  refine ContinuousOn.mul ?_ ((continuous_apply i).comp continuous_snd).continuousOn
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [radialScaleVec, Fin.append_left]
    exact (Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_radialScale hq a).comp continuousOn_fst fun x hx => hx.1))
  · simp only [radialScaleVec, Fin.append_right]
    exact continuousOn_const

/-- The logarithmic variable of the formal series. -/
def radialLog (q w : ℝ) : ℂ := (Real.log w : ℂ) - (Real.log q : ℂ)

/-- One slow order of the formal primitive, as a finite sum in the logarithm. -/
def formalTerm (B : FormalSlowPrimitives A) (i k j : ℕ) (q w : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) : ℂ :=
  ∑ l ∈ Finset.range (k - i + 1),
    (B.polynomial i k j (radialArguments S q w z)).coeff l * radialLog q w ^ l

/-- The formal truncation of order `J`. -/
def formalWord (B : FormalSlowPrimitives A) (i k J : ℕ) (q w : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) : ℂ :=
  ∑ j ∈ Finset.range J, radialPower (slowWordDegree A.degree i k - j) w * formalTerm B i k j q w z

theorem eval_eq_formalTerm {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) (j : ℕ) {q w R : ℝ}
    (hq : 0 < q) (hqw : q ≤ w) (hwR : w ≤ R) {z : ComplexSpace (S.count + 1 + p)}
    (hz : z ∈ C.box R) :
    (B.polynomial i k j (radialArguments S q w z)).eval (radialLog q w) =
      formalTerm B i k j q w z := by
  have hx := coefInnerBox_subset C (radialArguments_mem_innerBox C hq hqw hwR hz)
  have hdeg := B.log_degree i k j _ hik hk hx.1 hx.2
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  rfl

theorem radialWordPartial_eq {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) (J : ℕ) {q w R : ℝ}
    (hq : 0 < q) (hqw : q ≤ w) (hwR : w ≤ R) {z : ComplexSpace (S.count + 1 + p)}
    (hz : z ∈ C.box R) :
    radialWordPartial B i k J q w z = formalWord B i k J q w z := by
  unfold radialWordPartial FormalSlowPrimitives.truncation formalWord
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Real.log w : ℂ) - (Real.log q : ℂ) = radialLog q w from rfl,
    eval_eq_formalTerm C hik hk j hq hqw hwR hz, ← mul_assoc]
  congr 1
  unfold radialPower
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem analyticOnNhd_formalTerm {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) (j : ℕ) {q w R : ℝ}
    (hq : 0 < q) (hqw : q ≤ w) (hwR : w ≤ R) :
    AnalyticOnNhd ℂ (formalTerm B i k j q w) (C.box R) := by
  intro z hz
  unfold formalTerm
  refine Finset.analyticAt_fun_sum _ fun l _ => ?_
  refine AnalyticAt.mul ?_ analyticAt_const
  have hx := coefInnerBox_subset C (radialArguments_mem_innerBox C hq hqw hwR hz)
  exact (B.analytic i k j l hik hk _ hx).comp (analyticOnNhd_radialArguments q w z (mem_univ _))

theorem analyticOnNhd_formalWord {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) (J : ℕ) {q w R : ℝ}
    (hq : 0 < q) (hqw : q ≤ w) (hwR : w ≤ R) :
    AnalyticOnNhd ℂ (formalWord B i k J q w) (C.box R) := by
  intro z hz
  unfold formalWord
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    analyticAt_const.mul (analyticOnNhd_formalTerm C hik hk j hq hqw hwR z hz)

theorem analyticOnNhd_radialWordPartial {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) (J : ℕ)
    {q w R : ℝ} (hq : 0 < q) (hqw : q ≤ w) (hwR : w ≤ R) :
    AnalyticOnNhd ℂ (radialWordPartial B i k J q w) (C.box R) :=
  (analyticOnNhd_formalWord C hik hk J hq hqw hwR).congr (isOpen_coefBox C R)
    fun z hz => (radialWordPartial_eq C hik hk J hq hqw hwR hz).symm

theorem continuousOn_radialPower (d : ℚ) : ContinuousOn (radialPower d) (Ioi 0) := by
  unfold radialPower
  refine Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
  exact Complex.continuous_ofReal.comp_continuousOn
    (Real.continuousOn_log.mono fun x hx => ne_of_gt hx)

theorem continuousOn_radialLog (q : ℝ) : ContinuousOn (radialLog q) (Ioi 0) := by
  unfold radialLog
  exact (Complex.continuous_ofReal.comp_continuousOn
    (Real.continuousOn_log.mono fun x hx => ne_of_gt hx)).sub continuousOn_const

theorem continuousOn_formalTerm {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) (j : ℕ) {q R : ℝ}
    (hq : 0 < q) : ContinuousOn (fun wz : ℝ × ComplexSpace (S.count + 1 + p) =>
      formalTerm B i k j q wz.1 wz.2) (Icc q R ×ˢ C.box R) := by
  unfold formalTerm
  refine continuousOn_finset_sum _ fun l _ => ?_
  refine ContinuousOn.mul ?_ (((continuousOn_radialLog q).comp continuousOn_fst
    fun x hx => (hq.trans_le hx.1.1 : (0 : ℝ) < x.1)).pow l)
  have hmaps : MapsTo (fun wz : ℝ × ComplexSpace (S.count + 1 + p) =>
      radialArguments S q wz.1 wz.2) (Icc q R ×ˢ C.box R) (primBox B) := fun x hx =>
    coefInnerBox_subset C (radialArguments_mem_innerBox C hq hx.1.1 hx.1.2 hx.2)
  refine (B.analytic i k j l hik hk).continuousOn.comp ?_ hmaps
  exact (continuousOn_radialArguments hq).mono fun x hx =>
    ⟨(hq.trans_le hx.1.1 : (0 : ℝ) < x.1), mem_univ _⟩

theorem continuousOn_formalWord {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) (J : ℕ) {q R : ℝ}
    (hq : 0 < q) : ContinuousOn (fun wz : ℝ × ComplexSpace (S.count + 1 + p) =>
      formalWord B i k J q wz.1 wz.2) (Icc q R ×ˢ C.box R) := by
  unfold formalWord
  refine continuousOn_finset_sum _ fun j _ => ?_
  exact ((continuousOn_radialPower _).comp continuousOn_fst
    fun x hx => (hq.trans_le hx.1.1 : (0 : ℝ) < x.1)).mul (continuousOn_formalTerm C hik hk j hq)

end Formal

section Construction

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} (C : RadialSlowCoefficients A B D)

/-- The proportional outer truncation order. -/
def outerOrder (ε R : ℝ) : ℕ := max 1 ⌊ε * R⌋₊

/-- The integrand of the inward triangular integration. -/
def radialIntegrand (q R : ℝ) (e : Fin length)
    (Y : ℝ → ComplexSpace (S.count + 1 + p) → ℂ) (s : ℝ) (z : ComplexSpace (S.count + 1 + p)) : ℂ :=
  radialPower (A.degree e) s / (s : ℂ) * C.coefficient q R e s z * Y s z

/-- The outer-normalized solution for the subword of length `d` ending at `k`. -/
def radialSolution (ε q R : ℝ) : ℕ → ℕ → ℝ → ComplexSpace (S.count + 1 + p) → ℂ
  | 0, _ => fun _ _ => 1
  | d + 1, k =>
    if h : k - (d + 1) < length then
      fun w z => radialWordPartial B (k - (d + 1)) k (outerOrder ε R) q R z -
        ∫ s in w..R, radialIntegrand C q R ⟨k - (d + 1), h⟩ (radialSolution ε q R d k) s z
    else fun _ _ => 1

theorem radialSolution_succ (ε q R : ℝ) {d k : ℕ} (h : k - (d + 1) < length) :
    radialSolution C ε q R (d + 1) k = fun w z =>
      radialWordPartial B (k - (d + 1)) k (outerOrder ε R) q R z -
        ∫ s in w..R, radialIntegrand C q R ⟨k - (d + 1), h⟩ (radialSolution C ε q R d k) s z := by
  rw [radialSolution, dif_pos h]

theorem paramAnalytic_radialIntegrand {q R : ℝ} (hq : C.threshold < q) (hR : 4 * q < R)
    (e : Fin length) {Y : ℝ → ComplexSpace (S.count + 1 + p) → ℂ}
    (hY : ParamAnalytic (C.box R) Y q R) :
    ParamAnalytic (C.box R) (radialIntegrand C q R e Y) q R := by
  have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
  refine ⟨fun s hs => ?_, ?_⟩
  · intro z hz
    exact (analyticAt_const.mul (C.analytic q R e s hq hR hs z hz)).mul (hY.analytic s hs z hz)
  · unfold radialIntegrand
    refine ContinuousOn.mul (ContinuousOn.mul ?_ (C.continuous q R e hq hR)) hY.continuous
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (continuousOn_radialPower _).comp continuousOn_fst
        fun x hx => (hq0.trans_le hx.1.1 : (0 : ℝ) < x.1)
    · exact Complex.continuous_ofReal.comp_continuousOn continuousOn_fst
    · intro x hx
      exact Complex.ofReal_ne_zero.mpr (hq0.trans_le hx.1.1).ne'

theorem paramAnalytic_radialSolution (ε : ℝ) {q R : ℝ} (hq : C.threshold < q) (hR : 4 * q < R) :
    ∀ d k, d ≤ k → k ≤ length → ParamAnalytic (C.box R) (radialSolution C ε q R d k) q R
  | 0, k, _, _ => ⟨fun _ _ => analyticOnNhd_const, continuousOn_const⟩
  | d + 1, k, hdk, hk => by
    have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
    have hqR : q ≤ R := by linarith
    have h : k - (d + 1) < length := by omega
    rw [radialSolution_succ C ε q R h]
    have hG := paramAnalytic_radialIntegrand C hq hR ⟨k - (d + 1), h⟩
      (paramAnalytic_radialSolution ε hq hR d k (by omega) hk)
    have hP := analyticOnNhd_radialWordPartial C (i := k - (d + 1)) (k := k) (by omega) hk
      (outerOrder ε R) hq0 hqR le_rfl
    refine ⟨fun w hw => ?_, ?_⟩
    · exact hP.sub ((hG.mono hw.1 le_rfl).analyticOnNhd_integral (isOpen_coefBox C R) hw.2)
    · refine ContinuousOn.sub ?_ (hG.continuousOn_primitive hqR)
      exact hP.continuousOn.comp continuousOn_snd fun x hx => hx.2

end Construction

section Soft

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} (C : RadialSlowCoefficients A B D)

/-- The value of the outer-normalized primitive of the word `[i,k)`. -/
def radialValue (ε : ℝ) (i k : ℕ) (q R w : ℝ) (z : ComplexSpace (S.count + 1 + p)) : ℂ :=
  radialSolution C ε q R (k - i) k w z

theorem slowWordDegree_self (d : Fin length → ℚ) (k : ℕ) : slowWordDegree d k k = 0 := by
  unfold slowWordDegree
  exact Finset.sum_eq_zero fun e _ => if_neg (by omega)

theorem radialWordPartial_self {k : ℕ} (hk : k ≤ length) {J : ℕ} (hJ : 1 ≤ J) (q w : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) : radialWordPartial B k k J q w z = 1 := by
  unfold radialWordPartial FormalSlowPrimitives.truncation
  rw [slowWordDegree_self]
  simp only [Rat.cast_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [Finset.sum_eq_single 0]
  · simp [B.empty_word k 0 _ hk]
  · intro j _ hj
    simp [B.empty_word k j _ hk, hj]
  · intro h; simp at h; omega

theorem radialValue_self (ε : ℝ) (k : ℕ) (q R w : ℝ) (z : ComplexSpace (S.count + 1 + p)) :
    radialValue C ε k k q R w z = 1 := by
  simp [radialValue, radialSolution]

theorem radialValue_word (ε : ℝ) {q R : ℝ} (e : Fin length) {k : ℕ} (hek : e.val < k) :
    radialValue C ε e.val k q R = fun w z =>
      radialWordPartial B e.val k (outerOrder ε R) q R z -
        ∫ s in w..R, radialIntegrand C q R e (radialSolution C ε q R (k - (e.val + 1)) k) s z := by
  unfold radialValue
  obtain ⟨d, hd⟩ : ∃ d, k - e.val = d + 1 := ⟨k - e.val - 1, by omega⟩
  have hd' : k - (e.val + 1) = d := by omega
  have he : k - (d + 1) = e.val := by omega
  have h : k - (d + 1) < length := by rw [he]; exact e.isLt
  rw [hd, hd', radialSolution_succ C ε q R h]
  have hfin : (⟨k - (d + 1), h⟩ : Fin length) = e := Fin.ext he
  rw [hfin]
  simp only [he]

theorem hasDerivAt_inward {q R : ℝ} (hq : C.threshold < q) (hR : 4 * q < R)
    (e : Fin length) {Y : ℝ → ComplexSpace (S.count + 1 + p) → ℂ}
    (hY : ParamAnalytic (C.box R) Y q R) (P : ℂ) {w : ℝ} (hw : w ∈ Ioo q R)
    {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.box R) :
    HasDerivAt (fun t => P - ∫ s in t..R, radialIntegrand C q R e Y s z)
      (radialIntegrand C q R e Y w z) w := by
  have hG := paramAnalytic_radialIntegrand C hq hR e hY
  have hc : ContinuousOn (fun s => radialIntegrand C q R e Y s z) (Icc q R) :=
    hG.continuousOn_slice hz
  have hint : IntervalIntegrable (fun s => radialIntegrand C q R e Y s z) volume w R :=
    (hc.mono (Icc_subset_Icc hw.1.le le_rfl)).intervalIntegrable_of_Icc hw.2.le
  have hmeas : StronglyMeasurableAtFilter (fun s => radialIntegrand C q R e Y s z) (𝓝 w) :=
    (hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo w hw
  have hca : ContinuousAt (fun s => radialIntegrand C q R e Y s z) w :=
    hc.continuousAt (Icc_mem_nhds hw.1 hw.2)
  have h := (intervalIntegral.integral_hasDerivAt_left hint hmeas hca).const_sub P
  simpa only [neg_neg] using h

theorem radialValue_hasDerivAt (ε : ℝ) {q R : ℝ} (hq : C.threshold < q) (hR : 4 * q < R)
    (e : Fin length) {k : ℕ} (hek : e.val < k) (hk : k ≤ length) {w : ℝ} (hw : w ∈ Ioo q R)
    {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.box R) :
    HasDerivAt (fun t => radialValue C ε e.val k q R t z)
      (radialPower (A.degree e) w / (w : ℂ) * C.coefficient q R e w z *
        radialValue C ε (e.val + 1) k q R w z) w := by
  rw [radialValue_word C ε e hek]
  exact hasDerivAt_inward C hq hR e
    (paramAnalytic_radialSolution C ε hq hR (k - (e.val + 1)) k (by omega) hk) _ hw hz

theorem radialValue_outer (ε : ℝ) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) (q R : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) :
    radialValue C ε i k q R R z = radialWordPartial B i k (max 1 ⌊ε * R⌋₊) q R z := by
  rcases Nat.lt_or_ge i k with h | h
  · have hi : i < length := lt_of_lt_of_le h hk
    have := radialValue_word C ε (q := q) (R := R) ⟨i, hi⟩ h
    simp only at this
    rw [this]
    simp [outerOrder]
  · have hik' : i = k := le_antisymm hik h
    subst hik'
    rw [radialValue_self, radialWordPartial_self hk (le_max_left _ _)]

end Soft

section FormalDerivative

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} (C : RadialSlowCoefficients A B D)

theorem hasDerivAt_radialScale {q w : ℝ} (hq : 0 < q) (hw : 0 < w) (a : Fin (S.count + 1)) :
    HasDerivAt (fun t => radialScale S q t a)
      ((additiveSlowWeight S a : ℝ) * radialScale S q w a / w) w := by
  unfold radialScale
  split_ifs
  · have h := Real.hasDerivAt_rpow_const (p := (additiveSlowWeight S a : ℝ)) (Or.inl hw.ne')
    refine h.congr_deriv ?_
    rw [Real.rpow_sub_one hw.ne']
    simp only [Real.rpow_eq_pow]
    ring
  · have h1 : HasDerivAt (fun t : ℝ => t / q) (1 / q) w := (hasDerivAt_id w).div_const q
    have h := (Real.hasDerivAt_rpow_const (p := (additiveSlowWeight S a : ℝ))
      (Or.inl (div_pos hw hq).ne')).comp w h1
    refine h.congr_deriv ?_
    rw [Real.rpow_sub_one (div_pos hw hq).ne']
    simp only [Real.rpow_eq_pow]
    field_simp

/-- The radial velocity of the arguments: the Euler field divided by `w`. -/
def radialVelocity (q w : ℝ) (z : ComplexSpace (S.count + 1 + p)) : ComplexSpace (S.count + 1 + p) :=
  Fin.append (fun a => ((additiveSlowWeight S a : ℝ) / w : ℝ) * radialArguments S q w z (Fin.castAdd p a))
    (fun _ : Fin p => 0)

theorem hasDerivAt_radialArguments {q w : ℝ} (hq : 0 < q) (hw : 0 < w)
    (z : ComplexSpace (S.count + 1 + p)) :
    HasDerivAt (fun t => radialArguments S q t z) (radialVelocity (S := S) q w z) w := by
  simp_rw [radialArguments_eq]
  rw [hasDerivAt_pi]
  intro i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [radialScaleVec, Fin.append_left, radialVelocity, radialArguments_eq]
    have h := ((hasDerivAt_radialScale (S := S) hq hw a).ofReal_comp).mul_const (z (Fin.castAdd p a))
    convert h using 1
    push_cast; ring
  · simp only [radialScaleVec, Fin.append_right, radialVelocity]
    simpa using (hasDerivAt_const w (z (Fin.natAdd (S.count + 1) b)))

theorem fderiv_radialVelocity (f : ComplexSpace (S.count + 1 + p) → ℂ) (q w : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) :
    fderiv ℂ f (radialArguments S q w z) (radialVelocity (S := S) q w z) =
      (w : ℂ)⁻¹ * slowProfileEuler (additiveSlowWeight S) f (radialArguments S q w z) := by
  rw [fderiv_apply_eq_sum, Fin.sum_univ_add]
  simp only [radialVelocity, Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero,
    add_zero, slowProfileEuler, coordDeriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  push_cast
  ring

theorem hasDerivAt_radialLog (q : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (radialLog q) ((w : ℂ)⁻¹) w := by
  unfold radialLog
  have h := ((Real.hasDerivAt_log hw.ne').ofReal_comp).sub_const ((Real.log q : ℝ) : ℂ)
  convert h using 1
  push_cast; ring

/-- The derivative of one slow order of the formal primitive along the radial path. -/
def formalTermDeriv (B : FormalSlowPrimitives A) (i k j : ℕ) (q w : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) : ℂ :=
  (w : ℂ)⁻¹ * ∑ l ∈ Finset.range (k - i + 1),
    (slowProfileEuler (additiveSlowWeight S) (fun y => (B.polynomial i k j y).coeff l)
        (radialArguments S q w z) * radialLog q w ^ l +
      (B.polynomial i k j (radialArguments S q w z)).coeff l * ((l : ℂ) * radialLog q w ^ (l - 1)))

theorem hasDerivAt_formalTerm {i k : ℕ} (hik : i ≤ k) (hk : k ≤ length) (j : ℕ) {q w R : ℝ}
    (hq : 0 < q) (hqw : q ≤ w) (hwR : w ≤ R) {z : ComplexSpace (S.count + 1 + p)}
    (hz : z ∈ C.box R) :
    HasDerivAt (fun t => formalTerm B i k j q t z) (formalTermDeriv B i k j q w z) w := by
  have hw : 0 < w := hq.trans_le hqw
  have hx := coefInnerBox_subset C (radialArguments_mem_innerBox C hq hqw hwR hz)
  unfold formalTerm formalTermDeriv
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun l _ => ?_
  have hb : HasFDerivAt (fun y => (B.polynomial i k j y).coeff l)
      (fderiv ℂ (fun y => (B.polynomial i k j y).coeff l) (radialArguments S q w z))
      (radialArguments S q w z) :=
    ((B.analytic i k j l hik hk _ hx).differentiableAt).hasFDerivAt
  have h1 := (hb.restrictScalars ℝ).comp_hasDerivAt w (hasDerivAt_radialArguments hq hw z)
  have h2 := (hasDerivAt_radialLog q hw).pow l
  have h3 := h1.mul h2
  refine h3.congr_deriv ?_
  rw [ContinuousLinearMap.coe_restrictScalars', fderiv_radialVelocity]
  simp only [Pi.pow_apply, Function.comp_apply]
  ring

end FormalDerivative

section Powers

theorem radialPower_add (x y : ℚ) (w : ℝ) :
    radialPower (x + y) w = radialPower x w * radialPower y w := by
  unfold radialPower; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem radialPower_sub_nat (x : ℚ) (n : ℕ) (w : ℝ) :
    radialPower (x - n) w = radialPower x w * Complex.exp (-(Real.log w : ℂ)) ^ n := by
  unfold radialPower; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring

theorem hasDerivAt_radialPower (d : ℚ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (radialPower d) ((d : ℂ) * radialPower d w / (w : ℂ)) w := by
  unfold radialPower
  have h := (((Real.hasDerivAt_log hw.ne').ofReal_comp).const_mul (d : ℂ)).cexp
  refine h.congr_deriv ?_
  push_cast; ring

theorem norm_radialPower (d : ℚ) {w : ℝ} (hw : 0 < w) :
    ‖radialPower d w‖ = w ^ (d : ℝ) := by
  unfold radialPower
  rw [show ((d : ℂ) * (Real.log w : ℂ)) = (((d : ℝ) * Real.log w : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal, Real.rpow_def_of_pos hw, mul_comm]

theorem radialPower_ne_zero (d : ℚ) (w : ℝ) : radialPower d w ≠ 0 := Complex.exp_ne_zero _

theorem slowWordDegree_cons {length : ℕ} (d : Fin length → ℚ) (e : Fin length) {k : ℕ}
    (hek : e.val < k) : slowWordDegree d e.val k = d e + slowWordDegree d (e.val + 1) k := by
  unfold slowWordDegree
  have h : ∀ e' : Fin length, (if e.val ≤ e'.val ∧ e'.val < k then d e' else 0) =
      (if e' = e then d e' else 0) + (if e.val + 1 ≤ e'.val ∧ e'.val < k then d e' else 0) := by
    intro e'
    by_cases he : e' = e
    · subst he; simp [hek]
    · have hne : e'.val ≠ e.val := fun h => he (Fin.ext h)
      by_cases h1 : e.val ≤ e'.val ∧ e'.val < k
      · rw [if_pos h1, if_neg he, if_pos ⟨by omega, h1.2⟩, zero_add]
      · rw [if_neg h1, if_neg he, if_neg (by omega), add_zero]
  rw [Finset.sum_congr rfl fun e' _ => h e', Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem sum_triangle_comm {M : Type*} [AddCommMonoid M] (J : ℕ) (h : ℕ → ℕ → M) :
    ∑ a ∈ Finset.range J, ∑ b ∈ Finset.range (J - a), h a b =
      ∑ b ∈ Finset.range J, ∑ a ∈ Finset.range (J - b), h a b :=
  Finset.sum_comm' fun a b => by simp only [Finset.mem_range]; omega

end Powers

section Forcing

open Polynomial

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} (C : RadialSlowCoefficients A B D)

/-- The formal triangular equation along the radial path. -/
theorem formalTerm_forcing (e : Fin length) {k : ℕ} (hek : e.val < k) (hk : k ≤ length) (j : ℕ)
    {q w R : ℝ} (hq : 0 < q) (hqw : q ≤ w) (hwR : w ≤ R) {z : ComplexSpace (S.count + 1 + p)}
    (hz : z ∈ C.box R) :
    (w : ℂ) * formalTermDeriv B e.val k j q w z +
        (((slowWordDegree A.degree e.val k : ℚ) : ℂ) - j) * formalTerm B e.val k j q w z =
      ∑ a ∈ Finset.range (j + 1), A.coefficient e a (radialArguments S q w z) *
        formalTerm B (e.val + 1) k (j - a) q w z := by
  have hw : 0 < w := hq.trans_le hqw
  have hw0 : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  set x := radialArguments S q w z with hxdef
  have hx := coefInnerBox_subset C (radialArguments_mem_innerBox C hq hqw hwR hz)
  rw [← hxdef] at hx
  set L := radialLog q w
  set N := k - e.val with hN
  have hN' : k - (e.val + 1) + 1 = N := by omega
  set b : ℕ → ℂ := fun l => (B.polynomial e.val k j x).coeff l with hb
  have hbN : b (N + 1) = 0 := by
    have hdeg := B.log_degree e.val k j x hek.le hk hx.1 hx.2
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  -- the Euler terms from the equation
  have heq : ∀ l, slowProfileEuler (additiveSlowWeight S) (fun y => (B.polynomial e.val k j y).coeff l) x =
      (slowWordForcing A B.polynomial e k j x).coeff l -
        ((slowWordDegree A.degree e.val k : ℂ) - (j : ℂ)) * b l - ((l + 1 : ℕ) : ℂ) * b (l + 1) := by
    intro l
    have := B.equation e k j l x hek hk hx.1 hx.2
    simp only [hb]
    linear_combination this
  have hshift : ∑ l ∈ Finset.range (N + 1), b l * ((l : ℂ) * L ^ (l - 1)) =
      ∑ l ∈ Finset.range (N + 1), ((l + 1 : ℕ) : ℂ) * b (l + 1) * L ^ l := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ, hbN]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
    exact Finset.sum_congr rfl fun l _ => by rw [Nat.add_sub_cancel]; ring
  unfold formalTermDeriv formalTerm
  rw [← mul_assoc, mul_inv_cancel₀ hw0, one_mul]
  simp only [← hxdef] at *
  have hsum : ∑ l ∈ Finset.range (N + 1),
      (slowProfileEuler (additiveSlowWeight S) (fun y => (B.polynomial e.val k j y).coeff l) x * L ^ l +
        b l * ((l : ℂ) * L ^ (l - 1))) +
      (((slowWordDegree A.degree e.val k : ℚ) : ℂ) - j) * ∑ l ∈ Finset.range (N + 1), b l * L ^ l =
      ∑ l ∈ Finset.range (N + 1), (slowWordForcing A B.polynomial e k j x).coeff l * L ^ l := by
    rw [Finset.sum_add_distrib, hshift, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [heq l]
    ring
  simp only [hb] at hsum
  rw [hsum]
  simp only [slowWordForcing, finset_sum_coeff, coeff_C_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hN', Finset.mul_sum, Finset.sum_range_succ]
  have hz' : (B.polynomial (e.val + 1) k (j - a) x).coeff N = 0 := by
    have hdeg := B.log_degree (e.val + 1) k (j - a) x (by omega) hk hx.1 hx.2
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hz', mul_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end Forcing

section WordDerivative

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} (C : RadialSlowCoefficients A B D)

/-- The radial derivative of a formal truncation, written with the truncated slow
coefficients of the first letter. -/
def formalWordDeriv (B : FormalSlowPrimitives A) (e : Fin length) (k J : ℕ) (q w : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) : ℂ :=
  radialPower (A.degree e) w / (w : ℂ) * ∑ b ∈ Finset.range J,
    radialPower (slowWordDegree A.degree (e.val + 1) k - b) w * formalTerm B (e.val + 1) k b q w z *
      radialSlowPartial A e (J - b) q w z

/-- The local substitution residual of a formal truncation. -/
def formalResidual (e : Fin length) (k J : ℕ) (q R s : ℝ) (z : ComplexSpace (S.count + 1 + p)) : ℂ :=
  radialPower (A.degree e) s / (s : ℂ) * ∑ b ∈ Finset.range J,
    radialPower (slowWordDegree A.degree (e.val + 1) k - b) s * formalTerm B (e.val + 1) k b q s z *
      (C.coefficient q R e s z - radialSlowPartial A e (J - b) q s z)

theorem hasDerivAt_formalWord (e : Fin length) {k : ℕ} (hek : e.val < k) (hk : k ≤ length) (J : ℕ)
    {q w R : ℝ} (hq : 0 < q) (hqw : q ≤ w) (hwR : w ≤ R) {z : ComplexSpace (S.count + 1 + p)}
    (hz : z ∈ C.box R) :
    HasDerivAt (fun t => formalWord B e.val k J q t z) (formalWordDeriv B e k J q w z) w := by
  have hw : 0 < w := hq.trans_le hqw
  have hw0 : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  unfold formalWord
  have hsum := HasDerivAt.fun_sum (u := Finset.range J) (fun j _ =>
    (hasDerivAt_radialPower (slowWordDegree A.degree e.val k - j) hw).mul
      (hasDerivAt_formalTerm C hek.le hk j hq hqw hwR hz))
  refine hsum.congr_deriv ?_
  -- use the formal equation on every slow order
  have hj : ∀ j ∈ Finset.range J,
      ((slowWordDegree A.degree e.val k - j : ℚ) : ℂ) * radialPower (slowWordDegree A.degree e.val k - j) w /
          (w : ℂ) * formalTerm B e.val k j q w z +
        radialPower (slowWordDegree A.degree e.val k - j) w * formalTermDeriv B e.val k j q w z =
      (w : ℂ)⁻¹ * ∑ a ∈ Finset.range (j + 1), radialPower (slowWordDegree A.degree e.val k - j) w *
        (A.coefficient e a (radialArguments S q w z) * formalTerm B (e.val + 1) k (j - a) q w z) := by
    intro j _
    have h := formalTerm_forcing C e hek hk j hq hqw hwR hz
    rw [← Finset.mul_sum, ← h]
    field_simp
    push_cast
    ring
  rw [Finset.sum_congr rfl hj, ← Finset.mul_sum]
  have hflip := Finset.sum_range_diag_flip J (fun a b => radialPower
      (slowWordDegree A.degree e.val k - ((a + b : ℕ) : ℚ)) w *
        (A.coefficient e a (radialArguments S q w z) * formalTerm B (e.val + 1) k b q w z))
  have hcongr : ∀ j ∈ Finset.range J, ∑ a ∈ Finset.range (j + 1),
      radialPower (slowWordDegree A.degree e.val k - j) w *
        (A.coefficient e a (radialArguments S q w z) * formalTerm B (e.val + 1) k (j - a) q w z) =
      ∑ a ∈ Finset.range (j + 1), radialPower
        (slowWordDegree A.degree e.val k - ((a + (j - a) : ℕ) : ℚ)) w *
          (A.coefficient e a (radialArguments S q w z) * formalTerm B (e.val + 1) k (j - a) q w z) := by
    intro j _
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [show a + (j - a) = j by omega]
  rw [Finset.sum_congr rfl hcongr, hflip, sum_triangle_comm]
  unfold formalWordDeriv
  rw [div_eq_mul_inv, mul_comm (radialPower (A.degree e) w) (w : ℂ)⁻¹, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold radialSlowPartial
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [slowWordDegree_cons A.degree e hek]
  have h1 : radialPower (A.degree e + slowWordDegree A.degree (e.val + 1) k - ((a + b : ℕ) : ℚ)) w =
      radialPower (A.degree e) w * (radialPower (slowWordDegree A.degree (e.val + 1) k - b) w *
        Complex.exp (-(Real.log w : ℂ)) ^ a) := by
    rw [← radialPower_sub_nat, ← radialPower_add]
    congr 1
    push_cast
    ring
  rw [h1]
  ring

theorem formalResidual_eq (e : Fin length) {k : ℕ} (hek : e.val < k) (J : ℕ) (q R s : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) :
    radialIntegrand C q R e (fun t y => formalWord B (e.val + 1) k J q t y) s z -
      formalWordDeriv B e k J q s z = formalResidual C e k J q R s z := by
  unfold radialIntegrand formalWordDeriv formalResidual formalWord
  rw [mul_assoc (radialPower (A.degree e) s / (s : ℂ)), ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

end WordDerivative

end Hilbert16.AdditivePrimitives
