import Mathlib.Analysis.ODE.ExistUnique
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.EquationLipschitz
import Hilbert16.AdditiveA.Pending.EquationLipschitzBall
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveA.Pending.FieldReal
import Hilbert16.AdditiveA.Pending.InnerRoom
import Hilbert16.AdditiveA.Pending.LateralFlow
import Hilbert16.AdditiveA.Pending.ParametersAnalytic
import Hilbert16.AdditiveA.Pending.ParametersBox
import Hilbert16.AdditiveA.Pending.PathDerivative
import Hilbert16.AdditiveA.Pending.PathProfiles
import Hilbert16.AdditiveA.Pending.PathReal
import Hilbert16.AdditiveA.Pending.PrincipalEquation
import Hilbert16.AdditiveA.Pending.PrincipalLog
import Hilbert16.AdditiveA.Pending.ProfileSum
import Hilbert16.AdditiveA.Pending.RealEndpoint
import Hilbert16.AdditiveA.Pending.SlopePrimitive
import Hilbert16.AdditiveA.Pending.SlowIntegral
import Hilbert16.AdditiveA.Pending.SlowIntegralSub
import Hilbert16.AdditiveA.Pending.SlowIntegralSum
import Hilbert16.AdditiveA.Pending.TransformNorm
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAArguments
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# The conjugacy formula is the passage along the passage path

For a point of the passage room and fitting frozen moduli, the conjugacy
formula of the lateral construction is the endpoint value of the transform of
the transported linear coordinate along the passage path. This curve solves
the principal equation, which does not depend on the frozen moduli or on the
lateral determination; the linear coordinate stays in its disk because the
homogeneous propagator has modulus at most one along the path and the slow
part of the slope has small integral. ODE uniqueness makes the formula
independent of the frozen moduli, the determination and the slope primitive;
on real arguments it is the real transfer.

Source: `06-additive.tex:129–170,1065–1072`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : AdditiveASpec}

/-- The exponential of the increment of a slope primitive along the passage
path has modulus at most `3/2`: the linear part integrates to the action
increment, whose real part has the damped sign, and the slow part of the
slope has integral at most `1/4`. Source: `06-additive.tex:146–170`. -/
theorem passage_exp_bound (L : AdditiveALateralLinearization S) {θ s ε κ : ℝ} {upper : Bool}
    {p : ℂ × ℂ × AdditiveABoundedPoint S} (h : PassageRoom L θ s ε κ upper p) {q' R : ℝ}
    (hgood : GoodModuli L p.1 p.2.1 q' R) {Λ : AdditiveLateralPoint S → ℂ}
    (hΛ : IsSlopePrimitive L upper q' R Λ)
    (hmem : ∀ τ ∈ Icc (0 : ℝ) 1,
      passagePoint S p (passagePath S p.1 p.2.2.1 p.2.1 τ) ∈ lateralPolygonDomain L upper q' R)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖Complex.exp (Λ (passagePoint S p (passagePath S p.1 p.2.2.1 p.2.1 τ)) -
      Λ (passagePoint S p (passagePath S p.1 p.2.2.1 p.2.1 0)))‖ ≤ 3 / 2 := by
  obtain ⟨z, Q, δ, χ, v, η⟩ := p
  dsimp only [passagePoint] at hmem ⊢
  set a := passageParameters S Q δ χ η with ha
  set γ := passagePath S z δ Q with hγ
  set γ' := passagePathDeriv S z δ Q with hγ'
  set D := actionSegment S z Q 1 - actionSegment S z Q 0 with hD
  set e : Fin S.slow.count → ℝ := fun j => ((S.slow.exponent j : ℚ) : ℝ) with he
  have hδ : ‖δ‖ < 1 / 1024 := lt_of_lt_of_le h.correction (min_le_left _ _)
  have hθL : L.geometry.threshold < q' := lt_of_le_of_lt (le_max_right _ _) hgood.1
  have hR : 4 * q' < R := by
    obtain ⟨-, h1, h2, h3, h4⟩ := hgood
    have := h.clocks.2.1
    linarith
  have hq1 : 1 < ‖z‖ :=
    lt_of_le_of_lt h.one_le (lt_of_lt_of_le h.clocks.1 (Complex.re_le_norm z))
  have hq0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hQ3 : 3 * ‖z‖ < ‖Q‖ := h.clocks.2.1
  have hQ0 : Q ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨hinner, hqre⟩ := inner_mem_innerRoom L h.one_le h.angle_pos h.angle_le h.clocks hgood
  have hlogq := lateral_logarithm_eq_log L.geometry upper hθL hR hinner.1 (Or.inl hqre)
  have hB := S.field.bound_positive
  have hsR := S.stateRadius_positive
  have hpR := S.profileRadius_positive
  -- the state-slope part of the slope along the path
  set G : ℝ → ℂ := fun t => deriv (fun u => S.field.value (principalArguments S z Q (γ t) χ η u))
    (L.graph upper q' R (z, γ t, a)) with hG
  set φ : ℝ → ℂ := fun t => Λ (z, γ t, a) - (S.sign : ℂ) * (t : ℂ) * D with hφdef
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0 ∧ ‖z‖ / 5 ≤ ‖γ t‖ ∧
      (‖z‖ + actionParameter S t * ‖Q - z‖) / 5 ≤ ‖γ t‖ ∧
      ‖γ t‖ ≤ 2 * (‖z‖ + actionParameter S t * ‖Q - z‖) := by
    intro t ht
    obtain ⟨-, -, -, hlow, hup, -⟩ := passagePath_geometry (S := S) L h.one_le h.slope_nonneg
      h.angle_pos h.angle_le h.deviation_le h.clocks hδ h.correction_im h.correction_tilt hgood ht
    have hτ' : 0 ≤ actionParameter S t := by
      unfold actionParameter; split_ifs <;> linarith [ht.1, ht.2]
    have : ‖z‖ / 5 ≤ ‖γ t‖ := by
      have : 0 ≤ actionParameter S t * ‖Q - z‖ := mul_nonneg hτ' (norm_nonneg _)
      linarith
    exact ⟨norm_pos_iff.mp (by linarith), this, hlow, hup⟩
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (G t / γ t * γ' t) t := by
    intro t ht
    obtain ⟨hmemr, hpoly, hside, -, -, -⟩ := passagePath_geometry (S := S) L h.one_le
      h.slope_nonneg h.angle_pos h.angle_le h.deviation_le h.clocks hδ h.correction_im h.correction_tilt hgood ht
    obtain ⟨hne, hder, -⟩ := passagePath_hasDerivAt (S := S) hmemr
    have hw0 : γ t ≠ 0 := (hpath t ht).1
    have hlogw := lateral_logarithm_eq_log L.geometry upper hθL hR hpoly hside
    have heq := fun u => additiveAEquation_eq_principal (S := S) L.geometry upper q' R (Q := Q)
      (δ := δ) χ η u hq0 hw0 hlogw hlogq
    have hfield : additiveAFieldValue L.geometry S upper q' R (z, γ t, a) =
        fun u => S.field.value (principalArguments S z Q (γ t) χ η u) := by
      funext u
      unfold additiveAFieldValue
      rw [(heq u).1]
    have hslope : additiveALinearSlope L.geometry S upper q' R (z, γ t, a)
        (L.graph upper q' R (z, γ t, a)) = (S.sign : ℂ) * (1 + δ * z / γ t) + G t / γ t := by
      unfold additiveALinearSlope additiveAStateSlope
      rw [(heq 0).2.1, hfield]
    have h1 := (hΛ _ (hmem t ht)).comp t hder
    have h2 : HasDerivAt (fun t : ℝ => (S.sign : ℂ) * (t : ℂ) * D) ((S.sign : ℂ) * D) t := by
      have := (((hasDerivAt_id t).ofReal_comp).const_mul (S.sign : ℂ)).mul_const D
      simpa using this
    have h3 : HasDerivAt φ (additiveALinearSlope L.geometry S upper q' R (z, γ t, a)
        (L.graph upper q' R (z, γ t, a)) * γ' t - (S.sign : ℂ) * D) t := h1.sub h2
    refine h3.congr_deriv ?_
    rw [hslope]
    have hγ't : γ' t = D / (1 + δ * z / γ t) := rfl
    rw [hγ't]
    have hk : (1 + δ * z / γ t) * (D / (1 + δ * z / γ t)) = D := mul_div_cancel₀ D hne
    linear_combination (S.sign : ℂ) * hk
  -- the bound of the slow part
  set M : ℝ := ‖χ‖ * (4 * S.field.bound / (S.profileRadius * S.stateRadius)) with hM
  have hM0 : 0 ≤ M := by positivity
  have hh : ∀ t ∈ Icc (0 : ℝ) 1, ‖G t / γ t * γ' t‖ ≤ M * ∑ j,
      (if e j < 0 then (‖z‖ / ‖γ t‖) ^ (-e j) else (‖γ t‖ / ‖Q‖) ^ e j) * ‖Q - z‖ / ‖γ t‖ := by
    intro t ht
    obtain ⟨hmemr, -, -, -, -, -⟩ := passagePath_geometry (S := S) L h.one_le
      h.slope_nonneg h.angle_pos h.angle_le h.deviation_le h.clocks hδ h.correction_im h.correction_tilt hgood ht
    obtain ⟨-, -, hderb⟩ := passagePath_hasDerivAt (S := S) hmemr
    obtain ⟨hw0, hw5, -, -⟩ := hpath t ht
    have hwpos : 0 < ‖γ t‖ := norm_pos_iff.mpr hw0
    have hcorr : ‖δ * z / γ t‖ ≤ 1 / 2 := by
      rw [norm_div, norm_mul, div_le_iff₀ hwpos]
      have : ‖δ‖ * ‖z‖ ≤ 1 / 1024 * ‖z‖ := mul_le_mul_of_nonneg_right hδ.le (norm_nonneg _)
      nlinarith
    have hγ'b : ‖γ' t‖ ≤ 2 * ‖Q - z‖ := hderb hcorr
    have hx := hmem t ht
    have hxpar : (z, γ t, a) ∈
        additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q' R :=
      ⟨hx.1, Or.inl (Or.inl hx.2.1), hx.2.2⟩
    have hgr := L.graph_small upper q' R _ hθL hR hxpar
    have hgr' : ‖L.graph upper q' R (z, γ t, a)‖ < S.stateRadius / 2 := by
      have := L.stateRadius_small
      linarith
    have hXle := passage_profiles_le L h hgood ht
    have hXS : ‖principalSlowProfiles S z Q (γ t) χ‖ < S.profileRadius := by
      have := h.amplitudes
      have hmin : min L.profileRadius S.profileRadius ≤ S.profileRadius := min_le_right _ _
      dsimp only at hXle
      linarith
    have hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius :=
      lt_trans h.parameters L.parameterRadius_small
    have hGb := (principalEquation_lipschitz (S := S) (δ := δ) hw0 hXS hη).2 _ hgr'
    have hsum := principalSlowProfiles_norm_le (S := S) hq0 hQ0 hw0 χ
    set St := ∑ j, (if e j < 0 then (‖z‖ / ‖γ t‖) ^ (-e j) else (‖γ t‖ / ‖Q‖) ^ e j) with hSt
    have hS0 : 0 ≤ St := Finset.sum_nonneg fun j _ => by
      split_ifs <;> exact Real.rpow_nonneg (by positivity) _
    have hrw : ∑ j, (if e j < 0 then (‖z‖ / ‖γ t‖) ^ (-e j) else (‖γ t‖ / ‖Q‖) ^ e j) *
        ‖Q - z‖ / ‖γ t‖ = St * ‖Q - z‖ / ‖γ t‖ := by
      rw [hSt, Finset.sum_mul, Finset.sum_div]
    rw [hrw]
    have hGt : ‖G t‖ ≤ 2 * S.field.bound * (‖χ‖ * St) / (S.profileRadius * S.stateRadius) := by
      refine hGb.trans ?_
      gcongr
    rw [norm_mul, norm_div]
    calc ‖G t‖ / ‖γ t‖ * ‖γ' t‖
        ≤ (2 * S.field.bound * (‖χ‖ * St) / (S.profileRadius * S.stateRadius)) / ‖γ t‖ *
          (2 * ‖Q - z‖) := by gcongr
      _ = M * (St * ‖Q - z‖ / ‖γ t‖) := by rw [hM]; field_simp; ring
  have hconst : M * ∑ j, slowIntegralConstant (e j) < 1 / 4 := by
    have := h.damping
    unfold slowPathConstant at this
    rw [hM]
    exact this
  have hnz : ∀ j, e j ≠ 0 := fun j => by
    simp only [he, ne_eq, Rat.cast_eq_zero]; exact S.slow.nonzero j
  have hb : 0 ≤ ‖Q - z‖ := norm_nonneg _
  have hBb : ‖z‖ + ‖Q - z‖ ≤ 2 * ‖Q‖ := by
    have := norm_sub_le Q z
    linarith
  have hza : 0 < ‖z‖ := by linarith
  -- the variation of φ
  have hvar : ‖φ τ - φ 0‖ ≤ M * ∑ j, slowIntegralConstant (e j) := by
    rcases S.sign_choice with hs | hs
    · have hpar : ∀ t, actionParameter S t = t := fun t => by simp [actionParameter, hs]
      exact slow_integral_sum_sub_le hza hb hBb hnz (g := fun t => ‖γ t‖)
        (fun t ht => by simpa [hpar] using (hpath t ht).2.2) hφ hM0 hh le_rfl hτ.1 hτ.2
    · have hs' : ¬ S.sign = -1 := by rw [hs]; norm_num
      have hpar : ∀ t, actionParameter S t = 1 - t := fun t => by simp [actionParameter, hs']
      have hmap : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have key := slow_integral_sum_sub_le hza hb hBb hnz (g := fun t => ‖γ (1 - t)‖)
        (φ := fun t => φ (1 - t)) (h := fun t => -(G (1 - t) / γ (1 - t) * γ' (1 - t)))
        (fun t ht => by
          have := (hpath (1 - t) (hmap t ht)).2.2
          simpa [hpar] using this)
        (fun t ht => (hφ (1 - t) (hmap t ht)).comp_const_sub 1 t) hM0
        (fun t ht => by rw [norm_neg]; exact hh (1 - t) (hmap t ht))
        (t₀ := 1 - τ) (t₁ := 1) (by linarith [hτ.2]) (by linarith [hτ.1]) le_rfl
      simp only [sub_self, sub_sub_cancel] at key
      rwa [norm_sub_rev] at key
  -- the action part has nonpositive real part
  have hlogQ : 0 ≤ Real.log ‖Q‖ := Real.log_nonneg (by linarith)
  have hreQ : 0 < (Q - z).re := lt_of_le_of_lt (mul_nonneg h.slope_nonneg hlogQ) h.clocks.2.2.1
  have hre : ((S.sign : ℂ) * (τ : ℂ) * D).re ≤ 0 := by
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
    rcases S.sign_choice with hs | hs
    · have hDv : D = Q - z := by
        simp only [hD, actionSegment, actionParameter, hs, ite_true]; push_cast; ring
      rw [hs, hDv]
      nlinarith [hτ.1]
    · have hs' : ¬ S.sign = -1 := by rw [hs]; norm_num
      have hDv : D = z - Q := by
        simp only [hD, actionSegment, actionParameter, hs', ite_false]; push_cast; ring
      rw [hs, hDv, Complex.sub_re]
      rw [Complex.sub_re] at hreQ
      nlinarith [hτ.1]
  have hdecomp : Λ (z, γ τ, a) - Λ (z, γ 0, a) = (φ τ - φ 0) + (S.sign : ℂ) * (τ : ℂ) * D := by
    simp only [hφdef, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
    ring
  rw [hdecomp, Complex.norm_exp, Complex.add_re]
  have h14 : ‖φ τ - φ 0‖ ≤ 1 / 4 := by linarith
  calc Real.exp ((φ τ - φ 0).re + ((S.sign : ℂ) * (τ : ℂ) * D).re)
      ≤ Real.exp (1 / 4) := by
        apply Real.exp_le_exp.mpr
        have := Complex.re_le_norm (φ τ - φ 0)
        linarith
    _ ≤ 1 / (1 - 1 / 4) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ ≤ 3 / 2 := by norm_num

/-- Damping along the passage path: the exponential of the increment of a
slope primitive has modulus at most `3/2`. Source: `06-additive.tex:146–170`. -/
theorem passage_damping (L : AdditiveALateralLinearization S) {θ s ε κ : ℝ} {upper : Bool}
    {p : ℂ × ℂ × AdditiveABoundedPoint S} (h : PassageRoom L θ s ε κ upper p) {q' R : ℝ}
    (hgood : GoodModuli L p.1 p.2.1 q' R) {Λ : AdditiveLateralPoint S → ℂ}
    (hΛ : IsSlopePrimitive L upper q' R Λ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    passagePoint S p (passagePath S p.1 p.2.2.1 p.2.1 τ) ∈ lateralPolygonDomain L upper q' R ∧
      ‖Complex.exp (Λ (passagePoint S p (passagePath S p.1 p.2.2.1 p.2.1 τ)) -
        Λ (passagePoint S p (passagePath S p.1 p.2.2.1 p.2.1 0)))‖ ≤ 3 / 2 := by
  have hδ : ‖p.2.2.1‖ < 1 / 1024 := lt_of_lt_of_le h.correction (min_le_left _ _)
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1,
      passagePoint S p (passagePath S p.1 p.2.2.1 p.2.1 τ) ∈ lateralPolygonDomain L upper q' R :=
    fun τ hτ => ⟨(inner_mem_innerRoom L h.one_le h.angle_pos h.angle_le h.clocks hgood).1,
      (passagePath_geometry (S := S) L h.one_le h.slope_nonneg h.angle_pos h.angle_le
        h.deviation_le h.clocks hδ h.correction_im h.correction_tilt hgood hτ).2.1,
      passageParameters_mem_box L h hgood⟩
  exact ⟨hmem τ hτ, passage_exp_bound L h hgood hΛ hmem hτ⟩

/-- The transported curve along the passage path starts at the input state,
ends at the conjugacy formula, solves the principal equation and stays in
half the state disk. Source: `06-additive.tex:1065–1072`. -/
theorem passage_curve (L : AdditiveALateralLinearization S) {θ s ε κ : ℝ} {upper : Bool}
    {p : ℂ × ℂ × AdditiveABoundedPoint S} (h : PassageRoom L θ s ε κ upper p) {q' R : ℝ}
    (hgood : GoodModuli L p.1 p.2.1 q' R) {Λ : AdditiveLateralPoint S → ℂ}
    (hΛ : IsSlopePrimitive L upper q' R Λ) :
    ∃ V : ℝ → ℂ, V 0 = p.2.2.2.2.1 ∧ V 1 = framedPassage L upper q' R Λ p ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ‖V τ‖ ≤ S.stateRadius / 2 ∧
        HasDerivAt V (principalEquation S p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2
          (passagePath S p.1 p.2.2.1 p.2.1 τ) (V τ) * passagePathDeriv S p.1 p.2.2.1 p.2.1 τ) τ := by
  set γ := passagePath S p.1 p.2.2.1 p.2.1 with hγ
  set a := passageParameters S p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2 with ha
  have hδ : ‖p.2.2.1‖ < 1 / 1024 := lt_of_lt_of_le h.correction (min_le_left _ _)
  have hθL : L.geometry.threshold < q' := lt_of_le_of_lt (le_max_right _ _) hgood.1
  have hR : 4 * q' < R := by
    obtain ⟨-, h1, h2, h3, h4⟩ := hgood
    have := h.clocks.2.1
    linarith
  have hq0 : p.1 ≠ 0 := by
    intro h0
    have := h.clocks.1
    rw [h0, Complex.zero_re] at this
    linarith [h.one_le]
  have hqn : 0 < ‖p.1‖ := norm_pos_iff.mpr hq0
  have hroom0 : (p.1, p.2.2.1, p.1) ∈ inverseActionRoom := by
    refine ⟨by linarith, by linarith, ?_⟩
    show -(‖p.1‖ * ‖p.1‖ / 2) < (p.1 * starRingEnd ℂ p.1).re
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    nlinarith
  have hroom1 : (p.1, p.2.2.1, p.2.1) ∈ inverseActionRoom :=
    clockRoom_mem_inverseActionRoom h.one_le h.slope_nonneg h.angle_pos
      (h.angle_le.trans (by linarith [L.geometry.tilt_small])) h.clocks (by linarith)
  have hγ0 := passagePath_zero (S := S) hroom0 hroom1
  have hγ1 := passagePath_one (S := S) (Q := p.2.1) hroom0
  obtain ⟨hinner, hqre⟩ := inner_mem_innerRoom L h.one_le h.angle_pos h.angle_le h.clocks hgood
  have hx0 : (p.1, γ 0, a) ∈ lateralPolygonDomain L upper q' R :=
    (passage_damping L h hgood hΛ ⟨le_refl 0, zero_le_one⟩).1
  have hxpar : ∀ τ ∈ Icc (0 : ℝ) 1, (p.1, γ τ, a) ∈
      additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q' R := by
    intro τ hτ
    obtain ⟨h1, h2, h3⟩ := (passage_damping L h hgood hΛ hτ).1
    exact ⟨h1, Or.inl (Or.inl h2), h3⟩
  set u₀ := L.inverse upper q' R (p.1, γ 0, a) p.2.2.2.2.1 with hu₀
  have hu₀b : ‖u₀‖ < L.stateRadius / 2 :=
    L.inverse_room upper q' R _ _ hθL hR (hxpar 0 ⟨le_refl 0, zero_le_one⟩) h.state
  refine ⟨fun τ => L.transform upper q' R (p.1, γ τ, a)
    (Complex.exp (Λ (p.1, γ τ, a) - Λ (p.1, γ 0, a)) * u₀), ?_, ?_, ?_⟩
  · simp only [sub_self, Complex.exp_zero, one_mul]
    exact L.inverse_right upper q' R _ _ hθL hR (hxpar 0 ⟨le_refl 0, zero_le_one⟩) h.state
  · show L.transform upper q' R (p.1, γ 1, a) (Complex.exp (Λ (p.1, γ 1, a) - Λ (p.1, γ 0, a)) *
      L.inverse upper q' R (p.1, γ 0, a) p.2.2.2.2.1) = framedPassage L upper q' R Λ p
    rw [show γ 1 = _ from hγ1, show γ 0 = _ from hγ0]
    rfl
  · intro τ hτ
    obtain ⟨hxτ, hexp⟩ := passage_damping L h hgood hΛ hτ
    have hU : ‖Complex.exp (Λ (p.1, γ τ, a) - Λ (p.1, γ 0, a)) * u₀‖ < L.stateRadius := by
      rw [norm_mul]
      have hL := L.stateRadius_positive
      calc ‖Complex.exp (Λ (p.1, γ τ, a) - Λ (p.1, γ 0, a))‖ * ‖u₀‖ ≤ 3 / 2 * ‖u₀‖ :=
            mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
        _ < L.stateRadius := by nlinarith
    have hU' : ‖Complex.exp (Λ (p.1, γ τ, a) - Λ (p.1, γ 0, a)) * u₀‖ ≤ 3 / 4 * L.stateRadius := by
      rw [norm_mul]
      calc ‖Complex.exp (Λ (p.1, γ τ, a) - Λ (p.1, γ 0, a))‖ * ‖u₀‖ ≤ 3 / 2 * ‖u₀‖ :=
            mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
        _ ≤ 3 / 4 * L.stateRadius := by linarith
    refine ⟨?_, ?_⟩
    · have := transform_norm_le L upper hθL hR (hxpar τ hτ) hU
      have hLS := L.stateRadius_small
      have hL := L.stateRadius_positive
      linarith
    · obtain ⟨hmem, hpoly, hside, hlow, -, -⟩ := passagePath_geometry (S := S) L h.one_le
        h.slope_nonneg h.angle_pos h.angle_le h.deviation_le h.clocks hδ h.correction_im h.correction_tilt hgood hτ
      obtain ⟨-, hder, -⟩ := passagePath_hasDerivAt (S := S) hmem
      have hflow := lateral_flow L upper hθL hR hΛ (z := p.1) (a := a) (c := Λ (p.1, γ 0, a))
        (u₀ := u₀) hder hxτ hU
      have hw0 : γ τ ≠ 0 := by
        intro h0
        have hτ' : 0 ≤ actionParameter S τ := by
          unfold actionParameter; split_ifs <;> linarith [hτ.1, hτ.2]
        have : 0 < ‖γ τ‖ := lt_of_lt_of_le (by positivity) hlow
        rw [h0, norm_zero] at this
        exact lt_irrefl 0 this
      have hlogw := lateral_logarithm_eq_log L.geometry upper hθL hR hpoly hside
      have hlogq := lateral_logarithm_eq_log L.geometry upper hθL hR hinner.1 (Or.inl hqre)
      rw [(additiveAEquation_eq_principal L.geometry upper q' R p.2.2.2.1 p.2.2.2.2.2 _ hq0 hw0
        hlogw hlogq).2.2] at hflow
      exact hflow

/-- The conjugacy formula does not depend on the lateral determination, the
fitting frozen moduli or the slope primitive.
Source: `06-additive.tex:129–170,1065–1072`. -/
theorem framedPassage_congr (L : AdditiveALateralLinearization S) {θ s ε κ : ℝ}
    {upper₁ upper₂ : Bool} {p : ℂ × ℂ × AdditiveABoundedPoint S}
    (h₁ : PassageRoom L θ s ε κ upper₁ p) (h₂ : PassageRoom L θ s ε κ upper₂ p) {q₁ R₁ q₂ R₂ : ℝ}
    (hg₁ : GoodModuli L p.1 p.2.1 q₁ R₁) (hg₂ : GoodModuli L p.1 p.2.1 q₂ R₂)
    {Λ₁ Λ₂ : AdditiveLateralPoint S → ℂ} (hΛ₁ : IsSlopePrimitive L upper₁ q₁ R₁ Λ₁)
    (hΛ₂ : IsSlopePrimitive L upper₂ q₂ R₂ Λ₂) :
    framedPassage L upper₁ q₁ R₁ Λ₁ p = framedPassage L upper₂ q₂ R₂ Λ₂ p := by
  obtain ⟨V₁, h10, h11, hV₁⟩ := passage_curve L h₁ hg₁ hΛ₁
  obtain ⟨V₂, h20, h21, hV₂⟩ := passage_curve L h₂ hg₂ hΛ₂
  rw [← h11, ← h21]
  set γ := passagePath S p.1 p.2.2.1 p.2.1 with hγ
  set γ' := passagePathDeriv S p.1 p.2.2.1 p.2.1 with hγ'
  set E : ℂ → ℂ → ℂ := principalEquation S p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2 with hE
  have hq1 : 1 < ‖p.1‖ :=
    lt_of_le_of_lt h₁.one_le (lt_of_lt_of_le h₁.clocks.1 (Complex.re_le_norm p.1))
  have hB := S.field.bound_positive
  have hs := S.stateRadius_positive
  have hpr := S.profileRadius_positive
  set K : ℝ := (2 + 5 * S.field.bound / (S.stateRadius * ‖p.1‖)) * (2 * ‖p.2.1 - p.1‖) with hK
  have hK0 : 0 ≤ K := by positivity
  have hLip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v v' : ℂ, ‖v‖ ≤ S.stateRadius / 2 → ‖v'‖ ≤ S.stateRadius / 2 →
      ‖E (γ t) v * γ' t - E (γ t) v' * γ' t‖ ≤ K * ‖v - v'‖ := by
    intro t ht v v' hv hv'
    obtain ⟨hmem, -, -, hlow, -, -⟩ := passagePath_geometry (S := S) L h₁.one_le h₁.slope_nonneg
      h₁.angle_pos h₁.angle_le h₁.deviation_le h₁.clocks
      (lt_of_lt_of_le h₁.correction (min_le_left _ _)) h₁.correction_im h₁.correction_tilt hg₁ ht
    have hτ' : 0 ≤ actionParameter S t := by
      unfold actionParameter; split_ifs <;> linarith [ht.1, ht.2]
    have hw : ‖p.1‖ / 5 ≤ ‖γ t‖ := by
      have : 0 ≤ actionParameter S t * ‖p.2.1 - p.1‖ := mul_nonneg hτ' (norm_nonneg _)
      have := hlow; linarith [show ‖p.1‖ / 5 ≤ (‖p.1‖ + actionParameter S t * ‖p.2.1 - p.1‖) / 5 by
        linarith]
    have hwpos : 0 < ‖γ t‖ := by linarith
    have hw0 : γ t ≠ 0 := norm_pos_iff.mp hwpos
    have hX := passage_profiles_le L h₁ hg₁ ht
    have hXS : ‖principalSlowProfiles S p.1 p.2.1 (γ t) p.2.2.2.1‖ < S.profileRadius / 2 := by
      have := h₁.amplitudes
      have hmin : min L.profileRadius S.profileRadius ≤ S.profileRadius := min_le_right _ _
      linarith
    have hη : ‖p.2.2.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
      lt_trans h₁.parameters L.parameterRadius_small
    have hδ : ‖p.2.2.1‖ < 1 / 1024 := lt_of_lt_of_le h₁.correction (min_le_left _ _)
    have hcorr : ‖p.2.2.1 * p.1 / γ t‖ ≤ 5 / 1024 := by
      rw [norm_div, norm_mul, div_le_iff₀ hwpos]
      have : ‖p.2.2.1‖ * ‖p.1‖ ≤ 1 / 1024 * ‖p.1‖ :=
        mul_le_mul_of_nonneg_right hδ.le (norm_nonneg _)
      nlinarith
    obtain ⟨-, -, hder⟩ := passagePath_hasDerivAt (S := S) hmem
    have hγ'b : ‖γ' t‖ ≤ 2 * ‖p.2.1 - p.1‖ := hder (by linarith)
    have hlin := (principalEquation_lipschitz (S := S) (δ := p.2.2.1) hw0
      (by linarith) hη).1 v v' hv hv'
    have h1 : ‖1 + p.2.2.1 * p.1 / γ t‖ ≤ 2 := by
      calc ‖1 + p.2.2.1 * p.1 / γ t‖ ≤ ‖(1 : ℂ)‖ + ‖p.2.2.1 * p.1 / γ t‖ := norm_add_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    have h2 : 2 * S.field.bound * ‖principalSlowProfiles S p.1 p.2.1 (γ t) p.2.2.2.1‖ /
        (S.profileRadius * S.stateRadius) / ‖γ t‖ ≤ 5 * S.field.bound / (S.stateRadius * ‖p.1‖) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hX' : ‖principalSlowProfiles S p.1 p.2.1 (γ t) p.2.2.2.1‖ ≤ S.profileRadius / 2 := hXS.le
      have hXn := norm_nonneg (principalSlowProfiles S p.1 p.2.1 (γ t) p.2.2.2.1)
      have : 2 * S.field.bound * ‖principalSlowProfiles S p.1 p.2.1 (γ t) p.2.2.2.1‖ *
          (S.stateRadius * ‖p.1‖) ≤ 2 * S.field.bound * (S.profileRadius / 2) *
          (S.stateRadius * ‖p.1‖) := by gcongr
      have : 5 * S.field.bound * (S.profileRadius * S.stateRadius * (‖p.1‖ / 5)) ≤
          5 * S.field.bound * (S.profileRadius * S.stateRadius * ‖γ t‖) := by gcongr
      nlinarith
    calc ‖E (γ t) v * γ' t - E (γ t) v' * γ' t‖ = ‖E (γ t) v - E (γ t) v'‖ * ‖γ' t‖ := by
          rw [← sub_mul, norm_mul]
      _ ≤ ((‖1 + p.2.2.1 * p.1 / γ t‖ + 2 * S.field.bound *
            ‖principalSlowProfiles S p.1 p.2.1 (γ t) p.2.2.2.1‖ /
            (S.profileRadius * S.stateRadius) / ‖γ t‖) * ‖v - v'‖) * ‖γ' t‖ :=
          mul_le_mul_of_nonneg_right hlin (norm_nonneg _)
      _ ≤ ((2 + 5 * S.field.bound / (S.stateRadius * ‖p.1‖)) * ‖v - v'‖) *
            (2 * ‖p.2.1 - p.1‖) := by
          gcongr
      _ = K * ‖v - v'‖ := by rw [hK]; ring
  have hcont : ∀ V : ℝ → ℂ, (∀ τ ∈ Icc (0 : ℝ) 1, ‖V τ‖ ≤ S.stateRadius / 2 ∧
      HasDerivAt V (E (γ τ) (V τ) * γ' τ) τ) → ContinuousOn V (Icc 0 1) :=
    fun V hV t ht => (hV t ht).2.continuousAt.continuousWithinAt
  have huniq := ODE_solution_unique_of_mem_Icc_right (E := ℂ) (v := fun t v => E (γ t) v * γ' t)
    (s := fun _ => Metric.closedBall (0 : ℂ) (S.stateRadius / 2)) (K := ⟨K, hK0⟩)
    (f := V₁) (g := V₂) (a := 0) (b := 1)
    (fun t ht => LipschitzOnWith.of_dist_le_mul fun v hv v' hv' => by
      rw [Metric.mem_closedBall, dist_zero_right] at hv hv'
      rw [dist_eq_norm, dist_eq_norm]
      exact hLip t (Ico_subset_Icc_self ht) v v' hv hv')
    (hcont V₁ hV₁) (fun t ht => (hV₁ t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt)
    (fun t ht => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hV₁ t (Ico_subset_Icc_self ht)).1)
    (hcont V₂ hV₂) (fun t ht => (hV₂ t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt)
    (fun t ht => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hV₂ t (Ico_subset_Icc_self ht)).1)
    (by rw [h10, h20])
  exact huniq ⟨zero_le_one, le_refl 1⟩

set_option maxHeartbeats 1000000 in
/-- On real arguments of a certificate the inverse action is the outer endpoint
and the conjugacy formula is the real transfer.
Source: `06-additive.tex:35–103,129–170,1065–1072`. -/
theorem framedPassage_real (L : AdditiveALateralLinearization S) {θ s ε κ : ℝ} {a : ℕ}
    {K : ScalarKernel a} (C : AdditiveACertificate K S) {x : Space a} (hx : x ∈ K.domain)
    (h : PassageRoom L θ s ε κ true (additiveARealPoint C x)) {q' R : ℝ}
    (hgood : GoodModuli L (additiveARealPoint C x).1 (additiveARealPoint C x).2.1 q' R)
    {Λ : AdditiveLateralPoint S → ℂ} (hΛ : IsSlopePrimitive L true q' R Λ) :
    inverseAction ((C.layout x).1, (C.layout x).2.2.1, (C.layout x).2.1) = (C.outerEndpoint x : ℂ) ∧
      (K.transfer x : ℂ) = framedPassage L true q' R Λ (additiveARealPoint C x) := by
  set q : ℝ := (C.layout x).1 with hqdef
  set Q : ℝ := (C.layout x).2.1 with hQdef
  set δ : ℝ := (C.layout x).2.2.1 with hδdef
  set χ := (C.layout x).2.2.2.1 with hχdef
  set v : ℝ := (C.layout x).2.2.2.2.1 with hvdef
  set η := (C.layout x).2.2.2.2.2 with hηdef
  set W : ℝ := C.outerEndpoint x with hWdef
  have hend : q < W ∧ action q δ W = Q := C.endpoint x hx
  have hadm : C.threshold < q ∧ 4 * q < Q ∧ |δ| < C.amplitude ∧ ‖χ‖ < C.amplitude ∧
      |v| < C.amplitude ∧ ‖η - S.parameterCenter‖ < C.parameterSlack := (C.admitted x).1 hx
  have hq0 : 0 < q := by linarith [C.threshold_large, hadm.1]
  have hQ0 : 0 < Q := by linarith [hadm.2.1]
  have hWq : 0 < W - q := by linarith [hend.1]
  have hcl : ((q : ℂ), (Q : ℂ)) ∈ additiveWideClockRoom θ s ε true := h.clocks
  have hδ1024 : ‖(δ : ℂ)‖ < 1 / 1024 := lt_of_lt_of_le h.correction (min_le_left _ _)
  have hδ64 : |δ| < 1 / 64 := by
    rw [Complex.norm_real, Real.norm_eq_abs] at hδ1024; linarith
  have hqn : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  have hnear := real_endpoint_near hq0 hend.1 hδ64 hend.2
  have hroom1 : ((q : ℂ), (δ : ℂ), (Q : ℂ)) ∈ inverseActionRoom :=
    clockRoom_mem_inverseActionRoom h.one_le h.slope_nonneg h.angle_pos
      (h.angle_le.trans (by linarith [L.geometry.tilt_small])) hcl (by linarith)
  have hWinv : inverseAction ((q : ℂ), (δ : ℂ), (Q : ℂ)) = (W : ℂ) :=
    ((inverseAction_spec.2 _ hroom1).2.2 _ hnear.1 hnear.2).symm
  refine ⟨hWinv, ?_⟩
  have hroom0 : ((q : ℂ), (δ : ℂ), (q : ℂ)) ∈ inverseActionRoom := by
    refine ⟨by linarith, by rw [hqn]; linarith, ?_⟩
    show -(‖(q : ℂ)‖ * ‖(q : ℂ)‖ / 2) < ((q : ℂ) * starRingEnd ℂ (q : ℂ)).re
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hqn]
    nlinarith
  set γ := passagePath S (q : ℂ) (δ : ℂ) (Q : ℂ) with hγ
  set γ' := passagePathDeriv S (q : ℂ) (δ : ℂ) (Q : ℂ) with hγ'
  have hγ0 : γ 0 = passageIn S (q : ℂ) (W : ℂ) := by
    rw [← hWinv]; exact passagePath_zero hroom0 hroom1
  have hγ1 : γ 1 = passageOut S (q : ℂ) (W : ℂ) := by
    rw [← hWinv]; exact passagePath_one hroom0
  set ŵ : ℝ → ℝ := fun τ => (γ τ).re with hŵ
  have hreal : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ = ((ŵ τ : ℝ) : ℂ) ∧ q ≤ ŵ τ ∧ ŵ τ ≤ W :=
    fun τ hτ => passagePath_real (S := S) hq0 hδ64 (by linarith) hend.1 hend.2 hτ
  set P0 : ℝ := if S.sign = -1 then q else W with hP0
  have hŵ0 : ŵ 0 = P0 := by
    simp only [hŵ, hγ0, passageIn, hP0]; split_ifs <;> simp
  have hŵ1 : ŵ 1 = if S.sign = -1 then W else q := by
    simp only [hŵ, hγ1, passageOut]; split_ifs <;> simp
  -- the real time along the passage path
  set tt : ℝ → ℝ := fun τ => -S.sign * (ŵ τ - P0) / (W - q) with htt
  have htt0 : tt 0 = 0 := by simp only [htt, hŵ0, sub_self, mul_zero, zero_div]
  have htt1 : tt 1 = 1 := by
    simp only [htt, hŵ1, hP0]
    rcases S.sign_choice with hs | hs
    · simp only [hs, if_true]; field_simp
    · have hs' : ¬ (1 : ℝ) = -1 := by norm_num
      simp only [hs, hs', if_false]; field_simp; ring
  have htt01 : ∀ τ ∈ Icc (0 : ℝ) 1, tt τ ∈ Icc (0 : ℝ) 1 := by
    intro τ hτ
    obtain ⟨-, h1, h2⟩ := hreal τ hτ
    simp only [htt, hP0]
    rcases S.sign_choice with hs | hs
    · simp only [hs, if_true, neg_neg, one_mul]
      exact ⟨div_nonneg (by linarith) hWq.le, (div_le_one hWq).mpr (by linarith)⟩
    · have hs' : ¬ (1 : ℝ) = -1 := by norm_num
      simp only [hs, hs', if_false]
      refine ⟨?_, ?_⟩
      · rw [show -1 * (ŵ τ - W) / (W - q) = (W - ŵ τ) / (W - q) by ring]
        exact div_nonneg (by linarith) hWq.le
      · rw [show -1 * (ŵ τ - W) / (W - q) = (W - ŵ τ) / (W - q) by ring]
        exact (div_le_one hWq).mpr (by linarith)
  have hwt : ∀ τ, (if S.sign = -1 then q + tt τ * (W - q) else W - tt τ * (W - q)) = ŵ τ := by
    intro τ
    simp only [htt, hP0]
    rcases S.sign_choice with hs | hs
    · simp only [hs, if_true]; field_simp; ring
    · have hs' : ¬ (1 : ℝ) = -1 := by norm_num
      simp only [hs, hs', if_false]; field_simp; ring
  have hs2 : S.sign * S.sign = 1 := by rcases S.sign_choice with hs | hs <;> rw [hs] <;> norm_num
  -- the real solution, transported to the passage path
  set y := K.solution x with hy
  set Y : ℝ → ℂ := fun τ => ((y (tt τ) : ℝ) : ℂ) with hY
  have hamp : ‖complexify χ‖ * passageProfileFactor S.slow <
      min L.profileRadius S.profileRadius / 2 := h.amplitudes
  have hη : ‖complexify η - complexify S.parameterCenter‖ < S.parameterRadius :=
    lt_trans h.parameters L.parameterRadius_small
  have hpR := S.profileRadius_positive
  have hYd : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt Y
      (principalEquation S (q : ℂ) (Q : ℂ) (δ : ℂ) (complexify χ) (complexify η) (γ τ) (Y τ) *
        γ' τ) τ := by
    intro τ hτ
    obtain ⟨hγτ, hqw, hwW⟩ := hreal τ hτ
    have hgeo := passagePath_geometry (S := S) L h.one_le h.slope_nonneg h.angle_pos h.angle_le
      h.deviation_le hcl hδ1024 h.correction_im h.correction_tilt hgood hτ
    have hder : HasDerivAt γ (γ' τ) τ := (passagePath_hasDerivAt (S := S) hgeo.1).2.1
    have hŵd : HasDerivAt ŵ (γ' τ).re τ := by
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hder
      exact this
    have hγ'v : γ' τ = ((((actionParameter S 1 - actionParameter S 0) * (Q - q)) /
        (1 + δ * q / ŵ τ) : ℝ) : ℂ) := by
      show (actionSegment S (q : ℂ) (Q : ℂ) 1 - actionSegment S (q : ℂ) (Q : ℂ) 0) /
        (1 + (δ : ℂ) * (q : ℂ) / γ τ) = _
      rw [hγτ]; unfold actionSegment; push_cast; ring
    have hγ'r : γ' τ = (((γ' τ).re : ℝ) : ℂ) := by rw [hγ'v, Complex.ofReal_re]
    have htd : HasDerivAt tt (-S.sign * (γ' τ).re / (W - q)) τ :=
      ((hŵd.sub_const P0).const_mul (-S.sign)).div_const (W - q)
    have hyd := K.solution_derivative x hx (tt τ) (htt01 τ hτ)
    have hYd' := (hyd.comp τ htd).ofReal_comp
    refine hYd'.congr_deriv ?_
    have hst := K.solution_room x hx (tt τ) (htt01 τ hτ)
    have hfi : K.field (x, tt τ, y (tt τ)) = (-S.sign) * (W - q) *
        (S.sign * (1 + δ * q / (if S.sign = -1 then q + tt τ * (W - q) else W - tt τ * (W - q))) *
          y (tt τ) + S.field.realValue (Fin.append (Fin.append (slowProfiles S.slow q Q
            (if S.sign = -1 then q + tt τ * (W - q) else W - tt τ * (W - q)) χ)
            (fun _ : Fin 1 => y (tt τ))) η) /
          (if S.sign = -1 then q + tt τ * (W - q) else W - tt τ * (W - q))) :=
      C.field_identity x (tt τ) (y (tt τ)) hst hx
    rw [hwt τ] at hfi
    have hwpos : 0 < ŵ τ := by linarith
    have hXle : ‖principalSlowProfiles S (q : ℂ) (Q : ℂ) (γ τ) (complexify χ)‖ ≤
        ‖complexify χ‖ * passageProfileFactor S.slow := passage_profiles_le L h hgood hτ
    have hXS : ‖principalSlowProfiles S (q : ℂ) (Q : ℂ) ((ŵ τ : ℝ) : ℂ) (complexify χ)‖ <
        S.profileRadius := by
      rw [← hγτ]
      have hmin : min L.profileRadius S.profileRadius ≤ S.profileRadius := min_le_right _ _
      linarith
    have hyb : |y (tt τ)| < S.stateRadius := C.trajectory_room x hx (tt τ) (htt01 τ hτ)
    have hfr := principalField_real (S := S) hq0 hQ0 hwpos χ η (y (tt τ)) hXS hyb hη
    have key : K.field (x, tt τ, y (tt τ)) * (-S.sign * (γ' τ).re / (W - q)) =
        (S.sign * (1 + δ * q / ŵ τ) * y (tt τ) + S.field.realValue (Fin.append (Fin.append
          (slowProfiles S.slow q Q (ŵ τ) χ) (fun _ : Fin 1 => y (tt τ))) η) / ŵ τ) * (γ' τ).re := by
      rw [hfi]
      have hWq0 : W - q ≠ 0 := hWq.ne'
      calc _ = (S.sign * S.sign) * (S.sign * (1 + δ * q / ŵ τ) * y (tt τ) +
            S.field.realValue (Fin.append (Fin.append (slowProfiles S.slow q Q (ŵ τ) χ)
              (fun _ : Fin 1 => y (tt τ))) η) / ŵ τ) * (γ' τ).re * ((W - q) / (W - q)) := by ring
        _ = _ := by rw [hs2, div_self hWq0]; ring
    rw [key]
    show _ = principalEquation S (q : ℂ) (Q : ℂ) (δ : ℂ) (complexify χ) (complexify η) (γ τ)
      ((y (tt τ) : ℝ) : ℂ) * γ' τ
    unfold principalEquation
    rw [hγ'r, hγτ, hfr]
    push_cast
    simp only [Complex.ofReal_re]
  -- uniqueness against the transported curve of the conjugacy formula
  obtain ⟨V, hV0, hV1, hV⟩ := passage_curve L h hgood hΛ
  have hVd : ∀ τ ∈ Icc (0 : ℝ) 1, ‖V τ‖ ≤ S.stateRadius / 2 ∧ HasDerivAt V
      (principalEquation S (q : ℂ) (Q : ℂ) (δ : ℂ) (complexify χ) (complexify η) (γ τ) (V τ) *
        γ' τ) τ := hV
  have hyc : ContinuousOn y (Icc (0 : ℝ) 1) :=
    fun t ht => (K.solution_derivative x hx t ht).continuousAt.continuousWithinAt
  have hycont : ContinuousOn (fun t => ‖y t‖) (Icc (0 : ℝ) 1) := hyc.norm
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hycont
  have hsR := S.stateRadius_positive
  have hr0 : ‖y t₀‖ < S.stateRadius := by
    rw [Real.norm_eq_abs]; exact C.trajectory_room x hx t₀ ht₀
  set r : ℝ := max (S.stateRadius / 2) ‖y t₀‖ with hr
  have hrlt : r < S.stateRadius := max_lt (by linarith) hr0
  have hrnn : 0 ≤ r := le_max_of_le_left (by linarith)
  have hYb : ∀ τ ∈ Icc (0 : ℝ) 1, ‖Y τ‖ ≤ r := by
    intro τ hτ
    have : ‖y (tt τ)‖ ≤ ‖y t₀‖ := hmax (htt01 τ hτ)
    show ‖((y (tt τ) : ℝ) : ℂ)‖ ≤ r
    rw [Complex.norm_real]
    exact this.trans (le_max_right _ _)
  have hB := S.field.bound_positive
  set Kc : ℝ := (2 + 10 * S.field.bound / ((S.stateRadius - r) * q)) * (2 * ‖(Q : ℂ) - q‖) with hKc
  have hKc0 : 0 ≤ Kc := by
    have : 0 < S.stateRadius - r := by linarith
    positivity
  have hLip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u u' : ℂ, ‖u‖ ≤ r → ‖u'‖ ≤ r →
      ‖principalEquation S (q : ℂ) (Q : ℂ) (δ : ℂ) (complexify χ) (complexify η) (γ t) u * γ' t -
        principalEquation S (q : ℂ) (Q : ℂ) (δ : ℂ) (complexify χ) (complexify η) (γ t) u' * γ' t‖
        ≤ Kc * ‖u - u'‖ := by
    intro t ht u u' hu hu'
    obtain ⟨hmem, -, -, hlow, -, -⟩ := passagePath_geometry (S := S) L h.one_le h.slope_nonneg
      h.angle_pos h.angle_le h.deviation_le hcl hδ1024 h.correction_im h.correction_tilt hgood ht
    have hτ' : 0 ≤ actionParameter S t := by
      unfold actionParameter; split_ifs <;> linarith [ht.1, ht.2]
    have hw : q / 5 ≤ ‖γ t‖ := by
      have : 0 ≤ actionParameter S t * ‖(Q : ℂ) - q‖ := mul_nonneg hτ' (norm_nonneg _)
      have hlow' : (‖(q : ℂ)‖ + actionParameter S t * ‖(Q : ℂ) - q‖) / 5 ≤ ‖γ t‖ := hlow
      rw [hqn] at hlow'
      linarith
    have hwpos : 0 < ‖γ t‖ := by linarith
    have hw0 : γ t ≠ 0 := norm_pos_iff.mp hwpos
    have hXle : ‖principalSlowProfiles S (q : ℂ) (Q : ℂ) (γ t) (complexify χ)‖ ≤
        ‖complexify χ‖ * passageProfileFactor S.slow := passage_profiles_le L h hgood ht
    have hXS : ‖principalSlowProfiles S (q : ℂ) (Q : ℂ) (γ t) (complexify χ)‖ < S.profileRadius := by
      have hmin : min L.profileRadius S.profileRadius ≤ S.profileRadius := min_le_right _ _
      linarith
    have hcorr : ‖(δ : ℂ) * q / γ t‖ ≤ 5 / 1024 := by
      rw [norm_div, norm_mul, div_le_iff₀ hwpos, hqn]
      have : ‖(δ : ℂ)‖ * q ≤ 1 / 1024 * q := mul_le_mul_of_nonneg_right hδ1024.le hq0.le
      nlinarith
    obtain ⟨-, -, hder⟩ := passagePath_hasDerivAt (S := S) hmem
    have hγ'b : ‖γ' t‖ ≤ 2 * ‖(Q : ℂ) - q‖ := hder (by linarith)
    have hlin := principalEquation_lipschitz_ball (S := S) (δ := (δ : ℂ)) hw0 hXS hη hrnn hrlt
      u u' hu hu'
    have h1 : ‖1 + (δ : ℂ) * q / γ t‖ ≤ 2 := by
      calc ‖1 + (δ : ℂ) * q / γ t‖ ≤ ‖(1 : ℂ)‖ + ‖(δ : ℂ) * q / γ t‖ := norm_add_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    have hsr : 0 < S.stateRadius - r := by linarith
    have h2 : 2 * S.field.bound / ((S.stateRadius - r) * ‖γ t‖) ≤
        10 * S.field.bound / ((S.stateRadius - r) * q) := by
      calc 2 * S.field.bound / ((S.stateRadius - r) * ‖γ t‖)
          = 10 * S.field.bound / ((S.stateRadius - r) * (5 * ‖γ t‖)) := by
            field_simp; ring
        _ ≤ 10 * S.field.bound / ((S.stateRadius - r) * q) := by
            gcongr
            linarith
    calc ‖principalEquation S (q : ℂ) (Q : ℂ) (δ : ℂ) (complexify χ) (complexify η) (γ t) u * γ' t -
          principalEquation S (q : ℂ) (Q : ℂ) (δ : ℂ) (complexify χ) (complexify η) (γ t) u' * γ' t‖
        = ‖principalEquation S (q : ℂ) (Q : ℂ) (δ : ℂ) (complexify χ) (complexify η) (γ t) u -
          principalEquation S (q : ℂ) (Q : ℂ) (δ : ℂ) (complexify χ) (complexify η) (γ t) u'‖ *
            ‖γ' t‖ := by rw [← sub_mul, norm_mul]
      _ ≤ ((‖1 + (δ : ℂ) * q / γ t‖ + 2 * S.field.bound / ((S.stateRadius - r) * ‖γ t‖)) *
            ‖u - u'‖) * ‖γ' t‖ := mul_le_mul_of_nonneg_right hlin (norm_nonneg _)
      _ ≤ ((2 + 10 * S.field.bound / ((S.stateRadius - r) * q)) * ‖u - u'‖) *
            (2 * ‖(Q : ℂ) - q‖) := by gcongr
      _ = Kc * ‖u - u'‖ := by rw [hKc]; ring
  have hYc : ContinuousOn Y (Icc (0 : ℝ) 1) := fun t ht => (hYd t ht).continuousAt.continuousWithinAt
  have hVc : ContinuousOn V (Icc (0 : ℝ) 1) := fun t ht => (hVd t ht).2.continuousAt.continuousWithinAt
  have hY0 : Y 0 = (v : ℂ) := by
    show ((y (tt 0) : ℝ) : ℂ) = (v : ℂ)
    rw [htt0, hy, K.solution_initial x hx]
    have : K.input x = v := C.input_identity x hx
    rw [this]
  have hV0' : V 0 = (v : ℂ) := hV0
  have huniq := ODE_solution_unique_of_mem_Icc_right (E := ℂ)
    (v := fun t u => principalEquation S (q : ℂ) (Q : ℂ) (δ : ℂ) (complexify χ) (complexify η)
      (γ t) u * γ' t)
    (s := fun _ => Metric.closedBall (0 : ℂ) r) (K := ⟨Kc, hKc0⟩)
    (f := V) (g := Y) (a := 0) (b := 1)
    (fun t ht => LipschitzOnWith.of_dist_le_mul fun u hu u' hu' => by
      rw [Metric.mem_closedBall, dist_zero_right] at hu hu'
      rw [dist_eq_norm, dist_eq_norm]
      exact hLip t (Ico_subset_Icc_self ht) u u' hu hu')
    hVc (fun t ht => (hVd t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt)
    (fun t ht => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hVd t (Ico_subset_Icc_self ht)).1.trans (le_max_left _ _))
    hYc (fun t ht => (hYd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hYb t (Ico_subset_Icc_self ht))
    (by rw [hV0', hY0])
  have h1 := huniq ⟨zero_le_one, le_refl 1⟩
  rw [← hV1, h1]
  show ((K.transfer x : ℝ) : ℂ) = ((y (tt 1) : ℝ) : ℂ)
  rw [htt1, K.transfer_identity x hx]

/-- With frozen moduli and an analytic slope primitive the conjugacy formula is
analytic at every point of the passage room for which the moduli fit.
Source: `06-additive.tex:129–170`. -/
theorem analyticAt_framedPassage (L : AdditiveALateralLinearization S) {θ s ε κ : ℝ}
    {upper : Bool} {p : ℂ × ℂ × AdditiveABoundedPoint S} (h : PassageRoom L θ s ε κ upper p)
    {q' R : ℝ} (hgood : GoodModuli L p.1 p.2.1 q' R) {Λ : AdditiveLateralPoint S → ℂ}
    (hΛa : AnalyticOnNhd ℂ Λ (lateralPolygonDomain L upper q' R))
    (hΛ : IsSlopePrimitive L upper q' R Λ) :
    AnalyticAt ℂ (framedPassage L upper q' R Λ) p := by
  have hδ : ‖p.2.2.1‖ < 1 / 1024 := lt_of_lt_of_le h.correction (min_le_left _ _)
  have hθL : L.geometry.threshold < q' := lt_of_le_of_lt (le_max_right _ _) hgood.1
  have hR : 4 * q' < R := by
    obtain ⟨-, h1, h2, h3, h4⟩ := hgood
    have := h.clocks.2.1
    linarith
  have hq0 : p.1 ≠ 0 := by
    intro h0
    have := h.clocks.1
    rw [h0, Complex.zero_re] at this
    linarith [h.one_le]
  have hqn : 0 < ‖p.1‖ := norm_pos_iff.mpr hq0
  have hroom0 : (p.1, p.2.2.1, p.1) ∈ inverseActionRoom := by
    refine ⟨by linarith, by linarith, ?_⟩
    show -(‖p.1‖ * ‖p.1‖ / 2) < (p.1 * starRingEnd ℂ p.1).re
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    nlinarith
  have hroom1 : (p.1, p.2.2.1, p.2.1) ∈ inverseActionRoom :=
    clockRoom_mem_inverseActionRoom h.one_le h.slope_nonneg h.angle_pos
      (h.angle_le.trans (by linarith [L.geometry.tilt_small])) h.clocks (by linarith)
  have hγ0 := passagePath_zero (S := S) hroom0 hroom1
  have hγ1 := passagePath_one (S := S) (Q := p.2.1) hroom0
  obtain ⟨hmem0, -⟩ := passage_damping L h hgood hΛ ⟨le_refl 0, zero_le_one⟩
  obtain ⟨hmem1, hexp1⟩ := passage_damping L h hgood hΛ ⟨zero_le_one, le_refl 1⟩
  unfold passagePoint at hmem0 hmem1 hexp1
  rw [hγ0] at hmem0 hexp1
  rw [hγ1] at hmem1 hexp1
  -- analyticity of the pieces
  have hfst : AnalyticAt ℂ (fun p : ℂ × ℂ × AdditiveABoundedPoint S => p.1) p := analyticAt_fst
  have hQa : AnalyticAt ℂ (fun p : ℂ × ℂ × AdditiveABoundedPoint S => p.2.1) p :=
    analyticAt_fst.comp analyticAt_snd
  have hδa : AnalyticAt ℂ (fun p : ℂ × ℂ × AdditiveABoundedPoint S => p.2.2.1) p :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  have hva : AnalyticAt ℂ (fun p : ℂ × ℂ × AdditiveABoundedPoint S => p.2.2.2.2.1) p :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp
      analyticAt_snd)))
  have hW : AnalyticAt ℂ (fun p : ℂ × ℂ × AdditiveABoundedPoint S =>
      inverseAction (p.1, p.2.2.1, p.2.1)) p :=
    (inverseAction_spec.1 _ hroom1).comp
      (f := fun x : ℂ × ℂ × AdditiveABoundedPoint S => (x.1, x.2.2.1, x.2.1)) (hfst.prod (hδa.prod hQa))
  have hQslit : p.2.1 ∈ Complex.slitPlane := by
    left
    have h1 := h.clocks.1
    have h3 := h.clocks.2.2.1
    have hlog : 0 ≤ Real.log ‖p.2.1‖ := Real.log_nonneg (by
      have := h.clocks.2.1
      have : 1 < ‖p.1‖ := lt_of_le_of_lt h.one_le (lt_of_lt_of_le h1 (Complex.re_le_norm p.1))
      linarith)
    have : 0 ≤ s * Real.log ‖p.2.1‖ := mul_nonneg h.slope_nonneg hlog
    rw [Complex.sub_re] at h3
    linarith [h.one_le]
  have ha := analyticAt_passageParameters (S := S) hQslit
  have hin : AnalyticAt ℂ (fun p : ℂ × ℂ × AdditiveABoundedPoint S =>
      passageIn S p.1 (inverseAction (p.1, p.2.2.1, p.2.1))) p := by
    unfold passageIn; split_ifs
    · exact hfst
    · exact hW
  have hout : AnalyticAt ℂ (fun p : ℂ × ℂ × AdditiveABoundedPoint S =>
      passageOut S p.1 (inverseAction (p.1, p.2.2.1, p.2.1))) p := by
    unfold passageOut; split_ifs
    · exact hW
    · exact hfst
  have hxin := hfst.prod (hin.prod ha)
  have hxout := hfst.prod (hout.prod ha)
  have hΛin := (hΛa _ hmem0).comp (f := fun x : ℂ × ℂ × AdditiveABoundedPoint S =>
    (x.1, passageIn S x.1 (inverseAction (x.1, x.2.2.1, x.2.1)),
      passageParameters S x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2)) hxin
  have hΛout := (hΛa _ hmem1).comp (f := fun x : ℂ × ℂ × AdditiveABoundedPoint S =>
    (x.1, passageOut S x.1 (inverseAction (x.1, x.2.2.1, x.2.1)),
      passageParameters S x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2)) hxout
  have hpar : ∀ x ∈ lateralPolygonDomain L upper q' R,
      x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q' R :=
    fun x hx => ⟨hx.1, Or.inl (Or.inl hx.2.1), hx.2.2⟩
  have hinv := (L.inverse_analytic upper q' R hθL hR _ ⟨hpar _ hmem0, h.state⟩).comp
    (f := fun x : ℂ × ℂ × AdditiveABoundedPoint S =>
      ((x.1, passageIn S x.1 (inverseAction (x.1, x.2.2.1, x.2.1)),
        passageParameters S x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2), x.2.2.2.2.1)) (hxin.prod hva)
  have hU := ((hΛout.sub hΛin).cexp).mul hinv
  have hUb : ‖Complex.exp (Λ (p.1, passageOut S p.1 (inverseAction (p.1, p.2.2.1, p.2.1)),
      passageParameters S p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2) -
      Λ (p.1, passageIn S p.1 (inverseAction (p.1, p.2.2.1, p.2.1)),
      passageParameters S p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2)) *
      L.inverse upper q' R (p.1, passageIn S p.1 (inverseAction (p.1, p.2.2.1, p.2.1)),
        passageParameters S p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2) p.2.2.2.2.1‖ <
      L.stateRadius := by
    have hib := L.inverse_room upper q' R _ _ hθL hR (hpar _ hmem0) h.state
    rw [norm_mul]
    have hL := L.stateRadius_positive
    calc _ ≤ 3 / 2 * ‖L.inverse upper q' R (p.1, passageIn S p.1
          (inverseAction (p.1, p.2.2.1, p.2.1)),
          passageParameters S p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2) p.2.2.2.2.1‖ :=
          mul_le_mul_of_nonneg_right hexp1 (norm_nonneg _)
      _ < L.stateRadius := by nlinarith [norm_nonneg (L.inverse upper q' R (p.1, passageIn S p.1
          (inverseAction (p.1, p.2.2.1, p.2.1)),
          passageParameters S p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2) p.2.2.2.2.1)]
  exact (L.transform_analytic upper q' R hθL hR _ ⟨hpar _ hmem1, hUb⟩).comp
    (f := fun x : ℂ × ℂ × AdditiveABoundedPoint S =>
      ((x.1, passageOut S x.1 (inverseAction (x.1, x.2.2.1, x.2.1)),
        passageParameters S x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2),
       Complex.exp (Λ (x.1, passageOut S x.1 (inverseAction (x.1, x.2.2.1, x.2.1)),
          passageParameters S x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2) -
        Λ (x.1, passageIn S x.1 (inverseAction (x.1, x.2.2.1, x.2.1)),
          passageParameters S x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2)) *
       L.inverse upper q' R (x.1, passageIn S x.1 (inverseAction (x.1, x.2.2.1, x.2.1)),
          passageParameters S x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2) x.2.2.2.2.1)) (hxout.prod hU)

end Hilbert16.AdditiveA
