import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ChargeSeries
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassageFlow
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.EquationLipschitz
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveA.Pending.InnerRoom
import Hilbert16.AdditiveA.Pending.ParametersBox
import Hilbert16.AdditiveA.Pending.PathDerivative
import Hilbert16.AdditiveA.Pending.PathProfiles
import Hilbert16.AdditiveA.Pending.PrincipalEquation
import Hilbert16.AdditiveA.Pending.PrincipalLog
import Hilbert16.AdditiveA.Pending.ProfileSum
import Hilbert16.AdditiveA.Pending.SlowIntegral
import Hilbert16.AdditiveA.Pending.SlowIntegralSub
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
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The transported linear coordinate of the passage is bounded
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Write `z = p.1`, `Q = p.2.1`, `δ = p.2.2.1`, `W = inverseAction (z, δ, Q)`,
`γ = passagePath S z δ Q`. `passageLinearInput = exp (σ₁ - σ₀) * L.inverse … (x_in) v` with
`σ_τ = slowPrimitivePart S Λ δ z (passagePoint S p (γ τ))` at `τ = 1, 0` (`passagePath_zero`,
`passagePath_one`, PassagePath.lean:62,76: `γ 0 = passageIn S z W`, `γ 1 = passageOut S z W`).
(1) The slow increment: in the proof of `passage_exp_bound` (PassageFlow.lean:48–235) the function
`φ t = Λ (z, γ t, a) - σ t D` (`D = actionSegment S z Q 1 - actionSegment S z Q 0`) satisfies
`‖φ τ - φ 0‖ ≤ M ∑ⱼ slowIntegralConstant (eⱼ) < 1/4` (`hvar`, `hconst`); reuse that argument at
`τ = 1`. As in the proof of `framedPassage_chargeSeries` (`hincr`, ChargeSeries.lean:105–117, using
`W + δ z log (W / z) = Q` and `log (W / z) = log W - log z`), `φ 1 - φ 0 = σ₁ - σ₀`. Hence
`‖exp (σ₁ - σ₀)‖ ≤ exp (1/4) ≤ 4/3`.
(2) `x_in = passagePoint S p (γ 0)` lies in the lateral parameter domain (`passage_damping` at
`τ = 0`, then `⟨hx.1, Or.inl (Or.inl hx.2.1), hx.2.2⟩`), and `‖v‖ < L.stateRadius / 8`
(`h.state`), so `‖L.inverse upper q' R x_in v‖ < L.stateRadius / 2` (`L.inverse_room`).
(3) Multiply: `‖passageLinearInput …‖ ≤ (4/3) (L.stateRadius / 2) ≤ L.stateRadius`.
Source: `06-additive.tex:146–170,1065–1078`. -/
set_option maxHeartbeats 1000000 in
private theorem passageSlowIncrement_exp_bound {S : AdditiveASpec}
    (L : AdditiveALateralLinearization S) {θ s ε κ : ℝ} {upper : Bool}
    {p : ℂ × ℂ × AdditiveABoundedPoint S} (h : PassageRoom L θ s ε κ upper p)
    {q' R : ℝ} (hgood : GoodModuli L p.1 p.2.1 q' R)
    {Λ : AdditiveLateralPoint S → ℂ} (hΛ : IsSlopePrimitive L upper q' R Λ) :
    ‖Complex.exp (slowPrimitivePart S Λ p.2.2.1 p.1
        (passagePoint S p (passageOut S p.1
          (inverseAction (p.1, p.2.2.1, p.2.1)))) -
      slowPrimitivePart S Λ p.2.2.1 p.1
        (passagePoint S p (passageIn S p.1
          (inverseAction (p.1, p.2.2.1, p.2.1)))))‖ ≤ 4 / 3 := by
  let z : ℂ := p.1
  let Q : ℂ := p.2.1
  let δ : ℂ := p.2.2.1
  let χ : ComplexSpace S.slow.count := p.2.2.2.1
  let η : ComplexSpace S.ordinaryDimension := p.2.2.2.2.2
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
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1,
      (z, γ τ, a) ∈ lateralPolygonDomain L upper q' R := by
    intro τ hτ
    exact ⟨hinner,
      (passagePath_geometry (S := S) L h.one_le h.slope_nonneg h.angle_pos h.angle_le
        h.deviation_le h.clocks hδ h.correction_im h.correction_tilt hgood hτ).2.1,
      passageParameters_mem_box L h hgood⟩
  set G : ℝ → ℂ := fun t => deriv
    (fun u => S.field.value (principalArguments S z Q (γ t) χ η u))
    (L.graph upper q' R (z, γ t, a)) with hG
  set φ : ℝ → ℂ := fun t => Λ (z, γ t, a) - (S.sign : ℂ) * (t : ℂ) * D with hφdef
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0 ∧ ‖z‖ / 5 ≤ ‖γ t‖ ∧
      (‖z‖ + actionParameter S t * ‖Q - z‖) / 5 ≤ ‖γ t‖ ∧
      ‖γ t‖ ≤ 2 * (‖z‖ + actionParameter S t * ‖Q - z‖) := by
    intro t ht
    obtain ⟨-, -, -, hlow, hup, -⟩ := passagePath_geometry (S := S) L h.one_le h.slope_nonneg
      h.angle_pos h.angle_le h.deviation_le h.clocks hδ h.correction_im h.correction_tilt hgood ht
    have hτ' : 0 ≤ actionParameter S t := by
      unfold actionParameter
      split_ifs <;> linarith [ht.1, ht.2]
    have hzt : 0 ≤ actionParameter S t * ‖Q - z‖ := mul_nonneg hτ' (norm_nonneg _)
    have hlow' : ‖z‖ / 5 ≤ ‖γ t‖ := by linarith
    exact ⟨norm_pos_iff.mp (by linarith), hlow', hlow, hup⟩
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (G t / γ t * γ' t) t := by
    intro t ht
    obtain ⟨hmemr, hpoly, hside, -, -, -⟩ := passagePath_geometry (S := S) L h.one_le
      h.slope_nonneg h.angle_pos h.angle_le h.deviation_le h.clocks hδ h.correction_im
      h.correction_tilt hgood ht
    obtain ⟨hne, hder, -⟩ := passagePath_hasDerivAt (S := S) hmemr
    have hw0 : γ t ≠ 0 := (hpath t ht).1
    have hlogw := lateral_logarithm_eq_log L.geometry upper hθL hR hpoly hside
    have heq := fun u => additiveAEquation_eq_principal (S := S) L.geometry upper q' R
      (Q := Q) (δ := δ) χ η u hq0 hw0 hlogw hlogq
    have hfield : additiveAFieldValue L.geometry S upper q' R (z, γ t, a) =
        fun u => S.field.value (principalArguments S z Q (γ t) χ η u) := by
      funext u
      unfold additiveAFieldValue
      rw [(heq u).1]
    have hslope : additiveALinearSlope L.geometry S upper q' R (z, γ t, a)
        (L.graph upper q' R (z, γ t, a)) =
        (S.sign : ℂ) * (1 + δ * z / γ t) + G t / γ t := by
      unfold additiveALinearSlope additiveAStateSlope
      rw [(heq 0).2.1, hfield]
    have h1 := (hΛ _ (hmem t ht)).comp t hder
    have h2 : HasDerivAt (fun t : ℝ => (S.sign : ℂ) * (t : ℂ) * D)
        ((S.sign : ℂ) * D) t := by
      have := (((hasDerivAt_id t).ofReal_comp).const_mul (S.sign : ℂ)).mul_const D
      simpa using this
    have h3 : HasDerivAt φ
        (additiveALinearSlope L.geometry S upper q' R (z, γ t, a)
          (L.graph upper q' R (z, γ t, a)) * γ' t - (S.sign : ℂ) * D) t := h1.sub h2
    refine h3.congr_deriv ?_
    rw [hslope]
    have hγ't : γ' t = D / (1 + δ * z / γ t) := rfl
    rw [hγ't]
    have hk : (1 + δ * z / γ t) * (D / (1 + δ * z / γ t)) = D :=
      mul_div_cancel₀ D hne
    linear_combination (S.sign : ℂ) * hk
  have hM0 : 0 ≤ ‖χ‖ * (4 * S.field.bound / (S.profileRadius * S.stateRadius)) := by positivity
  have hh : ∀ t ∈ Icc (0 : ℝ) 1, ‖G t / γ t * γ' t‖ ≤
      (‖χ‖ * (4 * S.field.bound / (S.profileRadius * S.stateRadius))) *
        ∑ j, (if e j < 0 then (‖z‖ / ‖γ t‖) ^ (-e j)
          else (‖γ t‖ / ‖Q‖) ^ e j) * ‖Q - z‖ / ‖γ t‖ := by
    intro t ht
    obtain ⟨hmemr, -, -, -, -, -⟩ := passagePath_geometry (S := S) L h.one_le
      h.slope_nonneg h.angle_pos h.angle_le h.deviation_le h.clocks hδ h.correction_im
      h.correction_tilt hgood ht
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
    have hXle' : ‖principalSlowProfiles S z Q (γ t) χ‖ ≤
        ‖χ‖ * passageProfileFactor S.slow := by
      simpa [z, Q, δ, χ, γ] using hXle
    have hXS : ‖principalSlowProfiles S z Q (γ t) χ‖ < S.profileRadius := by
      have := h.amplitudes
      have hmin : min L.profileRadius S.profileRadius ≤ S.profileRadius := min_le_right _ _
      linarith
    have hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius :=
      lt_trans h.parameters L.parameterRadius_small
    have hGb := (principalEquation_lipschitz (S := S) (δ := δ) hw0 hXS hη).2 _ hgr'
    have hsum := principalSlowProfiles_norm_le (S := S) hq0 hQ0 hw0 χ
    set St := ∑ j, (if e j < 0 then (‖z‖ / ‖γ t‖) ^ (-e j)
      else (‖γ t‖ / ‖Q‖) ^ e j) with hSt
    have hS0 : 0 ≤ St := Finset.sum_nonneg fun j _ => by
      split_ifs <;> exact Real.rpow_nonneg (by positivity) _
    have hrw : ∑ j, (if e j < 0 then (‖z‖ / ‖γ t‖) ^ (-e j)
        else (‖γ t‖ / ‖Q‖) ^ e j) * ‖Q - z‖ / ‖γ t‖ = St * ‖Q - z‖ / ‖γ t‖ := by
      rw [hSt, Finset.sum_mul, Finset.sum_div]
    rw [hrw]
    have hGt : ‖G t‖ ≤ 2 * S.field.bound * (‖χ‖ * St) /
        (S.profileRadius * S.stateRadius) := by
      refine hGb.trans ?_
      gcongr
    rw [norm_mul, norm_div]
    calc ‖G t‖ / ‖γ t‖ * ‖γ' t‖
        ≤ (2 * S.field.bound * (‖χ‖ * St) /
            (S.profileRadius * S.stateRadius)) / ‖γ t‖ * (2 * ‖Q - z‖) := by gcongr
      _ = (‖χ‖ * (4 * S.field.bound / (S.profileRadius * S.stateRadius))) *
          (St * ‖Q - z‖ / ‖γ t‖) := by field_simp; ring
  have hconst : (‖χ‖ * (4 * S.field.bound / (S.profileRadius * S.stateRadius))) *
      ∑ j, slowIntegralConstant (e j) < 1 / 4 := by
    have := h.damping
    unfold slowPathConstant at this
    exact this
  have hnz : ∀ j, e j ≠ 0 := fun j => by
    simp only [he, ne_eq, Rat.cast_eq_zero]
    exact S.slow.nonzero j
  have hb : 0 ≤ ‖Q - z‖ := norm_nonneg _
  have hBb : ‖z‖ + ‖Q - z‖ ≤ 2 * ‖Q‖ := by
    have := norm_sub_le Q z
    linarith
  have hza : 0 < ‖z‖ := by linarith
  have hvar : ‖φ 1 - φ 0‖ ≤
      (‖χ‖ * (4 * S.field.bound / (S.profileRadius * S.stateRadius))) *
        ∑ j, slowIntegralConstant (e j) := by
    rcases S.sign_choice with hs | hs
    · have hpar : ∀ t, actionParameter S t = t := fun t => by simp [actionParameter, hs]
      exact slow_integral_sum_sub_le hza hb hBb hnz (g := fun t => ‖γ t‖)
        (fun t ht => by simpa [hpar] using (hpath t ht).2.2) hφ hM0 hh
        le_rfl (by norm_num) le_rfl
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
        (t₀ := 0) (t₁ := 1) le_rfl (by norm_num) le_rfl
      have key' : ‖φ 0 - φ 1‖ ≤
          (‖χ‖ * (4 * S.field.bound / (S.profileRadius * S.stateRadius))) *
            ∑ j, slowIntegralConstant (e j) := by simpa using key
      calc ‖φ 1 - φ 0‖ = ‖φ 0 - φ 1‖ := by rw [norm_sub_rev]
        _ ≤ _ := key'
  have hroom0 : (z, δ, z) ∈ inverseActionRoom := by
    refine ⟨by linarith, by linarith, ?_⟩
    show -(‖z‖ * ‖z‖ / 2) < (z * starRingEnd ℂ z).re
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    nlinarith
  have hroom1 : (z, δ, Q) ∈ inverseActionRoom :=
    clockRoom_mem_inverseActionRoom h.one_le h.slope_nonneg h.angle_pos
      (h.angle_le.trans (by linarith [L.geometry.tilt_small])) h.clocks (by linarith)
  have hγ0 := passagePath_zero (S := S) hroom0 hroom1
  have hγ1 := passagePath_one (S := S) (Q := Q) hroom0
  have hgeo1 := passagePath_geometry (S := S) L h.one_le h.slope_nonneg h.angle_pos h.angle_le
    h.deviation_le h.clocks hδ h.correction_im h.correction_tilt hgood
    ⟨zero_le_one, le_refl 1⟩
  have hgeo0 := passagePath_geometry (S := S) L h.one_le h.slope_nonneg h.angle_pos h.angle_le
    h.deviation_le h.clocks hδ h.correction_im h.correction_tilt hgood
    ⟨le_refl 0, zero_le_one⟩
  have hlogW : Complex.log (inverseAction (z, δ, Q) / z) =
      Complex.log (inverseAction (z, δ, Q)) - Complex.log z := by
    by_cases hs : S.sign = -1
    · have h := hgeo1.2.2.2.2.2
      rw [hγ1] at h
      simpa [passageOut, hs] using h
    · have h := hgeo0.2.2.2.2.2
      rw [hγ0] at h
      simpa [passageIn, hs] using h
  have hact : inverseAction (z, δ, Q) + δ * z *
      Complex.log (inverseAction (z, δ, Q) / z) = Q :=
    (inverseAction_spec.2 _ hroom1).1
  have hincr : Λ (passagePoint S p (passageOut S z (inverseAction (z, δ, Q)))) -
      Λ (passagePoint S p (passageIn S z (inverseAction (z, δ, Q)))) =
      -(Q - z) + (slowPrimitivePart S Λ δ z
        (passagePoint S p (passageOut S z (inverseAction (z, δ, Q)))) -
        slowPrimitivePart S Λ δ z
        (passagePoint S p (passageIn S z (inverseAction (z, δ, Q))))) := by
    unfold slowPrimitivePart passagePoint passageOut passageIn
    rcases S.sign_choice with hs | hs
    · simp only [hs, if_true]
      push_cast
      linear_combination -hact + δ * z * hlogW
    · have hs' : ¬ (1 : ℝ) = -1 := by norm_num
      simp only [hs, hs', if_false]
      push_cast
      linear_combination -hact + δ * z * hlogW
  have hsignD : (S.sign : ℂ) * D = -(Q - z) := by
    rcases S.sign_choice with hs | hs
    · have hDv : D = Q - z := by
        simp only [hD, actionSegment, actionParameter, hs, ite_true]
        push_cast
        ring
      rw [hs, hDv]
      push_cast
      ring
    · have hs' : ¬ S.sign = -1 := by rw [hs]; norm_num
      have hDv : D = z - Q := by
        simp only [hD, actionSegment, actionParameter, hs', ite_false]
        push_cast
        ring
      rw [hs, hDv]
      push_cast
      ring
  have hdecomp : Λ (z, γ 1, a) - Λ (z, γ 0, a) =
      (φ 1 - φ 0) + (S.sign : ℂ) * D := by
    simp only [hφdef, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
    push_cast
    ring
  have hslow_rearr : slowPrimitivePart S Λ δ z
        (passagePoint S p (passageOut S z (inverseAction (z, δ, Q)))) -
      slowPrimitivePart S Λ δ z
        (passagePoint S p (passageIn S z (inverseAction (z, δ, Q)))) =
      Λ (passagePoint S p (passageOut S z (inverseAction (z, δ, Q)))) -
        Λ (passagePoint S p (passageIn S z (inverseAction (z, δ, Q)))) -
        (S.sign : ℂ) * D := by
    rw [hincr, hsignD]
    ring
  have hslow : slowPrimitivePart S Λ δ z
        (passagePoint S p (passageOut S z (inverseAction (z, δ, Q)))) -
      slowPrimitivePart S Λ δ z
        (passagePoint S p (passageIn S z (inverseAction (z, δ, Q)))) = φ 1 - φ 0 := by
    calc
      _ = Λ (passagePoint S p (passageOut S z (inverseAction (z, δ, Q)))) -
          Λ (passagePoint S p (passageIn S z (inverseAction (z, δ, Q)))) -
          (S.sign : ℂ) * D := hslow_rearr
      _ = φ 1 - φ 0 := by
        rw [← hγ1, ← hγ0]
        change Λ (z, γ 1, a) - Λ (z, γ 0, a) - (S.sign : ℂ) * D = φ 1 - φ 0
        linear_combination hdecomp
  have hφsmall : ‖φ 1 - φ 0‖ ≤ 1 / 4 := by
    exact le_of_lt (lt_of_le_of_lt hvar hconst)
  rw [hslow, Complex.norm_exp]
  calc Real.exp ( (φ 1 - φ 0).re) ≤ Real.exp ‖φ 1 - φ 0‖ := by
        apply Real.exp_le_exp.mpr
        exact le_trans (Complex.re_le_norm _) le_rfl
    _ ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr hφsmall
    _ ≤ 1 / (1 - 1 / 4) :=
      Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ = 4 / 3 := by norm_num

/-- On a passage room with fitting frozen moduli, the transported linear coordinate of the
passage is at most the state radius of the lateral construction: the slow part of the slope
primitive has increment at most `1/4` along the passage path. Source: `06-additive.tex:146–170`. -/
theorem norm_passageLinearInput_le {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {θ s ε κ : ℝ} {upper : Bool} {p : ℂ × ℂ × AdditiveABoundedPoint S}
    (h : PassageRoom L θ s ε κ upper p) {q' R : ℝ} (hgood : GoodModuli L p.1 p.2.1 q' R)
    {Λ : AdditiveLateralPoint S → ℂ} (hΛ : IsSlopePrimitive L upper q' R Λ) :
    ‖passageLinearInput L upper q' R Λ p‖ ≤ L.stateRadius := by
  set W := inverseAction (p.1, p.2.2.1, p.2.1) with hW
  have hθL : L.geometry.threshold < q' := lt_of_le_of_lt (le_max_right _ _) hgood.1
  have hR : 4 * q' < R := by
    obtain ⟨-, h1, h2, h3, h4⟩ := hgood
    have := h.clocks.2.1
    linarith
  have hδ : ‖p.2.2.1‖ < 1 / 1024 := lt_of_lt_of_le h.correction (min_le_left _ _)
  have hroom0 : (p.1, p.2.2.1, p.1) ∈ inverseActionRoom := by
    have hq0 : p.1 ≠ 0 := by
      intro h0
      have := h.clocks.1
      rw [h0, Complex.zero_re] at this
      linarith [h.one_le]
    have hqn : 0 < ‖p.1‖ := norm_pos_iff.mpr hq0
    refine ⟨by linarith, by linarith, ?_⟩
    show -(‖p.1‖ * ‖p.1‖ / 2) < (p.1 * starRingEnd ℂ p.1).re
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    nlinarith
  have hroom1 : (p.1, p.2.2.1, p.2.1) ∈ inverseActionRoom :=
    clockRoom_mem_inverseActionRoom h.one_le h.slope_nonneg h.angle_pos
      (h.angle_le.trans (by linarith [L.geometry.tilt_small])) h.clocks (by linarith [hδ])
  have hγ0 := passagePath_zero (S := S) hroom0 hroom1
  have hmem0 := (passage_damping L h hgood hΛ ⟨le_refl 0, zero_le_one⟩).1
  have hpar : ∀ x ∈ lateralPolygonDomain L upper q' R,
      x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q' R :=
    fun x hx => ⟨hx.1, Or.inl (Or.inl hx.2.1), hx.2.2⟩
  rw [hγ0] at hmem0
  have hinv := L.inverse_room upper q' R _ _ hθL hR (hpar _ hmem0) h.state
  have hexp := passageSlowIncrement_exp_bound L h hgood hΛ
  unfold passageLinearInput
  rw [norm_mul]
  calc ‖Complex.exp (slowPrimitivePart S Λ p.2.2.1 p.1
        (passagePoint S p (passageOut S p.1 W)) -
      slowPrimitivePart S Λ p.2.2.1 p.1
        (passagePoint S p (passageIn S p.1 W)))‖ *
      ‖L.inverse upper q' R (passagePoint S p (passageIn S p.1 W)) p.2.2.2.2.1‖
      ≤ (4 / 3) * (L.stateRadius / 2) := by
        apply mul_le_mul hexp hinv.le (norm_nonneg _) (by positivity)
    _ ≤ L.stateRadius := by nlinarith [L.stateRadius_positive]

end Hilbert16.AdditiveA
