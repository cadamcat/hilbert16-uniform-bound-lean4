import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ChargeSeries
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Split
import Hilbert16.AdditiveA.Pending.InnerRoom
import Hilbert16.AdditiveA.Pending.ParametersBox
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Entry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The derivative of the slow part of the slope primitive -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The weight of the clock correction, the last slow weight, is `-1`. -/
private lemma slowWeight_last (S : SlowProfileList) :
    additiveSlowWeight S (Fin.last S.count) = -1 := by
  have h : Fin.last S.count = Fin.natAdd S.count (0 : Fin 1) := rfl
  rw [h]
  simp [additiveSlowWeight, Fin.append_right]

/-- The clock-correction lateral profile is `δ q / z` at the endpoint `z`: its weight is `-1`,
and the logarithm of the lateral construction inverts the exponential at `q` and `z`. -/
private lemma lateral_last_profile {S : AdditiveASpec} (G : AdditiveLateralGeometry)
    (upper : Bool) (q' R : ℝ) (q z δ : ℂ)
    (ζ : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (hζ : ζ (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = δ)
    (hexq : Complex.exp (G.logarithm upper q' R q) = q)
    (hexz : Complex.exp (G.logarithm upper q' R z) = z) :
    lateralSlowProfiles G S.slow upper q' R (q, z, ζ) (Fin.last S.slow.count) = δ * q / z := by
  have hneg : ¬ (0 < (-1 : ℚ)) := by norm_num
  have hexp : Complex.exp (((-1 : ℚ) : ℂ) * (G.logarithm upper q' R z - G.logarithm upper q' R q))
      = q / z := by
    rw [show ((-1 : ℚ) : ℂ) * (G.logarithm upper q' R z - G.logarithm upper q' R q) =
        G.logarithm upper q' R q - G.logarithm upper q' R z by push_cast; ring,
      Complex.exp_sub, hexq, hexz]
  unfold lateralSlowProfiles
  dsimp only
  rw [hζ, slowWeight_last, if_neg hneg, hexp]
  ring

/-- Numeric consequences of the room fraction of the charge description: the charge constant
is at most `1 / 2000`, its product with the profile factor is at most `16`, and its product with
the slow constant and the bound ratio is at most `2`. -/
private lemma charge_core_bounds (S : AdditiveASpec) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) :
    c' ≤ 1 / 2000 ∧ c' * passageProfileFactor S.slow ≤ 16 ∧
      c' * (|S.field.bound / S.stateRadius| * |slowPathConstant S.slow|) ≤ 2 := by
  have hpf : 0 < passageFraction (additiveARoomData S) := passageFraction_pos _
  have hX : 1 ≤ (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
      (additiveARoomDenominator (additiveARoomData S) *
        (1 + additiveARoomExponentBound (additiveARoomData S))) := by
    apply one_le_pow₀
    unfold additiveAChargeRadius
    have : (0 : ℝ) ≤ (additiveARoomDenominator (additiveARoomData S) : ℝ) := Nat.cast_nonneg _
    linarith
  have hle : c' ≤ passageFraction (additiveARoomData S) := by
    have h1 : additiveAChargeCoreFraction (additiveARoomData S) ≤
        passageFraction (additiveARoomData S) := by
      unfold additiveAChargeCoreFraction additiveAChargeFraction
      exact div_le_self hpf.le hX
    linarith
  have hPPF : 0 ≤ passageProfileFactor S.slow := by
    unfold passageProfileFactor
    exact Finset.sum_nonneg (fun j _ => by positivity)
  unfold passageFraction at hle
  simp only [additiveARoomData] at hle
  have h1 : c' ≤ 1 / 2000 := hle.trans (min_le_left _ _)
  have hr := hle.trans (min_le_right _ _)
  have h2 : c' ≤ 16 / (|passageProfileFactor S.slow| + 1) := hr.trans (min_le_left _ _)
  have h3 : c' ≤ 2 / (|S.field.bound / S.stateRadius| * |slowPathConstant S.slow| + 1) :=
    hr.trans (min_le_right _ _)
  rw [abs_of_nonneg hPPF, le_div_iff₀ (by positivity)] at h2
  rw [le_div_iff₀ (by positivity)] at h3
  refine ⟨h1, ?_, ?_⟩
  · have e : c' * (passageProfileFactor S.slow + 1) = c' * passageProfileFactor S.slow + c' := by
      ring
    linarith
  · have e : c' * (|S.field.bound / S.stateRadius| * |slowPathConstant S.slow| + 1) =
        c' * (|S.field.bound / S.stateRadius| * |slowPathConstant S.slow|) + c' := by ring
    linarith

/-- The passage room of the charge point: a complex bounded point of the charge room, with the
clock room of the description, is a point of a passage room with correction imaginary part
bound `tilt / 1000`. -/
private lemma charge_passageRoom {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S))
    {θ₀ s₀ α₀ : ℝ} (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) {upper : Bool} {q Q : ℂ}
    (hroom : (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper)
    (B : AdditiveABoundedPoint S)
    (hB : B ∈ additiveABoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))) :
    PassageRoom L θ₀ s₀ α₀ (L.geometry.tilt / 1000) upper (q, Q, B) := by
  obtain ⟨hc2000, hcPPF, hcSPC⟩ := charge_core_bounds S hc' hcc
  simp only [additiveABoundedBox, Set.mem_setOf_eq] at hB
  obtain ⟨hδ, hχ, hv, hη⟩ := hB
  set M := min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt with hM
  have hM1 : M ≤ P.profileRadius := (min_le_left _ _).trans (min_le_left _ _)
  have hM2 : M ≤ L.geometry.tilt := min_le_right _ _
  have hM3 : M ≤ A.formal.fiberRadius := (min_le_left _ _).trans (min_le_right _ _)
  have hLpr := L.profileRadius_positive
  have hLS : L.profileRadius < S.profileRadius :=
    lt_of_lt_of_le L.profileRadius_small (min_le_left _ _)
  have hLq : L.profileRadius < 1 / 4 := lt_of_lt_of_le L.profileRadius_small (min_le_right _ _)
  have hSpr : 0 < S.profileRadius := lt_trans hLpr hLS
  have hPpos := P.profileRadius_positive
  have hPL : 64 * P.profileRadius < L.profileRadius := by
    have h1 := P.profile_inside
    have h2 := A.formal.profileRoom
    linarith
  have hPpar : 64 * P.parameterRadius < L.parameterRadius := by
    have h1 := P.parameter_inside
    have h2 := A.formal.parameterRoom
    linarith
  have hfib := A.formal.fiberRadius_smaller
  have hfibpos := A.formal.fiberRadius_positive
  have hT := L.geometry.tilt_positive
  have hcM_P : c' * M ≤ c' * P.profileRadius := mul_le_mul_of_nonneg_left hM1 hc'.le
  have hcM_T : c' * M ≤ c' * L.geometry.tilt := mul_le_mul_of_nonneg_left hM2 hc'.le
  have hcM_F : c' * M ≤ c' * A.formal.fiberRadius := mul_le_mul_of_nonneg_left hM3 hc'.le
  have hcP : c' * P.profileRadius ≤ 1 / 2000 * P.profileRadius :=
    mul_le_mul_of_nonneg_right hc2000 hPpos.le
  have hcT : c' * L.geometry.tilt ≤ 1 / 2000 * L.geometry.tilt :=
    mul_le_mul_of_nonneg_right hc2000 hT.le
  have hcF : c' * A.formal.fiberRadius ≤ 1 / 2000 * A.formal.fiberRadius :=
    mul_le_mul_of_nonneg_right hc2000 hfibpos.le
  have hcPar : c' * P.parameterRadius ≤ 1 / 2000 * P.parameterRadius :=
    mul_le_mul_of_nonneg_right hc2000 P.parameterRadius_positive.le
  have hPPF : 0 ≤ passageProfileFactor S.slow := by
    unfold passageProfileFactor
    exact Finset.sum_nonneg (fun j _ => by positivity)
  have hpr : 0 < S.profileRadius := hSpr
  refine ⟨?_, ?_, hα₀, hα₀t, le_rfl, hroom, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [le_max_left 1 L.geometry.threshold]
  · linarith
  · -- correction
    dsimp only
    exact lt_min (by linarith) (by linarith)
  · -- correction, imaginary part
    dsimp only
    have := Complex.abs_im_le_norm B.1
    linarith
  · -- correction, tilt
    dsimp only
    linarith
  · -- amplitudes
    dsimp only
    rw [min_eq_left hLS.le]
    have hA1 : ‖B.2.1‖ * passageProfileFactor S.slow ≤
        7 / 4 * (c' * P.profileRadius) * passageProfileFactor S.slow :=
      mul_le_mul_of_nonneg_right (by linarith) hPPF
    have hA2 : 7 / 4 * (c' * P.profileRadius) * passageProfileFactor S.slow =
        7 / 4 * P.profileRadius * (c' * passageProfileFactor S.slow) := by ring
    have hA3 : 7 / 4 * P.profileRadius * (c' * passageProfileFactor S.slow) ≤
        7 / 4 * P.profileRadius * 16 :=
      mul_le_mul_of_nonneg_left hcPPF (by positivity)
    linarith
  · -- damping
    dsimp only
    have hK : 4 * S.field.bound / (S.profileRadius * S.stateRadius) =
        4 * (S.field.bound / S.stateRadius) / S.profileRadius := by ring
    rw [hK]
    have hLHS : |‖B.2.1‖ * (4 * (S.field.bound / S.stateRadius) / S.profileRadius) *
        slowPathConstant S.slow| =
        ‖B.2.1‖ * (4 * (|S.field.bound / S.stateRadius| * |slowPathConstant S.slow|)) /
          S.profileRadius := by
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_nonneg (norm_nonneg _),
        abs_of_pos hpr, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      ring
    have hX0 : 0 ≤ |S.field.bound / S.stateRadius| * |slowPathConstant S.slow| :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hbound : ‖B.2.1‖ * (4 * (|S.field.bound / S.stateRadius| *
        |slowPathConstant S.slow|)) ≤
        7 / 4 * (c' * P.profileRadius) *
          (4 * (|S.field.bound / S.stateRadius| * |slowPathConstant S.slow|)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hbound2 : 7 / 4 * (c' * P.profileRadius) *
          (4 * (|S.field.bound / S.stateRadius| * |slowPathConstant S.slow|)) =
        7 * P.profileRadius * (c' * (|S.field.bound / S.stateRadius| *
          |slowPathConstant S.slow|)) := by ring
    have hbound3 : 7 * P.profileRadius * (c' * (|S.field.bound / S.stateRadius| *
          |slowPathConstant S.slow|)) ≤ 7 * P.profileRadius * 2 :=
      mul_le_mul_of_nonneg_left hcSPC (by positivity)
    have habs : |‖B.2.1‖ * (4 * (S.field.bound / S.stateRadius) / S.profileRadius) *
        slowPathConstant S.slow| < 1 / 4 := by
      rw [hLHS, div_lt_iff₀ hpr]
      linarith
    exact lt_of_le_of_lt (le_abs_self _) habs
  · -- state
    dsimp only
    linarith
  · -- parameters
    dsimp only
    have hPpar_pos := P.parameterRadius_positive
    linarith

/-- Along the right half of the lateral polygon (moduli `‖q‖, 2 ‖Q‖`) the slow part of the canonical slope primitive has
derivative `b(z) / z`, `b` the state slope at the graph.
Proof sketch: `canonicalPrimitive_spec` (`threshold < ‖q‖`, `4 ‖q‖ < 2 ‖Q‖` from the wide room) and `IsSlopePrimitive` at
`passagePoint … z ∈ lateralPolygonDomain` (`q` in the inner room of `‖q‖`: in the polygon by `passagePath_geometry` at the
input parameter, `‖q‖/2 < ‖q‖ < 2‖q‖`; the parameters in the lateral box at `2 ‖Q‖`: the room bounds, as in
`passageRoom_of_mem`) give the derivative `additiveALinearSlope … = sign (1 + Z) + b(z)/z` with `Z` the last lateral profile
`δ exp (-(log_L z - log_L q)) = δ q / z` (`L.geometry.exponential` at `z` and `q`). `slowPrimitivePart` subtracts
`sign (z + δ q Complex.log z)`, of derivative `sign (1 + δ q / z)` on the slit plane (principal side `0 < re ∨ 0 < ±im`, `Complex.hasDerivAt_log`).
Source: `06-additive.tex:729–733,813–826`. -/
theorem slowPart_hasDerivAt {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) :
    ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → ∀ w ∈ additiveAChargeRoom C κ
          (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
          (7 / 4 * (c' * P.parameterRadius)), ∀ z : ℂ,
      z ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt ‖q‖
        (2 * ‖Q‖) upper → (0 < z.re ∨ 0 < (if upper then z.im else -z.im)) →
      HasDerivAt (fun z' => slowPrimitivePart S (canonicalPrimitive L upper ‖q‖ (2 * ‖Q‖)) (additiveAComplexBoundedCLM C w).1 q
          (passagePoint S (q, Q, (additiveAComplexBoundedCLM C w)) z'))
        (L.entry .slope upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, (additiveAComplexBoundedCLM C w)) z) / z) z := by
  intro q Q hQroom w hw z hz hzre
  set B := additiveAComplexBoundedCLM C w with hB
  have hBbox : B ∈ additiveABoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius)) := hw.1
  have hQ' : θ₀ < q.re ∧ 3 * ‖q‖ < ‖Q‖ := ⟨hQroom.1, hQroom.2.1⟩
  have hθ1 : 1 ≤ θ₀ := by linarith [le_max_left 1 L.geometry.threshold]
  have hq_thr : max 1 L.geometry.threshold < ‖q‖ := by
    have := Complex.re_le_norm q
    linarith [hQ'.1]
  have hqpos : 0 < ‖q‖ :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 L.geometry.threshold).trans hq_thr.le)
  have hQpos : 0 < ‖Q‖ := by linarith [hQ'.2]
  have hthr : L.geometry.threshold < ‖q‖ := lt_of_le_of_lt (le_max_right _ _) hq_thr
  have hR : 4 * ‖q‖ < 2 * ‖Q‖ := by linarith [hQ'.2]
  have hGood : GoodModuli L q Q ‖q‖ (2 * ‖Q‖) := goodModuli_canonical L hq_thr hQpos
  have hinner : q ∈ L.geometry.innerRoom upper ‖q‖ (2 * ‖Q‖) :=
    (inner_mem_innerRoom L hθ1 hα₀ hα₀t hQroom hGood).1
  have hPR := charge_passageRoom P hc' hcc hθ₀ hs₀ hα₀ hα₀t hQroom B hBbox
  have hbox := passageParameters_mem_box L hPR hGood
  have hΛ := (canonicalPrimitive_spec L upper hthr hR).2
  have hx : (q, z, passageParameters S Q B.1 B.2.1 B.2.2.2) ∈
      lateralPolygonDomain L upper ‖q‖ (2 * ‖Q‖) := ⟨hinner, hz, hbox⟩
  have hd1 : HasDerivAt
      (fun w' : ℂ => canonicalPrimitive L upper ‖q‖ (2 * ‖Q‖)
        (q, w', passageParameters S Q B.1 B.2.1 B.2.2.2))
      (additiveALinearSlope L.geometry S upper ‖q‖ (2 * ‖Q‖)
        (q, z, passageParameters S Q B.1 B.2.1 B.2.2.2)
        (L.graph upper ‖q‖ (2 * ‖Q‖)
          (q, z, passageParameters S Q B.1 B.2.1 B.2.2.2))) z :=
    hΛ _ hx
  have hslit : z ∈ Complex.slitPlane := by
    rcases hzre with h | h
    · exact Complex.mem_slitPlane_iff.mpr (Or.inl h)
    · refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
      cases upper <;> simp at h <;> linarith
  have hlog : HasDerivAt Complex.log z⁻¹ z := Complex.hasDerivAt_log hslit
  have hlin : HasDerivAt (fun w' : ℂ => w' + B.1 * q * Complex.log w') (1 + B.1 * q * z⁻¹) z :=
    (hasDerivAt_id z).add (hlog.const_mul (B.1 * q))
  have hfull := hd1.sub (hlin.const_mul (S.sign : ℂ))
  have hζ : passageParameters S Q B.1 B.2.1 B.2.2.2
      (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = B.1 := by
    have h : Fin.last S.slow.count = Fin.natAdd S.slow.count (0 : Fin 1) := rfl
    rw [h]
    simp [passageParameters, Fin.append_left', Fin.append_right]
  have hexq : Complex.exp (L.geometry.logarithm upper ‖q‖ (2 * ‖Q‖) q) = q :=
    L.geometry.exponential upper ‖q‖ (2 * ‖Q‖) q hthr hR (Or.inl (Or.inl hinner.1))
  have hexz : Complex.exp (L.geometry.logarithm upper ‖q‖ (2 * ‖Q‖) z) = z :=
    L.geometry.exponential upper ‖q‖ (2 * ‖Q‖) z hthr hR (Or.inl (Or.inl hz))
  have hlast := lateral_last_profile L.geometry upper ‖q‖ (2 * ‖Q‖) q z B.1
    (passageParameters S Q B.1 B.2.1 B.2.2.2) hζ hexq hexz
  refine hfull.congr_deriv ?_
  unfold additiveALinearSlope
  rw [hlast]
  simp only [AdditiveALateralLinearization.entry, passagePoint]
  ring

end Hilbert16.AdditiveA
