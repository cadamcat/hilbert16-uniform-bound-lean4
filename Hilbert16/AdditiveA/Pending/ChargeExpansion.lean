import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ChargeSeries
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassageFlow
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The charge expansion of the continued damped passage
-/

set_option maxHeartbeats 2000000

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The fiber change differs from the graph by at most the linear term plus a
quadratic remainder: splitting off the first two terms of the state power series
leaves a tail bounded by `(‖u‖ / r) ^ 2 * (r / 4)` with `r` the state radius. -/
private lemma transform_sub_graph_le {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    {x : AdditiveLateralPoint S}
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    {u : ℂ} (hu : ‖u‖ < L.stateRadius) :
    ‖L.transform upper q R x u - L.graph upper q R x‖ ≤
      ‖u‖ + ‖u‖ ^ 2 / (4 * L.stateRadius) := by
  let c : ℕ → ℂ := fun m => L.coefficient upper q R x m
  let f : ℕ → ℂ := fun m => c m * u ^ m
  have hseries : HasSum f (L.transform upper q R x u) := by
    simpa only [f, c] using L.converges upper q R x u hq hR hx hu
  have htail : HasSum (fun m => f (m + 2))
      (L.transform upper q R x u - (L.graph upper q R x + u)) := by
    simpa [f, c, Finset.sum_range_succ, L.zero_coefficient,
      L.linear_coefficient] using (hasSum_nat_add_iff' 2).mpr hseries
  have hr : 0 < L.stateRadius := L.stateRadius_positive
  have hmajorant_u : Summable (fun m => L.majorant (m + 2) * ‖u‖ ^ (m + 2)) := by
    apply L.majorant_summable.of_nonneg_of_le
    · intro m
      exact mul_nonneg (L.majorant_nonnegative _) (pow_nonneg (norm_nonneg _) _)
    · intro m
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hu.le _) (L.majorant_nonnegative _)
  have hterm_bound : ∀ m, ‖f (m + 2)‖ ≤ L.majorant (m + 2) * ‖u‖ ^ (m + 2) := by
    intro m
    dsimp [f, c]
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right
      (L.majorizes upper q R x (m + 2) hq hR hx (by omega))
      (pow_nonneg (norm_nonneg _) _)
  have htail_norm_summable : Summable (fun m => ‖f (m + 2)‖) :=
    hmajorant_u.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bound
  have htail_norm : ‖L.transform upper q R x u - L.graph upper q R x - u‖ ≤
      ∑' m, ‖f (m + 2)‖ := by
    calc ‖L.transform upper q R x u - L.graph upper q R x - u‖
        = ‖L.transform upper q R x u - (L.graph upper q R x + u)‖ := by congr 1; ring
      _ = ‖∑' m, f (m + 2)‖ := by rw [← htail.tsum_eq]
      _ ≤ ∑' m, ‖f (m + 2)‖ := norm_tsum_le_tsum_norm htail_norm_summable
  let α : ℝ := (‖u‖ / L.stateRadius) ^ 2
  have hscaled_power : ∀ m, ‖u‖ ^ (m + 2) ≤ α * L.stateRadius ^ (m + 2) := by
    intro m
    dsimp [α]
    calc ‖u‖ ^ (m + 2) = ‖u‖ ^ m * ‖u‖ ^ 2 := by rw [pow_add]
      _ ≤ L.stateRadius ^ m * ‖u‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hu.le _) (sq_nonneg _)
      _ = (‖u‖ / L.stateRadius) ^ 2 * L.stateRadius ^ (m + 2) := by
        rw [div_pow]
        field_simp [ne_of_gt hr]
        ring
  have hmajorant_scaled : ∀ m, L.majorant (m + 2) * ‖u‖ ^ (m + 2) ≤
      α * (L.majorant (m + 2) * L.stateRadius ^ (m + 2)) := by
    intro m
    calc L.majorant (m + 2) * ‖u‖ ^ (m + 2) ≤
        L.majorant (m + 2) * (α * L.stateRadius ^ (m + 2)) :=
          mul_le_mul_of_nonneg_left (hscaled_power m) (L.majorant_nonnegative _)
      _ = α * (L.majorant (m + 2) * L.stateRadius ^ (m + 2)) := by ring
  have hscaled_sum :
      (∑' m, L.majorant (m + 2) * ‖u‖ ^ (m + 2)) ≤ α * (L.stateRadius / 4) := by
    calc (∑' m, L.majorant (m + 2) * ‖u‖ ^ (m + 2)) ≤
        ∑' m, α * (L.majorant (m + 2) * L.stateRadius ^ (m + 2)) :=
          hmajorant_u.tsum_le_tsum hmajorant_scaled (L.majorant_summable.mul_left α)
      _ = α * ∑' m, L.majorant (m + 2) * L.stateRadius ^ (m + 2) := by
        rw [tsum_mul_left]
      _ ≤ α * (L.stateRadius / 4) :=
        mul_le_mul_of_nonneg_left L.majorant_small (sq_nonneg _)
  have hfinal : α * (L.stateRadius / 4) = ‖u‖ ^ 2 / (4 * L.stateRadius) := by
    dsimp [α]
    field_simp [ne_of_gt hr]
  have hquad : ‖L.transform upper q R x u - L.graph upper q R x - u‖ ≤
      ‖u‖ ^ 2 / (4 * L.stateRadius) := by
    calc ‖L.transform upper q R x u - L.graph upper q R x - u‖ ≤ ∑' m, ‖f (m + 2)‖ :=
          htail_norm
      _ ≤ ∑' m, L.majorant (m + 2) * ‖u‖ ^ (m + 2) :=
          htail_norm_summable.tsum_le_tsum hterm_bound hmajorant_u
      _ ≤ α * (L.stateRadius / 4) := hscaled_sum
      _ = ‖u‖ ^ 2 / (4 * L.stateRadius) := hfinal
  calc ‖L.transform upper q R x u - L.graph upper q R x‖
      = ‖(L.transform upper q R x u - L.graph upper q R x - u) + u‖ := by congr 1; ring
    _ ≤ ‖L.transform upper q R x u - L.graph upper q R x - u‖ + ‖u‖ := norm_add_le _ _
    _ ≤ ‖u‖ ^ 2 / (4 * L.stateRadius) + ‖u‖ := by linarith
    _ = ‖u‖ + ‖u‖ ^ 2 / (4 * L.stateRadius) := by ring

/- Proof sketch. Fix `q, Q, w` and put `y = additiveAComplexBoundedCLM C w`, `p = (q, Q, y)`,
`q' = ‖q‖`, `R = 2 ‖Q‖`, `Λ = canonicalPrimitive L upper q' R`, `P = exp (-(Q - q))`,
`U = passageLinearInput L upper q' R Λ p`, `m` the minimum of the three radii.
(1) Rooms. `(q, Q)` lies in `additiveWideClockRoom Φ.threshold 1 (tilt/64) upper` and in `Φ`'s wide
clock room (`θ₀ = Φ.threshold + 2`, `s₀ = max 1 Φ.slope + 1`, `α₀ ≤ min Φ.angle (tilt/64)`; the angle
conditions are monotone because `q.re, Q.re > 0`, as in `additiveAComplexBounded_mem_passageDomain`,
ChargeParts.lean:956). From `w ∈ room`: `y ∈ additiveABoundedBox S (7/4 c' m) (7/4 c' ρ)` and
`|y.1.im| < 3/4 Φ.deviation`; `|y.1.im| ≤ ‖y.1‖ < 7/4 c' m ≤ tilt / 1000` (`c' ≤ 1/2000`). So
`p ∈ additiveALateralDomain S Φ.threshold 1 (tilt/64) (tilt/1000) (2 c' m) (2 c' ρ) upper`, hence
`PassageRoom L Φ.threshold 1 (tilt/64) (tilt/1000) upper p` (`passageRoom_of_mem`,
PassageExistence.lean; `hcc` unfolds to `c' ≤ passageFraction _`), and `p` lies in `Φ`'s lateral
domain.
(2) Moduli. `GoodModuli L q Q q' R` (`goodModuli_canonical`) and `IsSlopePrimitive L upper q' R Λ`
(`canonicalPrimitive_spec`, `L.threshold < ‖q‖`, `4 ‖q‖ < 2 ‖Q‖`).
(3) `additiveAChargeBase Φ C q Q w = Φ.output q Q y = framedPassage L upper q' R Λ p`: `Φ.lateral`
at `Λ`, then `hend` rewrites `Φ.endpoint q y.1 Q` to `inverseAction (q, y.1, Q)`; the result is
`framedPassage` by definition (PassageRoom.lean:58).
(4) `framedPassage_chargeSeries` (ChargeSeries.lean:47): `‖P U‖ < L.stateRadius` and the series
`∑ₘ tₘ (P U)^m` with `tₘ = L.coefficient upper q' R x_out m` has sum `framedPassage …`; and
`exp (-(n : ℂ) * (Q - q)) * additiveAChargeCoefficient L upper n q Q y = tₙ (P U)^n`
(`Complex.exp_nat_mul`, `mul_pow`).
(5) Tail. With `‖U‖ ≤ L.stateRadius` (`hU`): for `K ≥ 1` the tail is at most
`(L.stateRadius / 4) ‖P‖^(K+1)` (the argument of `lateralTransform_truncatedCharge_bound`,
ChargeParts.lean:401, applied to the series of (4); or that lemma itself after identifying the sum
with `L.transform … (P U)` by `L.converges` and `HasSum.unique`); for `K = 0` the tail is
`P U + ∑_{m ≥ 2} tₘ (P U)^m` (`L.linear_coefficient`), at most `(L.stateRadius + L.stateRadius / 4) ‖P‖`
by `L.majorizes`, `L.majorant_small` and `‖P U‖ ≤ L.stateRadius ‖P‖`. Take
`constant = 2 * L.stateRadius`.
Source: `06-additive.tex:1065–1078`. -/
/-- The charge expansion of the continued damped passage: on the clock rooms and the bounded room
of the charge description, the continued passage differs from its degree-`K` charge sum with the
coefficients `additiveAChargeCoefficient` by at most a constant times `‖P‖^(K+1)`,
`P = exp (-(Q - q))`. The two inputs are `additiveAComplexPassage_endpoint_eq_inverseAction`
(`Pending/ChargeEndpoint.lean`) and `norm_passageLinearInput_le` (`Pending/ChargeLinearInput.lean`).
Source: `06-additive.tex:1065–1078`. -/
theorem additiveA_charge_expansion {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' θ : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeFraction (additiveARoomData S))
    (Φ : AdditiveAComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S)
    (hend : ∀ (upper : Bool) (q δ Q : ℂ),
      (q, Q) ∈ additiveWideClockRoom (additiveAChargeTheta0 Φ) (additiveAChargeSlope0 Φ)
        (additiveAChargeAngle0 Φ) upper →
      ‖δ‖ < 2 * c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt →
      |δ.im| < Φ.deviation → Φ.endpoint q δ Q = inverseAction (q, δ, Q))
    (hU : ∀ {θ s ε κ : ℝ} {upper : Bool} {p : ℂ × ℂ × AdditiveABoundedPoint S},
      PassageRoom L θ s ε κ upper p → ∀ {q' R : ℝ}, GoodModuli L p.1 p.2.1 q' R →
      ∀ {Λ : AdditiveLateralPoint S → ℂ}, IsSlopePrimitive L upper q' R Λ →
        ‖passageLinearInput L upper q' R Λ p‖ ≤ L.stateRadius)
    (upper : Bool) (K_budget : ℕ) :
    ∃ constant : ℝ, 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom (additiveAChargeTheta0 Φ)
          (additiveAChargeSlope0 Φ) (additiveAChargeAngle0 Φ) upper →
        ∀ w ∈ additiveAChargeRoom C (3 / 4 * Φ.deviation)
            (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
            (7 / 4 * (c' * P.parameterRadius)),
          ‖additiveAChargeBase Φ C q Q w -
              ∑ n ∈ Finset.range (K_budget + 1),
                Complex.exp (-(n : ℂ) * (Q - q)) *
                  additiveAChargeCoefficient L upper n q Q (additiveAComplexBoundedCLM C w)‖ ≤
            constant * ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1) := by
  classical
  have hρ := L.stateRadius_positive
  refine ⟨2 * L.stateRadius, by linarith, ?_⟩
  intro q Q hqQ w hw
  -- the bounded point carried by the ambient point
  set y : AdditiveABoundedPoint S := additiveAComplexBoundedCLM C w with hy
  simp only [additiveAChargeRoom, Set.mem_ofPred_eq, ← hy] at hw
  obtain ⟨hbox, him⟩ := hw
  -- the three radii of the room
  set m : ℝ := min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt with hm
  have hmpos : 0 < m :=
    lt_min (lt_min P.profileRadius_positive A.formal.fiberRadius_positive)
      L.geometry.tilt_positive
  have hmtilt : m ≤ L.geometry.tilt := min_le_right _ _
  have hcm : 0 ≤ c' * m := mul_nonneg hc'.le hmpos.le
  have hcρ : 0 ≤ c' * P.parameterRadius :=
    mul_nonneg hc'.le P.parameterRadius_positive.le
  have htilt : 0 < L.geometry.tilt := L.geometry.tilt_positive
  have hc2000 : c' ≤ 1 / 2000 :=
    hcc.trans (by unfold additiveAChargeFraction; exact min_le_left _ _)
  -- the clock data
  have hθ₀ : additiveAChargeTheta0 Φ = Φ.threshold + 2 := rfl
  have hs₀ : additiveAChargeSlope0 Φ = max 1 Φ.slope + 1 := rfl
  have hα₀ : additiveAChargeAngle0 Φ = min Φ.angle (L.geometry.tilt / 64) / 2 := rfl
  have hΦθ : max 1 L.geometry.threshold < Φ.threshold := Φ.threshold_large
  have hs0one : 1 ≤ additiveAChargeSlope0 Φ := by rw [hs₀]; have := le_max_left 1 Φ.slope; linarith
  have hs0Φ : Φ.slope ≤ additiveAChargeSlope0 Φ := by
    rw [hs₀]; have := le_max_right 1 Φ.slope; linarith
  have hαmin : 0 < min Φ.angle (L.geometry.tilt / 64) := lt_min Φ.angle_positive (by positivity)
  have hαΦ : additiveAChargeAngle0 Φ ≤ Φ.angle := by
    rw [hα₀]
    calc min Φ.angle (L.geometry.tilt / 64) / 2 ≤ min Φ.angle (L.geometry.tilt / 64) := by
          linarith
      _ ≤ Φ.angle := min_le_left _ _
  have hαt : additiveAChargeAngle0 Φ ≤ L.geometry.tilt / 64 := by
    rw [hα₀]
    calc min Φ.angle (L.geometry.tilt / 64) / 2 ≤ min Φ.angle (L.geometry.tilt / 64) := by
          linarith
      _ ≤ L.geometry.tilt / 64 := min_le_right _ _
  have hqre : 1 < q.re := by
    have h1 := hqQ.1
    rw [hθ₀] at h1
    have h2 := le_max_left (1 : ℝ) L.geometry.threshold
    linarith
  have hqre0 : 0 < q.re := by linarith
  have hqn1 : 1 < ‖q‖ := lt_of_lt_of_le hqre (Complex.re_le_norm q)
  have hQn0 : 0 < ‖Q‖ := by have := hqQ.2.1; linarith [norm_nonneg q]
  have hQn1 : 1 < ‖Q‖ := by have := hqQ.2.1; linarith [norm_nonneg q, hqn1]
  have hlogQ : 0 < Real.log ‖Q‖ := Real.log_pos hQn1
  have hQsub : 0 < (Q - q).re := by
    have h1 := hqQ.2.2.1
    have h2 : 0 < additiveAChargeSlope0 Φ * Real.log ‖Q‖ :=
      mul_pos (lt_of_lt_of_le zero_lt_one hs0one) hlogQ
    linarith
  have hQre0 : 0 < Q.re := by
    have := hQsub
    rw [Complex.sub_re] at this
    linarith
  -- the passage room at the description's threshold
  have hθ0one : 1 ≤ additiveAChargeTheta0 Φ := by
    rw [hθ₀]; have := le_max_left (1 : ℝ) L.geometry.threshold; linarith
  have hclock1 : (q, Q) ∈ additiveWideClockRoom (additiveAChargeTheta0 Φ) 1
      (L.geometry.tilt / 64) upper := by
    refine ⟨hqQ.1, hqQ.2.1, ?_, ?_, ?_⟩
    · have h1 := hqQ.2.2.1
      have h2 : Real.log ‖Q‖ ≤ additiveAChargeSlope0 Φ * Real.log ‖Q‖ :=
        le_mul_of_one_le_left hlogQ.le hs0one
      linarith
    · have hprod : additiveAChargeAngle0 Φ * q.re ≤ (L.geometry.tilt / 64) * q.re :=
        mul_le_mul_of_nonneg_right hαt hqre0.le
      linarith [hqQ.2.2.2.1]
    · have hprod : additiveAChargeAngle0 Φ * Q.re ≤ (L.geometry.tilt / 64) * Q.re :=
        mul_le_mul_of_nonneg_right hαt hQre0.le
      linarith [hqQ.2.2.2.2]
  have hbox2 : y ∈ additiveABoundedBox S (2 * c' * m) (2 * c' * P.parameterRadius) := by
    obtain ⟨h1, h2, h3, h4⟩ := hbox
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : 7 / 4 * (c' * m) ≤ 2 * c' * m := by nlinarith
      linarith
    · have : 7 / 4 * (c' * m) ≤ 2 * c' * m := by nlinarith
      linarith
    · have : 7 / 4 * (c' * m) ≤ 2 * c' * m := by nlinarith
      linarith
    · have : 7 / 4 * (c' * P.parameterRadius) ≤ 2 * c' * P.parameterRadius := by nlinarith
      linarith
  have hsmall64 : 7 / 4 * (c' * m) ≤ L.geometry.tilt / 1000 := by
    have h4 : c' * m ≤ c' * L.geometry.tilt :=
      mul_le_mul_of_nonneg_left hmtilt hc'.le
    nlinarith
  have him2 : |y.1.im| < L.geometry.tilt / 1000 := by
    have h1 : |y.1.im| ≤ ‖y.1‖ := Complex.abs_im_le_norm y.1
    have h2 : ‖y.1‖ < 7 / 4 * (c' * m) := hbox.1
    linarith
  have hdom1 : (q, Q, y) ∈ additiveALateralDomain S (additiveAChargeTheta0 Φ) 1
      (L.geometry.tilt / 64) (L.geometry.tilt / 1000) (2 * c' * m)
      (2 * c' * P.parameterRadius) upper :=
    ⟨hclock1, hbox2, him2⟩
  have hroom : PassageRoom L (additiveAChargeTheta0 Φ) 1 (L.geometry.tilt / 64)
      (L.geometry.tilt / 1000) upper (q, Q, y) :=
    passageRoom_of_mem P hc' hcc hθ0one hdom1
  -- the lateral domain of the continued passage itself
  have hdomΦ : (q, Q, y) ∈ additiveALateralDomain S Φ.threshold Φ.slope Φ.angle Φ.deviation
      (2 * c' * m) (2 * c' * P.parameterRadius) upper := by
    refine ⟨⟨?_, hqQ.2.1, ?_, ?_, ?_⟩, hbox2, ?_⟩
    · have := hqQ.1; rw [hθ₀] at this; linarith
    · have h1 := hqQ.2.2.1
      have h2 : Φ.slope * Real.log ‖Q‖ ≤ additiveAChargeSlope0 Φ * Real.log ‖Q‖ :=
        mul_le_mul_of_nonneg_right hs0Φ hlogQ.le
      linarith
    · have hprod : additiveAChargeAngle0 Φ * q.re ≤ Φ.angle * q.re :=
        mul_le_mul_of_nonneg_right hαΦ hqre0.le
      linarith [hqQ.2.2.2.1]
    · have hprod : additiveAChargeAngle0 Φ * Q.re ≤ Φ.angle * Q.re :=
        mul_le_mul_of_nonneg_right hαΦ hQre0.le
      linarith [hqQ.2.2.2.2]
    · linarith [him, Φ.deviation_positive]
  -- the fitting moduli and the canonical slope primitive
  have hqbig : max 1 L.geometry.threshold < ‖q‖ := by
    have h1 : max 1 L.geometry.threshold < additiveAChargeTheta0 Φ := by
      rw [hθ₀]; linarith
    exact lt_of_lt_of_le (lt_trans h1 hqQ.1) (Complex.re_le_norm q)
  have hgood : GoodModuli L q Q ‖q‖ (2 * ‖Q‖) := goodModuli_canonical L hqbig hQn0
  have hqL : L.geometry.threshold < ‖q‖ :=
    lt_of_le_of_lt (le_max_right 1 L.geometry.threshold) hqbig
  have hR2 : 4 * ‖q‖ < 2 * ‖Q‖ := by have := hqQ.2.1; linarith [norm_nonneg q]
  set Λ : AdditiveLateralPoint S → ℂ := canonicalPrimitive L upper ‖q‖ (2 * ‖Q‖) with hΛdef
  have hΛ : IsSlopePrimitive L upper ‖q‖ (2 * ‖Q‖) Λ :=
    (canonicalPrimitive_spec L upper hqL hR2).2
  -- the endpoint and linear-coordinate hypotheses
  have hδ : ‖y.1‖ < 2 * c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt := by
    have h1 := hbox.1
    have h2 : 7 / 4 * (c' * m) ≤ 2 * c' * m := by nlinarith
    linarith
  have hδim : |y.1.im| < Φ.deviation := by linarith [him, Φ.deviation_positive]
  -- the charge base is the conjugacy formula at the canonical moduli
  have hbase : additiveAChargeBase Φ C q Q w =
      framedPassage L upper ‖q‖ (2 * ‖Q‖) Λ (q, Q, y) := by
    have hout : Φ.output q Q y = lateralPassage L upper ‖q‖ (2 * ‖Q‖) Λ q
        (Φ.endpoint q y.1 Q)
        (passageParameters S Q y.1 y.2.1 y.2.2.2) y.2.2.1 :=
      Φ.lateral upper (q, Q, y) hdomΦ Λ hΛ
    simp only [additiveAChargeBase]
    rw [show additiveAComplexBoundedCLM C w = y from hy.symm]
    rw [hout, hend upper q y.1 Q hqQ hδ hδim]
    rfl
  -- the exact charge series
  have hcharge := framedPassage_chargeSeries L hroom hgood hΛ
  obtain ⟨hPU, hHasSum⟩ := hcharge
  -- the parameter point of the series is in the lateral parameter domain
  have hxpar : passagePoint S (q, Q, y)
      (passageOut S q (inverseAction (q, y.1, Q))) ∈
      additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper
        ‖q‖ (2 * ‖Q‖) := by
    have hroom0 : (q, y.1, q) ∈ inverseActionRoom := by
      have hδ64 : ‖y.1‖ < 1 / 64 := by
        have h1 := hbox.1
        have h2 : L.geometry.tilt / 1000 < 1 / 64 := by
          have := L.geometry.tilt_small
          linarith
        linarith
      refine ⟨hδ64, ?_, ?_⟩
      · linarith
      · show -(‖q‖ * ‖q‖ / 2) < (q * starRingEnd ℂ q).re
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        nlinarith
    have hγ1 := passagePath_one (S := S) (Q := Q) hroom0
    have hd := (passage_damping L hroom hgood hΛ (τ := 1) ⟨zero_le_one, le_refl 1⟩).1
    rw [hγ1] at hd
    exact ⟨hd.1, Or.inl (Or.inl hd.2.1), hd.2.2⟩
  -- the two terms of the expansion
  set Pc : ℂ := Complex.exp (-(Q - q)) with hPc
  set U : ℂ := passageLinearInput L upper ‖q‖ (2 * ‖Q‖) Λ (q, Q, y) with hUdef
  have hxout : passagePoint S (q, Q, y) (passageOut S q (inverseAction (q, y.1, Q))) ∈
      additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper
        ‖q‖ (2 * ‖Q‖) := hxpar
  have hconv : HasSum (fun n => L.coefficient upper ‖q‖ (2 * ‖Q‖)
        (passagePoint S (q, Q, y) (passageOut S q (inverseAction (q, y.1, Q)))) n *
        (Pc * U) ^ n)
      (L.transform upper ‖q‖ (2 * ‖Q‖)
        (passagePoint S (q, Q, y) (passageOut S q (inverseAction (q, y.1, Q)))) (Pc * U)) :=
    L.converges upper ‖q‖ (2 * ‖Q‖) _ (Pc * U) hqL hR2 hxpar hPU
  have hval : framedPassage L upper ‖q‖ (2 * ‖Q‖) Λ (q, Q, y) =
      L.transform upper ‖q‖ (2 * ‖Q‖)
        (passagePoint S (q, Q, y) (passageOut S q (inverseAction (q, y.1, Q)))) (Pc * U) :=
    hHasSum.unique hconv
  -- the charge sum is the truncated series in the transported coordinate
  have hsum_eq : (∑ n ∈ Finset.range (K_budget + 1),
        Complex.exp (-(n : ℂ) * (Q - q)) *
          additiveAChargeCoefficient L upper n q Q y) =
      ∑ n ∈ Finset.range (K_budget + 1), L.coefficient upper ‖q‖ (2 * ‖Q‖)
        (passagePoint S (q, Q, y) (passageOut S q (inverseAction (q, y.1, Q)))) n *
        (Pc * U) ^ n := by
    refine Finset.sum_congr rfl ?_
    intro n _
    have hexp : Complex.exp (-(n : ℂ) * (Q - q)) = Pc ^ n := by
      rw [hPc]
      calc Complex.exp (-(n : ℂ) * (Q - q)) = Complex.exp ((n : ℂ) * (-(Q - q))) := by
            congr 1; ring
        _ = Complex.exp (-(Q - q)) ^ n := Complex.exp_nat_mul _ n
    rw [additiveAChargeCoefficient, hexp, mul_pow]
    ring
  -- the exponential is a contraction on the clock room
  have hPc1 : ‖Pc‖ ≤ 1 := by
    rw [hPc, Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hUle : ‖U‖ ≤ L.stateRadius := hU hroom hgood hΛ
  -- the tail of the series
  have hmain : ‖framedPassage L upper ‖q‖ (2 * ‖Q‖) Λ (q, Q, y) -
      ∑ n ∈ Finset.range (K_budget + 1), L.coefficient upper ‖q‖ (2 * ‖Q‖)
        (passagePoint S (q, Q, y) (passageOut S q (inverseAction (q, y.1, Q)))) n *
        (Pc * U) ^ n‖ ≤ (2 * L.stateRadius) * ‖Pc‖ ^ (K_budget + 1) := by
    rw [hval]
    rcases Nat.eq_zero_or_pos K_budget with hK0 | hKpos
    · subst hK0
      rw [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, L.zero_coefficient]
      rw [show (0 : ℕ) + 1 = 1 from rfl, pow_one]
      have hquad := transform_sub_graph_le L hqL hR2 hxpar hPU
      have hn1 : ‖Pc * U‖ ≤ L.stateRadius * ‖Pc‖ := by
        calc ‖Pc * U‖ = ‖Pc‖ * ‖U‖ := norm_mul _ _
          _ = ‖U‖ * ‖Pc‖ := mul_comm _ _
          _ ≤ L.stateRadius * ‖Pc‖ := mul_le_mul_of_nonneg_right hUle (norm_nonneg Pc)
      have hn2 : ‖Pc * U‖ ^ 2 / (4 * L.stateRadius) ≤ L.stateRadius * ‖Pc‖ / 4 := by
        have hsq : ‖Pc * U‖ ^ 2 ≤ (L.stateRadius * ‖Pc‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn1 2
        have hP0 : 0 ≤ ‖Pc‖ := norm_nonneg _
        have hP2 : ‖Pc‖ ^ 2 ≤ ‖Pc‖ := by nlinarith
        calc ‖Pc * U‖ ^ 2 / (4 * L.stateRadius) ≤
            (L.stateRadius * ‖Pc‖) ^ 2 / (4 * L.stateRadius) :=
              div_le_div_of_nonneg_right hsq (by positivity)
          _ = L.stateRadius * ‖Pc‖ ^ 2 / 4 := by field_simp
          _ ≤ L.stateRadius * ‖Pc‖ / 4 := by
              apply div_le_div_of_nonneg_right _ (by norm_num)
              nlinarith
      nlinarith [hquad, hn1, hn2, norm_nonneg Pc, hρ]
    · have hK : 1 ≤ K_budget := hKpos
      have htail := lateralTransform_truncatedCharge_bound L upper hqL hR2 hxpar
        (P := Pc) (U := U) hPU (K := K_budget) hK
      have hratio : ‖U‖ / L.stateRadius ≤ 1 := by
        rw [div_le_one hρ]
        exact hUle
      have hrpow : (‖U‖ / L.stateRadius) ^ (K_budget + 1) ≤ 1 :=
        pow_le_one₀ (div_nonneg (norm_nonneg _) hρ.le) hratio
      have hstep : (L.stateRadius / 4) * (‖U‖ / L.stateRadius) ^ (K_budget + 1) *
            ‖Pc‖ ^ (K_budget + 1) ≤ (2 * L.stateRadius) * ‖Pc‖ ^ (K_budget + 1) := by
        have hp : 0 ≤ ‖Pc‖ ^ (K_budget + 1) := pow_nonneg (norm_nonneg _) _
        calc (L.stateRadius / 4) * (‖U‖ / L.stateRadius) ^ (K_budget + 1) *
              ‖Pc‖ ^ (K_budget + 1)
            ≤ (L.stateRadius / 4) * 1 * ‖Pc‖ ^ (K_budget + 1) := by
              apply mul_le_mul_of_nonneg_right _ hp
              exact mul_le_mul_of_nonneg_left hrpow (by positivity)
          _ ≤ (2 * L.stateRadius) * ‖Pc‖ ^ (K_budget + 1) := by nlinarith
      linarith
  rw [hbase, hsum_eq]
  exact hmain

end Hilbert16.AdditiveA
