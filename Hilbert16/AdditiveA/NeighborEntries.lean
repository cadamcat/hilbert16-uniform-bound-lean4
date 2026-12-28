import Hilbert16.AdditiveA.NeighborComplex
import Hilbert16.AdditiveA.NeighborCore
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.NeighborTransformComplex
import Hilbert16.AdditiveA.Pending.CoefficientCauchy
import Hilbert16.AdditiveA.Pending.NeighborBox
import Hilbert16.AdditiveA.Pending.PolygonStar
import Hilbert16.AdditiveA.Pending.ProfilesAgree
import Hilbert16.AdditiveA.Pending.SlopeLipschitz
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Entry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Neighboring anchors: the three kinds of lateral entries at complex points

Beyond a fixed multiple of `max (|w|, q)`, the graphs and state slopes of two
neighboring outer anchors differ at complex lateral points by a power of the
anchor times `exp (-(9/2) R)`. For the fiber Taylor coefficient of degree `m`
the multiple grows linearly in `m`: the coefficients are extracted by Cauchy
estimates on a fiber disk of radius `exp (-Ξ)` times a fixed fraction, which
costs `exp ((m + 4) Ξ)`; beyond that multiple the difference is a power of the
anchor times `exp (-5 R)`, uniformly in `m`.
Source: `06-additive.tex:696–726`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The anchor multiple beyond which fiber coefficients of degree `m` of
neighboring anchors are compared. -/
def fiberAnchorFactor {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (m : ℕ) : ℝ :=
  4 * ((m : ℝ) + 4) * (12 + 8 * neighborC S + 12 * neighborC S / L.geometry.obstacle +
    max 0 (-Real.log (neighborFiberFraction (additiveARoomData S) * L.stateRadius)) +
    max 0 (Real.log L.stateRadius))

theorem fiberAnchorFactor_ge {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (m : ℕ) :
    16 * ((m : ℝ) + 4) ≤ fiberAnchorFactor L m := by
  unfold fiberAnchorFactor
  have h1 : 0 ≤ neighborC S := neighborC_nonneg S
  have h2 : 0 ≤ 12 * neighborC S / L.geometry.obstacle :=
    div_nonneg (by linarith) L.geometry.obstacle_positive.le
  have h3 : 0 ≤ max 0 (-Real.log (neighborFiberFraction (additiveARoomData S) * L.stateRadius)) :=
    le_max_left _ _
  have h4 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h5 : 0 ≤ max 0 (Real.log L.stateRadius) := le_max_left _ _
  nlinarith

/-- The bound `(8 R) ^ (2 C) e ^ (8 C)` written as a constant times a power. -/
theorem neighborLoss_eq (S : AdditiveASpec) {R : ℝ} (hR : 0 ≤ R) :
    neighborLoss S R = 8 ^ (2 * neighborC S) * Real.exp (8 * neighborC S) *
      R ^ (2 * neighborC S) := by
  unfold neighborLoss
  rw [Real.mul_rpow (by norm_num) hR]
  ring

set_option maxHeartbeats 4000000 in
/-- Graphs of neighboring anchors at complex points beyond `16 max (|w|, q)`.
Source: `06-additive.tex:696–726`. -/
theorem neighbor_graph_entry {S : AdditiveASpec} (L : AdditiveALateralLinearization S) :
    ∃ Kn : ℝ, 0 ≤ Kn ∧ ∀ (upper : Bool) (q R₁ R₂ : ℝ) (z w : ℂ)
      (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)),
      L.geometry.threshold < q → 4 * q < R₁ → 16 * max ‖w‖ q ≤ R₁ → R₁ ≤ R₂ →
      z ∈ L.geometry.innerRoom upper q R₁ →
      w ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
        L.geometry.tilt q R₁ upper →
      a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
        L.parameterRadius R₂ →
      ‖L.graph upper q R₂ (z, w, a) - L.graph upper q R₁ (z, w, a)‖ ≤
        Kn * R₁ ^ (2 * neighborC S) * Real.exp (-(9 / 2) * R₁) := by
  set C := neighborC S with hC
  set o := L.geometry.obstacle with ho
  have hC0 : 0 ≤ C := neighborC_nonneg S
  have hr0 : 0 < L.stateRadius := L.stateRadius_positive
  refine ⟨L.stateRadius / 8 * (8 ^ (2 * C) * Real.exp (8 * C)) *
    Real.exp (4 * C + 6 * C / o), by positivity, ?_⟩
  intro upper q R₁ R₂ z w a hq hR₁ hA hRR hz hw ha
  have hq0 : 0 < q := by linarith [L.geometry.threshold_large]
  have hmx : ‖w‖ ≤ max ‖w‖ q := le_max_left _ _
  have hmq : q ≤ max ‖w‖ q := le_max_right _ _
  have hwR : ‖w‖ ≤ R₁ := by nlinarith [norm_nonneg w]
  have h := neighbor_graph_complex L hq hR₁ hRR hz hw hwR ha
  rw [norm_sub_rev]
  refine h.trans ?_
  have hR₁0 : 0 ≤ R₁ := by linarith
  rw [neighborLoss_eq S hR₁0]
  have hexp : Real.exp (-(21 / 4) * R₁) *
      Real.exp (5 * ‖w‖ + 7 * q + 4 * neighborC S + 6 * neighborC S / L.geometry.obstacle) ≤
      Real.exp (4 * C + 6 * C / o) * Real.exp (-(9 / 2) * R₁) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [norm_nonneg w]
  calc L.stateRadius / 8 * (8 ^ (2 * neighborC S) * Real.exp (8 * neighborC S) *
          R₁ ^ (2 * neighborC S)) * Real.exp (-(21 / 4) * R₁) *
        Real.exp (5 * ‖w‖ + 7 * q + 4 * neighborC S + 6 * neighborC S / L.geometry.obstacle)
      = L.stateRadius / 8 * (8 ^ (2 * C) * Real.exp (8 * C)) * R₁ ^ (2 * C) *
          (Real.exp (-(21 / 4) * R₁) *
            Real.exp (5 * ‖w‖ + 7 * q + 4 * neighborC S + 6 * neighborC S / L.geometry.obstacle)) := by
        ring
    _ ≤ L.stateRadius / 8 * (8 ^ (2 * C) * Real.exp (8 * C)) * R₁ ^ (2 * C) *
          (Real.exp (4 * C + 6 * C / o) * Real.exp (-(9 / 2) * R₁)) := by
        gcongr
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
/-- State slopes of neighboring anchors at complex points beyond
`16 max (|w|, q)`. Source: `06-additive.tex:696–726`. -/
theorem neighbor_slope_entry {S : AdditiveASpec} (L : AdditiveALateralLinearization S) :
    ∃ Kn : ℝ, 0 ≤ Kn ∧ ∀ (upper : Bool) (q R₁ R₂ : ℝ) (z w : ℂ)
      (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)),
      L.geometry.threshold < q → 4 * q < R₁ → 16 * max ‖w‖ q ≤ R₁ → R₁ ≤ R₂ →
      z ∈ L.geometry.innerRoom upper q R₁ →
      w ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
        L.geometry.tilt q R₁ upper →
      a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
        L.parameterRadius R₂ →
      ‖L.entry .slope upper q R₂ (z, w, a) - L.entry .slope upper q R₁ (z, w, a)‖ ≤
        Kn * R₁ ^ (2 * neighborC S) * Real.exp (-(9 / 2) * R₁) := by
  obtain ⟨Kg, hKg, hg⟩ := neighbor_graph_entry L
  refine ⟨neighborCs S * Kg, mul_nonneg (neighborCs_nonneg S) hKg, ?_⟩
  intro upper q R₁ R₂ z w a hq hR₁ hA hRR hz hw ha
  have hq0 : 0 < q := by linarith [L.geometry.threshold_large]
  have hR₂ : 4 * q < R₂ := by linarith
  have hR₁1 : 1 ≤ R₁ := by linarith [L.geometry.threshold_large]
  obtain ⟨hboxsub, -⟩ := neighbor_box_facts S L.profileRadius_positive
    L.parameterRadius_positive hR₁1 hRR
  obtain ⟨-, -, -, -, hmono⟩ := polygon_facts L.geometry upper hq0 hR₁
  have hdom₁ : (z, w, a) ∈ additiveAParameterDomain L.geometry S L.profileRadius
      L.parameterRadius upper q R₁ :=
    ⟨hz, Set.mem_union_left _ (Set.mem_union_left _ hw), hboxsub ha⟩
  have hdom₂ : (z, w, a) ∈ additiveAParameterDomain L.geometry S L.profileRadius
      L.parameterRadius upper q R₂ :=
    ⟨⟨hmono R₂ hRR hz.1, hz.2.1, hz.2.2⟩,
      Set.mem_union_left _ (Set.mem_union_left _ (hmono R₂ hRR hw)), ha⟩
  have hagree := lateral_profiles_agree L.geometry S upper hq hR₁ hRR (x := (z, w, a)) hz.1 hw
  have hv₁ := L.graph_small upper q R₁ (z, w, a) hq hR₁ hdom₁
  have hv₂ := L.graph_small upper q R₂ (z, w, a) hq hR₂ hdom₂
  have hrS : L.stateRadius < S.stateRadius / 4 := L.stateRadius_small
  have hr0 : 0 < L.stateRadius := L.stateRadius_positive
  have hlip := neighbor_slope_lipschitz L hq hR₁ hdom₁ (L.graph upper q R₂ (z, w, a))
    (L.graph upper q R₁ (z, w, a)) (by linarith) (by linarith)
  simp only [AdditiveALateralLinearization.entry]
  rw [← hagree.2.2.2.1]
  refine hlip.trans ?_
  have hgb := hg upper q R₁ R₂ z w a hq hR₁ hA hRR hz hw ha
  have : 16 * S.field.bound / S.stateRadius ^ 2 = neighborCs S := rfl
  rw [this, mul_assoc (neighborCs S) Kg, mul_assoc (neighborCs S)]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hgb) (neighborCs_nonneg S)

set_option maxHeartbeats 8000000 in
/-- Fiber Taylor coefficients of degree `m` of neighboring anchors at complex
points beyond `fiberAnchorFactor L m · max (|w|, q)`.
Source: `06-additive.tex:696–726`. -/
theorem neighbor_fiber_entry {S : AdditiveASpec} (L : AdditiveALateralLinearization S) :
    ∃ Kn : ℝ, 0 ≤ Kn ∧ ∀ (m : ℕ) (upper : Bool) (q R₁ R₂ : ℝ) (z w : ℂ)
      (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)),
      L.geometry.threshold < q → 4 * q < R₁ → fiberAnchorFactor L m * max ‖w‖ q ≤ R₁ →
      R₁ ≤ R₂ → z ∈ L.geometry.innerRoom upper q R₁ →
      w ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
        L.geometry.tilt q R₁ upper →
      a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
        L.parameterRadius R₂ →
      ‖L.coefficient upper q R₂ (z, w, a) m - L.coefficient upper q R₁ (z, w, a) m‖ ≤
        Kn * R₁ ^ (8 * neighborC S + 1) * Real.exp (-5 * R₁) := by
  obtain ⟨K, hK, hT⟩ := neighbor_transform_complex L
  set C := neighborC S with hC
  set o := L.geometry.obstacle with ho
  set θ := neighborFiberFraction (additiveARoomData S) with hθ
  set r := L.stateRadius with hr
  have hC0 : 0 ≤ C := neighborC_nonneg S
  have hr0 : 0 < r := L.stateRadius_positive
  have ho0 : 0 < o := L.geometry.obstacle_positive
  set Mc := neighborCharacteristicBound (additiveARoomData S) with hMcdef
  have hMc1 : 1 ≤ Mc := by
    have h1 := (neighborRatioBound_spec (neighborLipschitz (additiveARoomData S))
      (by rw [neighborLipschitz_eq]; exact hC0)).1
    have h2 : 1 ≤ Real.exp (8 * neighborLipschitz (additiveARoomData S)) :=
      Real.one_le_exp (by rw [neighborLipschitz_eq]; positivity)
    simp only [hMcdef, neighborCharacteristicBound]
    nlinarith
  have hθMc : θ * Mc = 1 / 4 := by
    simp only [hθ, neighborFiberFraction, ← hMcdef]; field_simp
  have hθ0 : 0 < θ := by simp only [hθ, neighborFiberFraction, ← hMcdef]; positivity
  have hθ4 : θ ≤ 1 / 4 := by nlinarith
  set Lθ := max 0 (-Real.log (θ * r)) with hLθ
  have hLθ0 : 0 ≤ Lθ := le_max_left _ _
  refine ⟨K * (8 ^ (2 * C) * Real.exp (8 * C)) ^ 4, by positivity, ?_⟩
  intro m upper q R₁ R₂ z w a hq hR₁ hA hRR hz hw ha
  have hq1 : 1 < q := lt_trans L.geometry.threshold_large hq
  have hq0 : 0 < q := by linarith
  have hR₂ : 4 * q < R₂ := by linarith
  have hR₁1 : 1 ≤ R₁ := by linarith
  set mx := max ‖w‖ q with hmx
  have hmxw : ‖w‖ ≤ mx := le_max_left _ _
  have hmxq : q ≤ mx := le_max_right _ _
  have hA16 := fiberAnchorFactor_ge L m
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h64 : 64 * mx ≤ R₁ := by nlinarith
  obtain ⟨hboxsub, -⟩ := neighbor_box_facts S L.profileRadius_positive
    L.parameterRadius_positive hR₁1 hRR
  obtain ⟨-, -, -, -, hmono⟩ := polygon_facts L.geometry upper hq0 hR₁
  have hdom₁ : (z, w, a) ∈ additiveAParameterDomain L.geometry S L.profileRadius
      L.parameterRadius upper q R₁ :=
    ⟨hz, Set.mem_union_left _ (Set.mem_union_left _ hw), hboxsub ha⟩
  have hdom₂ : (z, w, a) ∈ additiveAParameterDomain L.geometry S L.profileRadius
      L.parameterRadius upper q R₂ :=
    ⟨⟨hmono R₂ hRR hz.1, hz.2.1, hz.2.2⟩,
      Set.mem_union_left _ (Set.mem_union_left _ (hmono R₂ hRR hw)), ha⟩
  set Ξ : ℝ := 5 * ‖w‖ + 7 * q + 8 * C + 12 * C / o with hΞ
  have hΞ0 : 0 ≤ Ξ := by positivity
  set ϱ : ℝ := θ * r * Real.exp (-Ξ) with hϱ
  have hϱ0 : 0 < ϱ := by positivity
  have hϱr : ϱ < r := by
    have : Real.exp (-Ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc ϱ ≤ θ * r * 1 := mul_le_mul_of_nonneg_left this (by positivity)
      _ < r := by nlinarith
  have hsum : ∀ u : ℂ, ‖u‖ < r → HasSum
      (fun k => (L.coefficient upper q R₂ (z, w, a) k - L.coefficient upper q R₁ (z, w, a) k) *
        u ^ k)
      (L.transform upper q R₂ (z, w, a) u - L.transform upper q R₁ (z, w, a) u) := by
    intro u hu
    have h2 := L.converges upper q R₂ (z, w, a) u hq hR₂ hdom₂ hu
    have h1 := L.converges upper q R₁ (z, w, a) u hq hR₁ hdom₁ hu
    convert h2.sub h1 using 1
    funext k
    ring
  set M : ℝ := K * neighborLoss S R₁ ^ 4 * R₁ * Real.exp (-(21 / 4) * R₁) * Real.exp (4 * Ξ)
    with hM
  have hMb : ∀ u : ℂ, ‖u‖ ≤ ϱ →
      ‖L.transform upper q R₂ (z, w, a) u - L.transform upper q R₁ (z, w, a) u‖ ≤ M := by
    intro u hu
    rw [norm_sub_rev]
    exact hT upper q R₁ R₂ z w u a hq hR₁ hRR hz hw (by linarith) (by linarith) ha hu
  have hc := norm_coeff_le_of_hasSum hϱ0 hϱr hsum hMb m
  refine hc.trans ?_
  -- numeric bookkeeping
  have hθr : (θ * r)⁻¹ ^ m ≤ Real.exp (m * Lθ) := by
    have hpos : 0 < θ * r := by positivity
    rw [← Real.exp_log hpos, ← Real.exp_neg, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) hm0)
  have hϱm : (ϱ ^ m)⁻¹ ≤ Real.exp (m * Lθ) * Real.exp (m * Ξ) := by
    have hpow : ϱ ^ m = (θ * r) ^ m * Real.exp (↑m * -Ξ) := by
      rw [hϱ, mul_pow, ← Real.exp_nat_mul]
    have hinv : (Real.exp (↑m * -Ξ))⁻¹ = Real.exp (↑m * Ξ) := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hpow, mul_inv, hinv, ← inv_pow]
    exact mul_le_mul_of_nonneg_right hθr (Real.exp_pos _).le
  have hΞmx : Ξ + Lθ ≤ (12 + 8 * C + 12 * C / o + Lθ) * mx := by
    have h1 : 1 ≤ mx := by linarith
    have : 0 ≤ 8 * C + 12 * C / o + Lθ := by positivity
    nlinarith [norm_nonneg w]
  have hexp : 4 * Ξ + (m * Lθ + m * Ξ) ≤ R₁ / 4 := by
    have hfac : fiberAnchorFactor L m * mx ≤ R₁ := hA
    unfold fiberAnchorFactor at hfac
    rw [← hC, ← ho, ← hθ, ← hr, ← hLθ] at hfac
    have h0 : 0 ≤ Ξ + Lθ := by positivity
    have hlr : 0 ≤ max 0 (Real.log r) := le_max_left _ _
    have hmx1 : 0 ≤ mx := by linarith
    have h1 : 4 * Ξ + (m * Lθ + m * Ξ) ≤ ((m : ℝ) + 4) * (Ξ + Lθ) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left hΞmx (by positivity : (0 : ℝ) ≤ (m : ℝ) + 4)
    have h3 : 0 ≤ ((m : ℝ) + 4) * max 0 (Real.log r) * mx := by positivity
    nlinarith
  have hR₁0 : 0 ≤ R₁ := by linarith
  rw [hM, neighborLoss_eq S hR₁0]
  have hloss : (8 ^ (2 * neighborC S) * Real.exp (8 * neighborC S) *
      R₁ ^ (2 * neighborC S)) ^ 4 * R₁ =
      (8 ^ (2 * C) * Real.exp (8 * C)) ^ 4 * R₁ ^ (8 * C + 1) := by
    rw [mul_pow, ← Real.rpow_natCast (R₁ ^ (2 * neighborC S)) 4, ← Real.rpow_mul hR₁0,
      Real.rpow_add_one (by linarith : R₁ ≠ 0) (8 * C)]
    push_cast
    rw [show 2 * neighborC S * 4 = 8 * C by rw [hC]; ring]
    ring
  calc K * (8 ^ (2 * neighborC S) * Real.exp (8 * neighborC S) * R₁ ^ (2 * neighborC S)) ^ 4 *
        R₁ * Real.exp (-(21 / 4) * R₁) * Real.exp (4 * Ξ) / ϱ ^ m
      = K * ((8 ^ (2 * neighborC S) * Real.exp (8 * neighborC S) *
          R₁ ^ (2 * neighborC S)) ^ 4 * R₁) *
          (Real.exp (-(21 / 4) * R₁) * Real.exp (4 * Ξ) * (ϱ ^ m)⁻¹) := by ring
    _ ≤ K * ((8 ^ (2 * C) * Real.exp (8 * C)) ^ 4 * R₁ ^ (8 * C + 1)) *
          (Real.exp (-(21 / 4) * R₁) * Real.exp (4 * Ξ) *
            (Real.exp (m * Lθ) * Real.exp (m * Ξ))) := by
        rw [hloss]
        gcongr
    _ = K * (8 ^ (2 * C) * Real.exp (8 * C)) ^ 4 * R₁ ^ (8 * C + 1) *
          Real.exp (-(21 / 4) * R₁ + (4 * Ξ + (m * Lθ + m * Ξ))) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
    _ ≤ K * (8 ^ (2 * C) * Real.exp (8 * C)) ^ 4 * R₁ ^ (8 * C + 1) * Real.exp (-5 * R₁) := by
        gcongr
        linarith

end Hilbert16.AdditiveA
