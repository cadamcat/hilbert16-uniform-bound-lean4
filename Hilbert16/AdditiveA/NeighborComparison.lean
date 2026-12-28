import Hilbert16.AdditiveA.FormalParts
import Hilbert16.AdditiveA.NeighborCore
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.Pending.BoundAbsorb
import Hilbert16.AdditiveA.Pending.CoefficientCauchy
import Hilbert16.AdditiveA.Pending.GeometricTail
import Hilbert16.AdditiveA.Pending.JetFromSup
import Hilbert16.AdditiveA.Pending.NeighborBox
import Hilbert16.AdditiveA.Pending.NeighborPath
import Hilbert16.AdditiveA.Pending.PolygonStar
import Hilbert16.AdditiveA.Pending.ProfilesAgree
import Hilbert16.AdditiveA.Pending.SlopeAnalytic
import Hilbert16.AdditiveA.Pending.SlopeLipschitz
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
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
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Neighboring outer anchors of the lateral entries

Two outer anchors `R ≤ R' ≤ 2 R` give two actual lateral graphs and fiber
changes with zero data at vertices of size comparable to `R`. Their
differences solve the linearized equations along monotone graphs from those
vertices, with exponentially small data, and therefore are `O (e ^ (-c R))`
on the common radial working interval down to the inner radius; derivatives
in the independent arguments lose only fixed powers of `R`, which the
exponential absorbs.
Source: `06-additive.tex:696–726`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem neighborCharacteristicBound_pos (D : AdditiveARoomData) :
    0 < neighborCharacteristicBound D := by
  have h0 : 0 ≤ neighborLipschitz D := by
    unfold neighborLipschitz; have := le_max_right D.boundRatio 0; linarith
  have h1 := (neighborRatioBound_spec _ h0).1
  unfold neighborCharacteristicBound
  have : 0 < neighborRatioBound (neighborLipschitz D) := by linarith
  positivity

theorem neighborFiberFraction_pos (D : AdditiveARoomData) : 0 < neighborFiberFraction D := by
  unfold neighborFiberFraction
  have := neighborCharacteristicBound_pos D
  positivity

theorem neighborFiberFraction_le (D : AdditiveARoomData) : neighborFiberFraction D ≤ 1 / 4 := by
  have h0 : 0 ≤ neighborLipschitz D := by
    unfold neighborLipschitz; have := le_max_right D.boundRatio 0; linarith
  have h1 := (neighborRatioBound_spec _ h0).1
  have h2 : 1 ≤ Real.exp (8 * neighborLipschitz D) := Real.one_le_exp (by linarith)
  have hM : 1 ≤ neighborCharacteristicBound D := by
    unfold neighborCharacteristicBound; nlinarith
  unfold neighborFiberFraction
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- The radial points of two neighboring anchors lie in both parameter domains. -/
theorem neighbor_point_mem {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R R' w : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    (hRR : R ≤ R') (hw : w ∈ Icc q R) {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
      L.parameterRadius R') :
    ((q : ℂ), (w : ℂ), a) ∈
        additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R ∧
      ((q : ℂ), (w : ℂ), a) ∈
        additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R' ∧
      (q : ℂ) ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
        L.geometry.tilt q R upper ∧
      (w : ℂ) ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
        L.geometry.tilt q R upper := by
  have hq1 : 1 < q := lt_trans L.geometry.threshold_large hq
  have hq0 : 0 < q := by linarith
  have hR1 : 1 ≤ R := by linarith
  obtain ⟨hreal, -⟩ := neighbor_path_geometry L.geometry upper hq1 hR
  obtain ⟨-, -, -, -, hmono⟩ := polygon_facts L.geometry upper hq0 hR
  have hqU := (hreal q le_rfl (by linarith)).1
  have hwU := (hreal w hw.1 (by linarith [hw.2])).1
  have hqn : ‖((q : ℝ) : ℂ)‖ = q := by simp [abs_of_pos hq0]
  obtain ⟨hboxsub, -⟩ := neighbor_box_facts S L.profileRadius_positive
    L.parameterRadius_positive hR1 hRR
  refine ⟨⟨⟨hqU, by rw [hqn]; linarith, by rw [hqn]; linarith⟩,
      Set.mem_union_left _ (Set.mem_union_left _ hwU), hboxsub ha⟩,
    ⟨⟨hmono R' hRR hqU, by rw [hqn]; linarith, by rw [hqn]; linarith⟩,
      Set.mem_union_left _ (Set.mem_union_left _ (hmono R' hRR hwU)), ha⟩, hqU, hwU⟩

/-- The scale factor of an entry: fiber coefficients of degree `m` are compared
through the Cauchy estimate on the disk of radius `ρ`. -/
def neighborEntryFactor (ρ : ℝ) : AdditiveASlowEntry → ℝ
  | .fiber m _ => 1 / ρ ^ m
  | _ => 1

/-- The actual entries of two neighboring anchors differ on the profile box of
the larger anchor by a fixed power of `R` times `exp (-(21/4) R)`. -/
theorem neighbor_entry_bound {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (entry : AdditiveASlowEntry) {upper : Bool} {q R R' w : ℝ}
    (hq : L.geometry.threshold < q) (hR : 4 * q < R) (hRR : R ≤ R') (hw : w ∈ Icc q R)
    {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
      L.parameterRadius R') :
    ‖L.entry entry upper q R ((q : ℂ), (w : ℂ), a) - L.entry entry upper q R' ((q : ℂ), (w : ℂ), a)‖ ≤
      (L.stateRadius + 11 * L.stateRadius ^ 2 * neighborCs S) * (1 + neighborCs S) *
        neighborEntryFactor (neighborFiberFraction (additiveARoomData S) * L.stateRadius) entry *
        neighborLoss S R ^ 4 * R * Real.exp (-(21 / 4) * R) := by
  obtain ⟨hg, hT⟩ := neighbor_fixed L (upper := upper) hq hR hRR hw ha
  obtain ⟨hx, hx', hqU, hwU⟩ := neighbor_point_mem L (upper := upper) hq hR hRR hw ha
  set r := L.stateRadius with hr
  set Cs := neighborCs S with hCs
  set Γ := neighborLoss S R with hΓ
  set θ := neighborFiberFraction (additiveARoomData S) with hθ
  have hr0 : 0 < r := L.stateRadius_positive
  have hCs0 : 0 ≤ Cs := neighborCs_nonneg S
  have hR1 : 1 ≤ R := by
    have := lt_trans L.geometry.threshold_large hq; linarith
  have hΓ1 : 1 ≤ Γ := one_le_neighborLoss S hR1
  have hE0 : 0 < Real.exp (-(21 / 4) * R) := Real.exp_pos _
  have hΓ4 : Γ ≤ Γ ^ 4 * R := by
    have : Γ ≤ Γ ^ 4 := by
      calc Γ = Γ ^ 1 := (pow_one Γ).symm
        _ ≤ Γ ^ 4 := pow_le_pow_right₀ hΓ1 (by norm_num)
    nlinarith
  have hbase : r / 8 * Γ ≤ (r + 11 * r ^ 2 * Cs) * (1 + Cs) * Γ ^ 4 * R := by
    have h1 : r / 8 ≤ (r + 11 * r ^ 2 * Cs) * (1 + Cs) := by
      nlinarith [mul_nonneg hr0.le hCs0, mul_nonneg (sq_nonneg r) hCs0,
        mul_nonneg (mul_nonneg (sq_nonneg r) hCs0) hCs0]
    have h2 : 0 ≤ Γ := by linarith
    calc r / 8 * Γ ≤ (r + 11 * r ^ 2 * Cs) * (1 + Cs) * Γ :=
          mul_le_mul_of_nonneg_right h1 h2
      _ ≤ (r + 11 * r ^ 2 * Cs) * (1 + Cs) * (Γ ^ 4 * R) :=
          mul_le_mul_of_nonneg_left hΓ4 (by positivity)
      _ = _ := by ring
  cases entry with
  | graph =>
      simp only [AdditiveALateralLinearization.entry, neighborEntryFactor, mul_one]
      calc _ ≤ r / 8 * Γ * Real.exp (-(21 / 4) * R) := hg
        _ ≤ _ := mul_le_mul_of_nonneg_right hbase hE0.le
  | slope =>
      simp only [AdditiveALateralLinearization.entry, neighborEntryFactor, mul_one]
      have hagree := lateral_profiles_agree L.geometry S upper hq hR hRR
        (x := ((q : ℂ), (w : ℂ), a)) hqU hwU
      rw [← hagree.2.2.2.1]
      have hrS : r < S.stateRadius / 4 := L.stateRadius_small
      have hs1 := L.graph_small upper q R _ hq hR hx
      have hs2 := L.graph_small upper q R' _ hq (by linarith) hx'
      rw [← hr] at hs1 hs2
      have hl := neighbor_slope_lipschitz L hq hR hx (L.graph upper q R ((q : ℂ), (w : ℂ), a))
        (L.graph upper q R' ((q : ℂ), (w : ℂ), a)) (by linarith) (by linarith)
      calc _ ≤ Cs * ‖L.graph upper q R ((q : ℂ), (w : ℂ), a) -
            L.graph upper q R' ((q : ℂ), (w : ℂ), a)‖ := hl
        _ ≤ Cs * (r / 8 * Γ * Real.exp (-(21 / 4) * R)) := mul_le_mul_of_nonneg_left hg hCs0
        _ ≤ _ := by
          have h3 : Cs * (r / 8 * Γ) ≤ (r + 11 * r ^ 2 * Cs) * (1 + Cs) * Γ ^ 4 * R := by
            have h1 : Cs * (r / 8) ≤ (r + 11 * r ^ 2 * Cs) * (1 + Cs) := by
              nlinarith [mul_nonneg hr0.le hCs0, mul_nonneg (sq_nonneg r) hCs0,
                mul_nonneg (mul_nonneg (sq_nonneg r) hCs0) hCs0]
            calc Cs * (r / 8 * Γ) = Cs * (r / 8) * Γ := by ring
              _ ≤ (r + 11 * r ^ 2 * Cs) * (1 + Cs) * Γ :=
                  mul_le_mul_of_nonneg_right h1 (by linarith)
              _ ≤ (r + 11 * r ^ 2 * Cs) * (1 + Cs) * (Γ ^ 4 * R) :=
                  mul_le_mul_of_nonneg_left hΓ4 (by positivity)
              _ = _ := by ring
          calc Cs * (r / 8 * Γ * Real.exp (-(21 / 4) * R)) =
                Cs * (r / 8 * Γ) * Real.exp (-(21 / 4) * R) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h3 hE0.le
  | fiber m hm =>
      simp only [AdditiveALateralLinearization.entry, neighborEntryFactor]
      have hθ0 : 0 < θ := neighborFiberFraction_pos _
      have hθ1 : θ ≤ 1 / 4 := neighborFiberFraction_le _
      have hr₀ : 0 < θ * r := mul_pos hθ0 hr0
      have hrr : θ * r < r := by nlinarith
      have hsum : ∀ u : ℂ, ‖u‖ < r → HasSum
          (fun k => (L.coefficient upper q R ((q : ℂ), (w : ℂ), a) k -
            L.coefficient upper q R' ((q : ℂ), (w : ℂ), a) k) * u ^ k)
          (L.transform upper q R ((q : ℂ), (w : ℂ), a) u -
            L.transform upper q R' ((q : ℂ), (w : ℂ), a) u) := by
        intro u hu
        have h1 := L.converges upper q R _ u hq hR hx hu
        have h2 := L.converges upper q R' _ u hq (by linarith) hx' hu
        simpa only [sub_mul] using h1.sub h2
      have hc := norm_coeff_le_of_hasSum hr₀ hrr hsum (fun u hu => hT u hu) m
      calc _ ≤ (r + 11 * r ^ 2 * Cs) * Γ ^ 4 * R * Real.exp (-(21 / 4) * R) / (θ * r) ^ m := hc
        _ ≤ _ := by
          have hpow : 0 < (θ * r) ^ m := pow_pos hr₀ m
          rw [div_le_iff₀ hpow]
          have h1 : (r + 11 * r ^ 2 * Cs) ≤ (r + 11 * r ^ 2 * Cs) * (1 + Cs) := by
            nlinarith [mul_nonneg hr0.le hCs0, mul_nonneg (sq_nonneg r) hCs0,
              mul_nonneg (mul_nonneg (sq_nonneg r) hCs0) hCs0]
          have e : (r + 11 * r ^ 2 * Cs) * (1 + Cs) * (1 / (θ * r) ^ m) * Γ ^ 4 * R *
              Real.exp (-(21 / 4) * R) * (θ * r) ^ m =
              (r + 11 * r ^ 2 * Cs) * (1 + Cs) * Γ ^ 4 * R * Real.exp (-(21 / 4) * R) := by
            field_simp
          rw [e]
          have hpos : 0 ≤ Γ ^ 4 * R * Real.exp (-(21 / 4) * R) := by
            have : 0 ≤ Γ := by linarith
            positivity
          calc (r + 11 * r ^ 2 * Cs) * Γ ^ 4 * R * Real.exp (-(21 / 4) * R) =
                (r + 11 * r ^ 2 * Cs) * (Γ ^ 4 * R * Real.exp (-(21 / 4) * R)) := by ring
            _ ≤ (r + 11 * r ^ 2 * Cs) * (1 + Cs) * (Γ ^ 4 * R * Real.exp (-(21 / 4) * R)) :=
                mul_le_mul_of_nonneg_right h1 hpos
            _ = _ := by ring

/-- Neighboring outer anchors give exponentially close actual entries on
rooms that are small fixed fractions of the lateral rooms.
Source: `06-additive.tex:696–726`. -/
theorem neighbor_comparisons : ∃ c : AdditiveARoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (F : AdditiveAFormalSeries S),
      F.profileRadius ≤ c (additiveARoomData S) * L.profileRadius →
      F.parameterRadius ≤ c (additiveARoomData S) * L.parameterRadius →
      F.fiberRadius ≤ c (additiveARoomData S) * L.stateRadius →
      NeighborComparisons L F := by
  refine ⟨fun D => min (1 / 2) (neighborFiberFraction D / 2),
    fun D => lt_min (by norm_num) (by have := neighborFiberFraction_pos D; positivity), ?_⟩
  intro S L F hρ hη hr
  set θ := neighborFiberFraction (additiveARoomData S) with hθ
  set r := L.stateRadius with hrdef
  set Cs := neighborCs S with hCs
  set C := neighborC S with hC
  set W := profileWeightSum S.slow with hW
  set Kfix := (r + 11 * r ^ 2 * Cs) * (1 + Cs) with hKfix
  have hθ0 : 0 < θ := neighborFiberFraction_pos _
  have hr0 : 0 < r := L.stateRadius_positive
  have hCs0 : 0 ≤ Cs := neighborCs_nonneg S
  have hC0 : 0 ≤ C := neighborC_nonneg S
  have hW0 : 0 ≤ W := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hKfix0 : 0 ≤ Kfix := by positivity
  have hcm1 : min (1 / 2) (θ / 2) ≤ 1 / 2 := min_le_left _ _
  have hcm2 : min (1 / 2) (θ / 2) ≤ θ / 2 := min_le_right _ _
  have hρ2 : F.profileRadius ≤ L.profileRadius / 2 := by
    have := L.profileRadius_positive; nlinarith
  have hη2 : F.parameterRadius ≤ L.parameterRadius / 2 := by
    have := L.parameterRadius_positive; nlinarith
  have hfib : F.fiberRadius ≤ θ * r / 2 := by nlinarith
  have hbox : ∀ R' : ℝ, ∀ z ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      F.profileRadius F.parameterRadius R',
      z ∈ radialProfileBox S.slow (complexify S.parameterCenter) (L.profileRadius / 2)
        (L.parameterRadius / 2) R' :=
    fun R' z hz => ⟨lt_of_lt_of_le hz.1 hρ2, lt_of_lt_of_le hz.2 hη2⟩
  have hentry_an : ∀ (e : AdditiveASlowEntry) (upper : Bool) (q R₀ : ℝ),
      L.geometry.threshold < q → 4 * q < R₀ →
      AnalyticOnNhd ℂ (fun x => L.entry e upper q R₀ x)
        (additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R₀) := by
    intro e upper q R₀ hq hR₀
    cases e with
    | graph => exact L.graph_analytic upper q R₀ hq hR₀
    | fiber m hm => exact L.coefficient_analytic upper q R₀ m hq hR₀
    | slope => exact (slope_entry_analytic L hq hR₀).1
  -- the jet estimate for one entry, before absorbing the losses
  have hjet : ∀ (e : AdditiveASlowEntry) (D' : ℕ) (upper : Bool) (q R R' w : ℝ)
      (z : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
      (word : List (Fin (S.slow.count + 1 + S.ordinaryDimension))),
      L.geometry.threshold < q → 4 * q < R → R ≤ R' → R' ≤ 2 * R → w ∈ Icc q R →
      word.length ≤ D' →
      z ∈ radialProfileBox S.slow (complexify S.parameterCenter) F.profileRadius
        F.parameterRadius R' →
      ‖complexProfileJet word (fun a =>
          L.entry e upper q R ((q : ℂ), (w : ℂ), a) -
            L.entry e upper q R' ((q : ℂ), (w : ℂ), a)) z‖ ≤
        neighborEntryFactor (θ * r) e * (Kfix * ((8 * R) ^ (2 * C) * Real.exp (8 * C)) ^ 4 * R *
          Real.exp (-(21 / 4) * R) *
          ((1 + 4 * D' * 2 ^ W / min L.profileRadius L.parameterRadius) ^ D' *
            R ^ (W * D'))) := by
    intro e D' upper q R R' w z word hq hR hRR hR2 hw hword hz
    have hR1 : 1 ≤ R := by have := lt_trans L.geometry.threshold_large hq; linarith
    have hR' : 4 * q < R' := by linarith
    have hιan : AnalyticOnNhd ℂ
        (fun a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) => ((q : ℂ), (w : ℂ), a))
        (radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
          L.parameterRadius R') :=
      analyticOnNhd_const.prod (analyticOnNhd_const.prod analyticOnNhd_id)
    have hmapR : MapsTo
        (fun a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) => ((q : ℂ), (w : ℂ), a))
        (radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
          L.parameterRadius R')
        (additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R) :=
      fun a ha => (neighbor_point_mem L hq hR hRR hw ha).1
    have hmapR' : MapsTo
        (fun a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) => ((q : ℂ), (w : ℂ), a))
        (radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
          L.parameterRadius R')
        (additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R') :=
      fun a ha => (neighbor_point_mem L hq hR hRR hw ha).2.1
    have hφan := ((hentry_an e upper q R hq hR).comp hιan hmapR).sub
      ((hentry_an e upper q R' hq hR').comp hιan hmapR')
    have h := jet_le_of_box_bound S L.profileRadius_positive L.parameterRadius_positive hR1 hRR
      hR2 hφan (fun y hy => neighbor_entry_bound L e hq hR hRR hw hy) (hbox R' z hz) word hword
    calc _ ≤ _ := h
      _ = _ := by simp only [neighborLoss]; ring
  have hmin : 0 < min L.profileRadius L.parameterRadius :=
    lt_min L.profileRadius_positive L.parameterRadius_positive
  have hA : ∀ D' : ℕ, 0 ≤ 1 + 4 * (D' : ℝ) * 2 ^ W / min L.profileRadius L.parameterRadius :=
    fun D' => add_nonneg zero_le_one (div_nonneg (by positivity) hmin.le)
  have hθr : 0 < θ * r := mul_pos hθ0 hr0
  have hfac : ∀ e : AdditiveASlowEntry, 0 ≤ neighborEntryFactor (θ * r) e := by
    intro e
    cases e with
    | graph => simp [neighborEntryFactor]
    | fiber m hm => exact div_nonneg zero_le_one (pow_nonneg hθr.le _)
    | slope => simp [neighborEntryFactor]
  refine ⟨fun e D' => ?_, fun D' => ?_⟩
  · obtain ⟨K, hK, hKb⟩ := neighbor_bound_absorb C W (neighborEntryFactor (θ * r) e * Kfix)
      (1 + 4 * D' * 2 ^ W / min L.profileRadius L.parameterRadius) D' hC0 hW0
      (mul_nonneg (hfac e) hKfix0) (hA D')
    refine ⟨K, 21 / 8, hK, by norm_num, ?_⟩
    intro upper q R R' w z word hq hR hRR hR2 hw hword hz
    have hR1 : 1 ≤ R := by have := lt_trans L.geometry.threshold_large hq; linarith
    calc _ ≤ _ := hjet e D' upper q R R' w z word hq hR hRR hR2 hw hword hz
      _ = neighborEntryFactor (θ * r) e * Kfix * ((8 * R) ^ (2 * C) * Real.exp (8 * C)) ^ 4 *
            R * Real.exp (-(21 / 4) * R) *
            ((1 + 4 * D' * 2 ^ W / min L.profileRadius L.parameterRadius) ^ D' *
              R ^ (W * D')) := by ring
      _ ≤ K * Real.exp (-(21 / 8) * R) := hKb R hR1
  · obtain ⟨K, hK, hKb⟩ := neighbor_bound_absorb C W Kfix
      (1 + 4 * D' * 2 ^ W / min L.profileRadius L.parameterRadius) D' hC0 hW0 hKfix0 (hA D')
    have hx0 : 0 ≤ F.fiberRadius / (θ * r) := div_nonneg F.fiberRadius_positive.le hθr.le
    have hx : F.fiberRadius / (θ * r) ≤ 1 / 2 := by rw [div_le_iff₀ hθr]; linarith
    obtain ⟨hsum, htsum⟩ := geometric_tail_le hK.le hx0 hx
    have e : (fun m : ℕ => K / (θ * r) ^ (m + 2) * F.fiberRadius ^ (m + 2)) =
        fun m => K * (F.fiberRadius / (θ * r)) ^ (m + 2) := by
      funext m; rw [div_pow]; ring
    refine ⟨K, 21 / 8, fun m => K / (θ * r) ^ (m + 2), hK, by norm_num,
      fun m => div_nonneg hK.le (pow_nonneg hθr.le _), ?_, ?_, ?_⟩
    · rw [e]; exact hsum
    · rw [e]; exact htsum
    · intro upper q R R' w z word m hq hR hRR hR2 hw hword hz
      have hR1 : 1 ≤ R := by have := lt_trans L.geometry.threshold_large hq; linarith
      have h := hjet (.fiber (m + 2) (by omega)) D' upper q R R' w z word hq hR hRR hR2 hw
        hword hz
      have hf : neighborEntryFactor (θ * r) (.fiber (m + 2) (by omega)) =
          1 / (θ * r) ^ (m + 2) := rfl
      rw [hf] at h
      calc _ ≤ _ := h
        _ ≤ 1 / (θ * r) ^ (m + 2) * (K * Real.exp (-(21 / 8) * R)) :=
            mul_le_mul_of_nonneg_left (hKb R hR1) (div_nonneg zero_le_one (pow_nonneg hθr.le _))
        _ = K / (θ * r) ^ (m + 2) * Real.exp (-(21 / 8) * R) := by ring

end Hilbert16.AdditiveA
