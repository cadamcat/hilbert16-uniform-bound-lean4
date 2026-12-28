import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalGraphGevrey
import Hilbert16.AdditiveA.FormalLateral
import Hilbert16.AdditiveA.FormalParts
import Hilbert16.AdditiveA.FormalSlopeGevrey
import Hilbert16.AdditiveA.LateralFiberCoefficients
import Hilbert16.AdditiveA.LateralGraphRemainder
import Hilbert16.AdditiveA.LateralJets
import Hilbert16.AdditiveA.LateralSlopeRemainder
import Hilbert16.AdditiveA.NeighborCore
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.NeighborEntries
import Hilbert16.AdditiveA.Pending.FiberMajorantSummable
import Hilbert16.AdditiveA.Pending.FormalGraphOrder
import Hilbert16.AdditiveA.Pending.FormalSeriesOfRadii
import Hilbert16.AdditiveA.Pending.LateralFormalRoom
import Hilbert16.AdditiveA.Pending.NeighborField
import Hilbert16.AdditiveA.Pending.SchwarzOrder
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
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
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The formal slow series of the damped additive model and its lateral errors

The formal coefficients in powers of `h = 1 / w` solve the triangular
recursions obtained from the graph equation, the fiber recursion and the
state slope, with the slow derivative acting as the weighted Euler operator
of the profiles. On nested reservoirs of profile, state and spatial room,
fixed before the slow order, Cauchy estimates give Gevrey bounds; the
optimal truncations are then compared with the actual lateral entries by the
zero-data inverses on monotone graphs, with weighted positive-profile
derivatives and fixed ordinary derivatives.
Source: `06-additive.tex:416–694`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

set_option maxHeartbeats 16000000 in
/-- The formal series on rooms below a sixteenth of the lateral rooms gives the
weighted Gevrey bounds and errors of the actual lateral entries.
Source: `06-additive.tex:560–726`. -/
theorem lateral_estimates_of_formal {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (F : AdditiveAFormalSeries S) (hρ : F.profileRadius ≤ L.profileRadius / 16)
    (hη : F.parameterRadius ≤ L.parameterRadius / 16) (hr : F.fiberRadius ≤ L.stateRadius / 16)
    (hcoef : F.coefficient = formalCoeffs S) : LateralEstimates L F := by
  classical
  unfold LateralEstimates
  rw [hcoef]
  set ρ := F.profileRadius with hρdef
  set η := F.parameterRadius with hηdef
  set rF := F.fiberRadius with hrFdef
  have hρ0 : 0 < ρ := F.profileRadius_positive
  have hη0 : 0 < η := F.parameterRadius_positive
  have hrF0 : 0 < rF := F.fiberRadius_positive
  set G := L.geometry with hG
  set C := neighborC S with hC
  have hC0 : 0 ≤ C := neighborC_nonneg S
  set o := G.obstacle with ho
  have ho0 : 0 < o := G.obstacle_positive
  set W := profileWeightSum S.slow with hWdef
  have hW0 : 0 ≤ W := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  set r := L.stateRadius with hrdef
  have hr0 : 0 < r := L.stateRadius_positive
  have hrS : r < S.stateRadius / 4 := L.stateRadius_small
  have hp0 : 0 < jetPadding L := lt_min (by linarith [G.padding_positive]) (by norm_num)
  have hp : jetPadding L ≤ 1 / 2 := min_le_right _ _
  obtain ⟨Kg, hKg, hng⟩ := neighbor_graph_entry L
  obtain ⟨Ks, hKs, hns⟩ := neighbor_slope_entry L
  obtain ⟨Kf, hKf, hnf⟩ := neighbor_fiber_entry L
  have hcoredom : ∀ (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S),
      G.threshold < q → 4 * q < R → x ∈ lateralCore L (1 / 8) (jetPadding L) upper q R →
      x ∈ additiveAParameterDomain G S L.profileRadius L.parameterRadius upper q R :=
    fun upper q R x hq hR hx => (lateral_formal_room L (by norm_num) (by norm_num) hq hR hx.1
      (Set.mem_union_left _ (Set.mem_union_left _ hx.2.1)) hx.2.2.2).1
  have hfA : ∀ m : ℕ, 16 ≤ fiberAnchorFactor L m := fun m => by
    have := fiberAnchorFactor_ge L m
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hWD : ∀ D : ℕ, 0 ≤ W * D := fun D => mul_nonneg hW0 (Nat.cast_nonneg D)
  refine ⟨?_, ?_, ?_⟩
  · -- weighted bounds
    intro entry D
    have generic : ∀ (e : AdditiveASlowEntry) (A Kn N κ B₀ : ℝ), 16 ≤ A → 0 ≤ Kn → 0 ≤ N →
        1 / 8 ≤ κ → 0 ≤ B₀ →
        (∀ (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S),
          G.threshold < q → 4 * q < R → x ∈ lateralCore L (1 / 8) (jetPadding L) upper q R →
          ‖L.entry e upper q R x‖ ≤ B₀) →
        (∀ (upper : Bool) (q R₁ R₂ : ℝ) (z w : ℂ)
          (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)),
          G.threshold < q → 4 * q < R₁ → A * max ‖w‖ q ≤ R₁ → R₁ ≤ R₂ →
          z ∈ G.innerRoom upper q R₁ →
          w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R₁ upper →
          a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
            L.parameterRadius R₂ →
          ‖L.entry e upper q R₂ (z, w, a) - L.entry e upper q R₁ (z, w, a)‖ ≤
            Kn * R₁ ^ N * Real.exp (-κ * R₁)) →
        ∃ K : ℝ, 0 < K ∧ ∀ (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S)
          (word : List (Fin (S.slow.count + 1 + S.ordinaryDimension))),
          G.threshold < q → 4 * q < R → word.length ≤ D →
          additiveAWorkingPoint L ρ η upper q R x →
          ‖complexProfileJet word (fun z => L.entry e upper q R (x.1, x.2.1, z)) x.2.2‖ ≤
            K * Real.rpow ‖x.2.1‖ (radialJetWeight S.slow word : ℝ) := by
      intro e A Kn N κ B₀ hA hKn hN hκ hB₀ hcore hneigh
      obtain ⟨Cn, hCn, hb⟩ := lateral_bound_engine L hρ0 hρ hη0 hη N κ hN hκ D
      have hX := jetCauchyFactor_pos L D
      have hAW : 0 ≤ A ^ (W * D) := Real.rpow_nonneg (by linarith) _
      have hoW : 0 ≤ (2 / o) ^ (W * D) := Real.rpow_nonneg (by positivity) _
      refine ⟨(B₀ * jetCauchyFactor L D * A ^ (W * D) + Cn * Kn) * (2 / o) ^ (W * D) + 1,
        by positivity, ?_⟩
      intro upper q R x word hq hR hD hx
      refine (hb e A Kn B₀ hA hKn hB₀ hcore hneigh upper q R x word hq hR hD hx).trans ?_
      have : 0 ≤ Real.rpow ‖x.2.1‖ (radialJetWeight S.slow word : ℝ) :=
        Real.rpow_nonneg (norm_nonneg _) _
      exact mul_le_mul_of_nonneg_right (by linarith) this
    cases entry with
    | graph =>
        exact generic .graph 16 Kg (2 * C) (9 / 2) (r / 16) le_rfl hKg (by positivity)
          (by norm_num) (by positivity)
          (fun upper q R x hq hR hx => L.graph_small upper q R x hq hR (hcoredom upper q R x hq hR hx))
          (fun upper q R₁ R₂ z w a hq h1 h2 h3 hz hw ha => hng upper q R₁ R₂ z w a hq h1 h2 h3 hz hw ha)
    | slope =>
        exact generic .slope 16 Ks (2 * C) (9 / 2) (2 * S.field.bound / S.stateRadius) le_rfl hKs
          (by positivity) (by norm_num)
          (div_nonneg (by linarith [S.field.bound_positive]) S.stateRadius_positive.le)
          (fun upper q R x hq hR hx => by
            have hd := hcoredom upper q R x hq hR hx
            have hv := L.graph_small upper q R x hq hR hd
            exact (neighbor_field_estimates L hq hR hd).2.2 _ (by linarith))
          (fun upper q R₁ R₂ z w a hq h1 h2 h3 hz hw ha => hns upper q R₁ R₂ z w a hq h1 h2 h3 hz hw ha)
    | fiber m hm =>
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
        exact generic (.fiber (m' + 2) hm) (fiberAnchorFactor L (m' + 2)) Kf (8 * C + 1) 5
          (L.majorant (m' + 2)) (hfA _) hKf (by positivity) (by norm_num)
          (L.majorant_nonnegative _)
          (fun upper q R x hq hR hx =>
            L.majorizes upper q R x (m' + 2) hq hR (hcoredom upper q R x hq hR hx) (by omega))
          (fun upper q R₁ R₂ z w a hq h1 h2 h3 hz hw ha =>
            hnf (m' + 2) upper q R₁ R₂ z w a hq h1 h2 h3 hz hw ha)
  · -- truncation errors
    intro entry D
    have generic : ∀ (e : AdditiveASlowEntry) (A Kn N κ β Kc cc : ℝ), 16 ≤ A → 0 ≤ Kn → 0 ≤ N →
        1 / 8 ≤ κ → 0 ≤ β → 0 < Kc → 0 < cc →
        (∀ (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) (J : ℕ),
          G.threshold < q → 4 * q < R → x ∈ lateralCore L (1 / 8) (jetPadding L) upper q R →
          1 ≤ J → (J : ℝ) ≤ cc * ‖x.2.1‖ →
          ‖L.entry e upper q R x - additiveASlowPartial L (formalCoeffs S) e J upper q R x‖ ≤
            β * (Kc ^ (J + 1) * (J.factorial : ℝ) * ‖x.2.1‖ ^ (-(J : ℝ)))) →
        (∀ (upper : Bool) (q R₁ R₂ : ℝ) (z w : ℂ)
          (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)),
          G.threshold < q → 4 * q < R₁ → A * max ‖w‖ q ≤ R₁ → R₁ ≤ R₂ →
          z ∈ G.innerRoom upper q R₁ →
          w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R₁ upper →
          a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
            L.parameterRadius R₂ →
          ‖L.entry e upper q R₂ (z, w, a) - L.entry e upper q R₁ (z, w, a)‖ ≤
            Kn * R₁ ^ N * Real.exp (-κ * R₁)) →
        ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S)
          (word : List (Fin (S.slow.count + 1 + S.ordinaryDimension))) (J : ℕ),
          G.threshold < q → 4 * q < R → word.length ≤ D → 1 ≤ J → (J : ℝ) ≤ c * ‖x.2.1‖ →
          additiveAWorkingPoint L ρ η upper q R x →
          ‖complexProfileJet word (fun z => L.entry e upper q R (x.1, x.2.1, z) -
              additiveASlowPartial L (formalCoeffs S) e J upper q R (x.1, x.2.1, z)) x.2.2‖ ≤
            K ^ (J + 1) * (J.factorial : ℝ) *
              Real.rpow ‖x.2.1‖ ((radialJetWeight S.slow word : ℝ) - (J : ℝ)) := by
      intro e A Kn N κ β Kc cc hA hKn hN hκ hβ hKc hcc hcore hneigh
      obtain ⟨Cn, K₀, c, hCn, hK₀, hc, hb⟩ :=
        lateral_remainder_engine L hρ0 hρ hη0 hη N κ hN hκ D Kc cc hKc hcc
      set Q := max 1 ((β * jetCauchyFactor L D * A ^ (W * D) + Cn * Kn * Real.exp (-(κ / 4) * A)) *
        (2 / o) ^ (W * D)) with hQ
      have hQ1 : 1 ≤ Q := le_max_left _ _
      refine ⟨Q * K₀, c, by positivity, hc, ?_⟩
      intro upper q R x word J hq hR hD hJ hJc hx
      refine (hb e A Kn β hA hKn hβ hcore hneigh upper q R x word J hq hR hD hJ hJc hx).trans ?_
      have hpos : 0 ≤ K₀ ^ (J + 1) * (J.factorial : ℝ) *
          Real.rpow ‖x.2.1‖ ((radialJetWeight S.slow word : ℝ) - (J : ℝ)) := by
        have : 0 ≤ Real.rpow ‖x.2.1‖ ((radialJetWeight S.slow word : ℝ) - (J : ℝ)) :=
          Real.rpow_nonneg (norm_nonneg _) _
        positivity
      calc (β * jetCauchyFactor L D * A ^ (W * D) + Cn * Kn * Real.exp (-(κ / 4) * A)) *
            (2 / o) ^ (W * D) * (K₀ ^ (J + 1) * (J.factorial : ℝ) *
              Real.rpow ‖x.2.1‖ ((radialJetWeight S.slow word : ℝ) - (J : ℝ)))
          ≤ Q ^ (J + 1) * (K₀ ^ (J + 1) * (J.factorial : ℝ) *
              Real.rpow ‖x.2.1‖ ((radialJetWeight S.slow word : ℝ) - (J : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ hpos
            exact (le_max_right _ _).trans (le_self_pow₀ hQ1 (Nat.succ_ne_zero J))
        _ = _ := by rw [mul_pow]; ring
    cases entry with
    | graph =>
        obtain ⟨Kc, cc, hKc, hcc, hrem⟩ := lateral_graph_remainder L (ε := 1 / 8) (p := jetPadding L)
          (by norm_num) (by norm_num) hp0 hp
        exact generic .graph 16 Kg (2 * C) (9 / 2) 1 Kc cc le_rfl hKg (by positivity) (by norm_num)
          zero_le_one hKc hcc
          (fun upper q R x J hq hR hx hJ hJc => by
            rw [one_mul]; exact hrem upper q R x J hq hR hx hJ hJc)
          (fun upper q R₁ R₂ z w a hq h1 h2 h3 hz hw ha => hng upper q R₁ R₂ z w a hq h1 h2 h3 hz hw ha)
    | slope =>
        obtain ⟨Kc, cc, hKc, hcc, hrem⟩ := lateral_slope_remainder L (ε := 1 / 8) (p := jetPadding L)
          (by norm_num) (by norm_num) hp0 hp
        exact generic .slope 16 Ks (2 * C) (9 / 2) 1 Kc cc le_rfl hKs (by positivity) (by norm_num)
          zero_le_one hKc hcc
          (fun upper q R x J hq hR hx hJ hJc => by
            rw [one_mul]; exact hrem upper q R x J hq hR hx hJ hJc)
          (fun upper q R₁ R₂ z w a hq h1 h2 h3 hz hw ha => hns upper q R₁ R₂ z w a hq h1 h2 h3 hz hw ha)
    | fiber m hm =>
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
        obtain ⟨Kc, cc, hKc, hcc, hrem⟩ := lateral_fiber_coefficient_remainder L (ε := 1 / 8)
          (p := jetPadding L) (by norm_num) le_rfl hp0 hp
        exact generic (.fiber (m' + 2) hm) (fiberAnchorFactor L (m' + 2)) Kf (8 * C + 1) 5
          (r / 8 / (r / 8) ^ (m' + 2)) Kc cc (hfA _) hKf (by positivity) (by norm_num)
          (by positivity) hKc hcc
          (fun upper q R x J hq hR hx hJ hJc => hrem upper q R x J m' hq hR hx hJ hJc)
          (fun upper q R₁ R₂ z w a hq h1 h2 h3 hz hw ha =>
            hnf (m' + 2) upper q R₁ R₂ z w a hq h1 h2 h3 hz hw ha)
  · -- fiber errors, uniformly in the degree
    intro D
    obtain ⟨Kc, cc, hKc, hcc, hrem⟩ := lateral_fiber_coefficient_remainder L (ε := 1 / 8)
      (p := jetPadding L) (by norm_num) le_rfl hp0 hp
    obtain ⟨Cn, K₀, c, hCn, hK₀, hc, hb⟩ :=
      lateral_remainder_engine L hρ0 hρ hη0 hη (8 * C + 1) 5 (by positivity) (by norm_num) D Kc cc
        hKc hcc
    set Lθ := max 0 (-Real.log (neighborFiberFraction (additiveARoomData S) * r)) with hLθ
    set Λ := 12 + 8 * C + 12 * C / o + Lθ + max 0 (Real.log r) with hΛ
    have hA : ∀ m : ℕ, fiberAnchorFactor L (m + 2) = 4 * ((m : ℝ) + 6) * Λ := by
      intro m; unfold fiberAnchorFactor; push_cast; ring
    have hΛ12 : 12 + max 0 (Real.log r) ≤ Λ := by
      have : 0 ≤ 12 * C / o := by positivity
      have : 0 ≤ Lθ := le_max_left _ _
      linarith
    set X := jetCauchyFactor L D with hX
    have hX0 : 0 < X := jetCauchyFactor_pos L D
    set s : ℕ → ℝ := fun m => X * (r / 8 / (r / 8) ^ (m + 2)) * (4 * ((m : ℝ) + 6) * Λ) ^ (W * D) +
      Cn * Kf * Real.exp (-(5 / 4) * (4 * ((m : ℝ) + 6) * Λ)) with hsdef
    have hs0 : ∀ m, 0 ≤ s m := by
      intro m
      have : 0 ≤ (4 * ((m : ℝ) + 6) * Λ) ^ (W * D) := Real.rpow_nonneg (by positivity) _
      simp only [hsdef]
      positivity
    have hsum : Summable (fun m => s m * rF ^ (m + 2)) := by
      have h := fiber_majorant_summable (c₁ := X) (c₂ := Cn * Kf) (r := rF) (r₁ := r / 8)
        (rL := r) (Λ := Λ) (WD := W * D) hX0.le (by positivity) hrF0 (by linarith) (by linarith)
        hΛ12 (hWD D)
      convert h using 2 with m
    set Stot := ∑' m, s m * rF ^ (m + 2) with hStot
    have hStot0 : 0 ≤ Stot := tsum_nonneg (fun m => mul_nonneg (hs0 m) (pow_nonneg hrF0.le _))
    have hoW : 0 ≤ (2 / o) ^ (W * D) := Real.rpow_nonneg (by positivity) _
    set Q := max 1 ((2 / o) ^ (W * D) * Stot) with hQ
    have hQ1 : 1 ≤ Q := le_max_left _ _
    refine ⟨K₀ * Q, c, fun J m => s m * (2 / o) ^ (W * D) * (K₀ ^ (J + 1) * (J.factorial : ℝ)),
      by positivity, hc, fun J m => by have := hs0 m; positivity, ?_, ?_, ?_⟩
    · intro J
      convert hsum.mul_right ((2 / o) ^ (W * D) * (K₀ ^ (J + 1) * (J.factorial : ℝ))) using 1
      funext m; ring
    · intro J
      have heq : (∑' m, s m * (2 / o) ^ (W * D) * (K₀ ^ (J + 1) * (J.factorial : ℝ)) *
          rF ^ (m + 2)) = Stot * ((2 / o) ^ (W * D) * (K₀ ^ (J + 1) * (J.factorial : ℝ))) := by
        rw [hStot, ← tsum_mul_right]
        congr 1; funext m; ring
      rw [heq]
      calc Stot * ((2 / o) ^ (W * D) * (K₀ ^ (J + 1) * (J.factorial : ℝ)))
          = ((2 / o) ^ (W * D) * Stot) * (K₀ ^ (J + 1) * (J.factorial : ℝ)) := by ring
        _ ≤ Q ^ (J + 1) * (K₀ ^ (J + 1) * (J.factorial : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (le_max_right _ _).trans (le_self_pow₀ hQ1 (Nat.succ_ne_zero J))
        _ = (K₀ * Q) ^ (J + 1) * (J.factorial : ℝ) := by rw [mul_pow]; ring
    · intro upper q R x word J m hq hR hD hJ hJc hx
      have h := hb (.fiber (m + 2) (by omega)) (fiberAnchorFactor L (m + 2)) Kf
        (r / 8 / (r / 8) ^ (m + 2)) (hfA _) hKf (by positivity)
        (fun upper q R x J hq hR hx hJ hJc => hrem upper q R x J m hq hR hx hJ hJc)
        (fun upper q R₁ R₂ z w a hq h1 h2 h3 hz hw ha =>
          hnf (m + 2) upper q R₁ R₂ z w a hq h1 h2 h3 hz hw ha)
        upper q R x word J hq hR hD hJ hJc hx
      refine h.trans (le_of_eq ?_)
      rw [hA m]
      simp only [hsdef]
      ring

/-- For an actual lateral linearization, the formal slow series on rooms that
are small fixed fractions of the lateral rooms exists, with weighted Gevrey
errors of the actual lateral entries on padded interiors. The fraction
depends only on the room data.
Source: `06-additive.tex:416–694`. -/
theorem exists_formal_series_estimates : ∃ c : AdditiveARoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (ρ η r : ℝ),
      0 < ρ → ρ ≤ c (additiveARoomData S) * L.profileRadius →
      0 < η → η ≤ c (additiveARoomData S) * L.parameterRadius →
      0 < r → r ≤ c (additiveARoomData S) * L.stateRadius →
      ∃ F : AdditiveAFormalSeries S, F.profileRadius = ρ ∧ F.parameterRadius = η ∧
        F.fiberRadius = r ∧ LateralEstimates L F := by
  refine ⟨fun _ => 1 / 128, fun _ => by norm_num, ?_⟩
  intro S L ρ η r hρ hρc hη hηc hr hrc
  have hρL := L.profileRadius_small
  have hηL := L.parameterRadius_small
  have hrL := L.stateRadius_small
  have hρL0 := L.profileRadius_positive
  have hηL0 := L.parameterRadius_positive
  have hrL0 := L.stateRadius_positive
  have hmin : min S.profileRadius (1 / 4) ≤ min S.profileRadius (1 / 2) :=
    min_le_min le_rfl (by norm_num)
  obtain ⟨F, hFρ, hFη, hFr, hFc⟩ := exists_formal_series_of_radii S hρ (by linarith) hη
    (by linarith) hr (by linarith)
  refine ⟨F, hFρ, hFη, hFr, lateral_estimates_of_formal L F ?_ ?_ ?_ hFc⟩
  · rw [hFρ]; linarith
  · rw [hFη]; linarith
  · rw [hFr]; linarith

end Hilbert16.AdditiveA
