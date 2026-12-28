import Hilbert16.AdditiveA.FormalLateral
import Hilbert16.AdditiveA.LateralEngine
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.Pending.GevreyAbsorb
import Hilbert16.AdditiveA.Pending.JetWeightBound
import Hilbert16.AdditiveA.Pending.PartialAnalytic
import Hilbert16.AdditiveA.Pending.PartialAnchor
import Hilbert16.AdditiveA.Pending.PolygonArc
import Hilbert16.AdditiveA.Pending.WeightAbsorb
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Entry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAWorkingPoint
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Weighted Gevrey estimates of the lateral entries in the amplitudes

From bounds and optimal truncation errors of one lateral entry at padded
points, and exponentially small differences of neighboring anchors beyond a
multiple `A` of `max (|w|, q)`, the weighted amplitude jets at working points
are bounded by `|w|` to the radial weight of the word, and the jets of the
truncation errors by `K ^ (J+1) J! |w| ^ (weight - J)`, with constants that are
explicit in `A` and in the size of the padded bounds.
Source: `06-additive.tex:562–726`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The padding of the cores used for the amplitude jets. -/
def jetPadding {S : AdditiveASpec} (L : AdditiveALateralLinearization S) : ℝ :=
  min (L.geometry.padding / 2) (1 / 2)

/-- The Cauchy factor of the core polydiscs for words of length at most `D`. -/
def jetCauchyFactor {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (D : ℕ) : ℝ :=
  (max 1 (D / min (1 / 8 * L.profileRadius / 2) (1 / 8 * L.parameterRadius / 2))) ^ D

theorem jetCauchyFactor_pos {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (D : ℕ) :
    0 < jetCauchyFactor L D :=
  pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) D

/-- Lower bound for the lateral variable on the polygon, from the obstacle. -/
theorem working_norm_lower {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R ρ η : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    {x : AdditiveLateralPoint S} (hx : additiveAWorkingPoint L ρ η upper q R x) :
    L.geometry.obstacle * q / 2 ≤ ‖x.2.1‖ :=
  (polygon_arc_facts L.geometry upper (lt_trans L.geometry.threshold_large hq) hR).1 _ hx.2.1

theorem obstacle_le_one (G : AdditiveLateralGeometry) : G.obstacle ≤ 1 := by
  have h1 := G.obstacle_small
  have h2 := G.tilt_small
  linarith

set_option maxHeartbeats 8000000 in
/-- Weighted jets of truncation errors from padded errors and neighboring
anchors, with explicit dependence on the anchor multiple `A`, the size `β` of
the padded errors and the neighbor constant `Kn`.
Source: `06-additive.tex:562–726`. -/
theorem lateral_remainder_engine {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {ρ η : ℝ} (hρ : 0 < ρ) (hρε : ρ ≤ L.profileRadius / 16) (hη : 0 < η)
    (hηε : η ≤ L.parameterRadius / 16) (N κ : ℝ) (hN : 0 ≤ N) (hκ : 1 / 8 ≤ κ) (D : ℕ)
    (Kc cc : ℝ) (hKc : 0 < Kc) (hcc : 0 < cc) :
    ∃ Cn K₀ c : ℝ, 0 < Cn ∧ 0 < K₀ ∧ 0 < c ∧ ∀ (e : AdditiveASlowEntry) (A Kn β : ℝ),
      16 ≤ A → 0 ≤ Kn → 0 ≤ β →
      (∀ (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) (J : ℕ),
        L.geometry.threshold < q → 4 * q < R → x ∈ lateralCore L (1 / 8) (jetPadding L) upper q R →
        1 ≤ J → (J : ℝ) ≤ cc * ‖x.2.1‖ →
        ‖L.entry e upper q R x - additiveASlowPartial L (formalCoeffs S) e J upper q R x‖ ≤
          β * (Kc ^ (J + 1) * (J.factorial : ℝ) * ‖x.2.1‖ ^ (-(J : ℝ)))) →
      (∀ (upper : Bool) (q R₁ R₂ : ℝ) (z w : ℂ)
        (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)),
        L.geometry.threshold < q → 4 * q < R₁ → A * max ‖w‖ q ≤ R₁ → R₁ ≤ R₂ →
        z ∈ L.geometry.innerRoom upper q R₁ →
        w ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
          L.geometry.tilt q R₁ upper →
        a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
          L.parameterRadius R₂ →
        ‖L.entry e upper q R₂ (z, w, a) - L.entry e upper q R₁ (z, w, a)‖ ≤
          Kn * R₁ ^ N * Real.exp (-κ * R₁)) →
      ∀ (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S)
        (word : List (Fin (S.slow.count + 1 + S.ordinaryDimension))) (J : ℕ),
        L.geometry.threshold < q → 4 * q < R → word.length ≤ D → 1 ≤ J →
        (J : ℝ) ≤ c * ‖x.2.1‖ → additiveAWorkingPoint L ρ η upper q R x →
        ‖complexProfileJet word (fun a => L.entry e upper q R (x.1, x.2.1, a) -
            additiveASlowPartial L (formalCoeffs S) e J upper q R (x.1, x.2.1, a)) x.2.2‖ ≤
          (β * jetCauchyFactor L D * A ^ (profileWeightSum S.slow * D) +
              Cn * Kn * Real.exp (-(κ / 4) * A)) *
            (2 / L.geometry.obstacle) ^ (profileWeightSum S.slow * D) *
            (K₀ ^ (J + 1) * (J.factorial : ℝ) *
              Real.rpow ‖x.2.1‖ ((radialJetWeight S.slow word : ℝ) - (J : ℝ))) := by
  classical
  have hε0 : (0 : ℝ) < 1 / 8 := by norm_num
  obtain ⟨C, hC, heng⟩ := anchored_jet_bound L hε0 le_rfl hρ (by linarith) hη (by linarith)
    N κ hN hκ D
  obtain ⟨ca, Ka, hca, hKa, habs⟩ := exp_le_gevrey_of_le (b := 4 * κ) (by linarith)
  refine ⟨C, max Kc Ka, min cc ca, hC, lt_max_of_lt_left hKc, lt_min hcc hca, ?_⟩
  intro e A Kn β hA hKn hβ hcore hneigh upper q R x word J hq hR hD hJ hJc hx
  set G := L.geometry with hG
  set o := G.obstacle with ho
  have ho0 : 0 < o := G.obstacle_positive
  have ho1 : o ≤ 1 := obstacle_le_one G
  set W := profileWeightSum S.slow with hWdef
  have hW0 : 0 ≤ W := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hq1 : 1 < q := lt_trans G.threshold_large hq
  have hq0 : 0 < q := by linarith
  set w := x.2.1 with hwdef
  set mx := max ‖w‖ q with hmx
  have hwlow := working_norm_lower L hq hR hx
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hwlow
  have hmxq : q ≤ mx := le_max_right _ _
  have hmxw : ‖w‖ ≤ mx := le_max_left _ _
  have hwt := radialJetWeight_bounds S.slow word
  set wt : ℝ := (radialJetWeight S.slow word : ℝ) with hwtdef
  have hwtW : wt ≤ W * D := hwt.2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hD) hW0)
  obtain ⟨hwa1, hwa2⟩ := weight_absorb ho0 ho1 hq1.le hwlow hwt.1 hwtW
  set Bc : ℝ := β * (Kc ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ))) with hBc
  have hBc0 : 0 ≤ Bc := by
    have : 0 ≤ ‖w‖ ^ (-(J : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    positivity
  have hAmx : 16 * q ≤ A * mx := by nlinarith
  have hRt4 : 4 * q < min R (A * mx) := lt_min hR (by linarith)
  have hmain := heng e (fun upper q R x => additiveASlowPartial L (formalCoeffs S) e J upper q R x)
    upper q R x A Bc Kn word hq hR hx hD hA hBc0 hKn
    (fun R₁ R₂ h1 h2 h3 hz hw a => slowPartial_anchor L (formalCoeffs S) e J hq h1 h2 hz hw)
    (fun R₁ h1 h2 hz hw => slowPartial_analytic L hε0 le_rfl hq h1 hz hw e J)
    (fun a ha => hcore upper q _ _ J hq hRt4 ha hJ (le_trans hJc
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))))
    (fun R₁ R₂ h1 h2 h3 h4 hz hw a ha => hneigh upper q R₁ R₂ x.1 x.2.1 a hq h1 h2 h3 hz hw ha)
  refine hmain.trans ?_
  -- the core part
  have hJw : ‖w‖ ^ (-(J : ℝ)) * ‖w‖ ^ wt = ‖w‖ ^ (wt - (J : ℝ)) := by
    rw [← Real.rpow_add hw0]; ring_nf
  have hAwt : (A * mx) ^ wt ≤ A ^ (W * D) * ((2 / o) ^ (W * D) * ‖w‖ ^ wt) := by
    rw [Real.mul_rpow (by linarith) (by linarith)]
    refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith) hwtW) hwa1
      (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  have hK0J : Kc ^ (J + 1) ≤ (max Kc Ka) ^ (J + 1) :=
    pow_le_pow_left₀ hKc.le (le_max_left _ _) _
  have hKaJ : Ka ^ (J + 1) ≤ (max Kc Ka) ^ (J + 1) :=
    pow_le_pow_left₀ (by linarith) (le_max_right _ _) _
  have hX0 : 0 < jetCauchyFactor L D := jetCauchyFactor_pos L D
  have hfact : (0 : ℝ) ≤ (J.factorial : ℝ) := Nat.cast_nonneg _
  have hpow : 0 ≤ ‖w‖ ^ (wt - (J : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  have hcore' : Bc * jetCauchyFactor L D * (A * mx) ^ wt ≤
      β * jetCauchyFactor L D * A ^ (W * D) * (2 / o) ^ (W * D) *
        ((max Kc Ka) ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (wt - (J : ℝ))) := by
    have h0 : 0 ≤ ‖w‖ ^ (-(J : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    calc Bc * jetCauchyFactor L D * (A * mx) ^ wt
        ≤ Bc * jetCauchyFactor L D * (A ^ (W * D) * ((2 / o) ^ (W * D) * ‖w‖ ^ wt)) :=
          mul_le_mul_of_nonneg_left hAwt (by positivity)
      _ = β * jetCauchyFactor L D * A ^ (W * D) * (2 / o) ^ (W * D) *
            (Kc ^ (J + 1) * (J.factorial : ℝ) * (‖w‖ ^ (-(J : ℝ)) * ‖w‖ ^ wt)) := by
          rw [hBc]; ring
      _ ≤ _ := by
          rw [hJw]
          have : 0 ≤ β * jetCauchyFactor L D * A ^ (W * D) * (2 / o) ^ (W * D) := by
            have : 0 ≤ A ^ (W * D) := Real.rpow_nonneg (by linarith) _
            have : 0 ≤ (2 / o) ^ (W * D) := Real.rpow_nonneg (by positivity) _
            positivity
          gcongr
  -- the chain part
  have hchain' : C * Kn * Real.exp (-(κ / 2) * (A * mx)) ≤
      C * Kn * Real.exp (-(κ / 4) * A) * (2 / o) ^ (W * D) *
        ((max Kc Ka) ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (wt - (J : ℝ))) := by
    have hsplit : Real.exp (-(κ / 2) * (A * mx)) ≤
        Real.exp (-(κ / 4) * A) * Real.exp (-(4 * κ * ‖w‖)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : 1 ≤ mx := by linarith
      have hκ0 : 0 ≤ κ / 4 := by linarith
      have hκA : 0 ≤ κ / 4 * A := by positivity
      have e1 : κ / 4 * A * 1 ≤ κ / 4 * A * mx := mul_le_mul_of_nonneg_left h1 hκA
      have e2 : κ / 4 * 16 * mx ≤ κ / 4 * A * mx :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hκ0) (by linarith)
      have e3 : κ / 4 * 16 * ‖w‖ ≤ κ / 4 * 16 * mx :=
        mul_le_mul_of_nonneg_left hmxw (by positivity)
      nlinarith
    have hg := habs ‖w‖ J hw0 hJ (le_trans hJc
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)))
    have hgv : Real.exp (-(4 * κ * ‖w‖)) ≤
        (2 / o) ^ (W * D) * ((max Kc Ka) ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (wt - (J : ℝ))) := by
      have h0 : 0 ≤ ‖w‖ ^ (-(J : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
      calc Real.exp (-(4 * κ * ‖w‖)) ≤ Ka ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ)) := hg
        _ ≤ Ka ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ)) *
              ((2 / o) ^ (W * D) * ‖w‖ ^ wt) := le_mul_of_one_le_right (by positivity) hwa2
        _ = (2 / o) ^ (W * D) * (Ka ^ (J + 1) * (J.factorial : ℝ) *
              (‖w‖ ^ (-(J : ℝ)) * ‖w‖ ^ wt)) := by ring
        _ ≤ _ := by
            rw [hJw]
            have : 0 ≤ (2 / o) ^ (W * D) := Real.rpow_nonneg (by positivity) _
            gcongr
    calc C * Kn * Real.exp (-(κ / 2) * (A * mx))
        ≤ C * Kn * (Real.exp (-(κ / 4) * A) * Real.exp (-(4 * κ * ‖w‖))) :=
          mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ ≤ C * Kn * (Real.exp (-(κ / 4) * A) * ((2 / o) ^ (W * D) * ((max Kc Ka) ^ (J + 1) *
            (J.factorial : ℝ) * ‖w‖ ^ (wt - (J : ℝ))))) := by
          gcongr
      _ = _ := by ring
  have hsum := add_le_add hcore' hchain'
  refine hsum.trans (le_of_eq ?_)
  rw [show Real.rpow ‖w‖ (wt - (J : ℝ)) = ‖w‖ ^ (wt - (J : ℝ)) from rfl]
  ring

set_option maxHeartbeats 8000000 in
/-- Weighted jets of an actual lateral entry from a bound at padded points and
neighboring anchors. Source: `06-additive.tex:562–726`. -/
theorem lateral_bound_engine {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {ρ η : ℝ} (hρ : 0 < ρ) (hρε : ρ ≤ L.profileRadius / 16) (hη : 0 < η)
    (hηε : η ≤ L.parameterRadius / 16) (N κ : ℝ) (hN : 0 ≤ N) (hκ : 1 / 8 ≤ κ) (D : ℕ) :
    ∃ Cn : ℝ, 0 < Cn ∧ ∀ (e : AdditiveASlowEntry) (A Kn B₀ : ℝ),
      16 ≤ A → 0 ≤ Kn → 0 ≤ B₀ →
      (∀ (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S),
        L.geometry.threshold < q → 4 * q < R → x ∈ lateralCore L (1 / 8) (jetPadding L) upper q R →
        ‖L.entry e upper q R x‖ ≤ B₀) →
      (∀ (upper : Bool) (q R₁ R₂ : ℝ) (z w : ℂ)
        (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)),
        L.geometry.threshold < q → 4 * q < R₁ → A * max ‖w‖ q ≤ R₁ → R₁ ≤ R₂ →
        z ∈ L.geometry.innerRoom upper q R₁ →
        w ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
          L.geometry.tilt q R₁ upper →
        a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
          L.parameterRadius R₂ →
        ‖L.entry e upper q R₂ (z, w, a) - L.entry e upper q R₁ (z, w, a)‖ ≤
          Kn * R₁ ^ N * Real.exp (-κ * R₁)) →
      ∀ (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S)
        (word : List (Fin (S.slow.count + 1 + S.ordinaryDimension))),
        L.geometry.threshold < q → 4 * q < R → word.length ≤ D →
        additiveAWorkingPoint L ρ η upper q R x →
        ‖complexProfileJet word (fun a => L.entry e upper q R (x.1, x.2.1, a)) x.2.2‖ ≤
          (B₀ * jetCauchyFactor L D * A ^ (profileWeightSum S.slow * D) + Cn * Kn) *
            (2 / L.geometry.obstacle) ^ (profileWeightSum S.slow * D) *
            Real.rpow ‖x.2.1‖ (radialJetWeight S.slow word : ℝ) := by
  classical
  have hε0 : (0 : ℝ) < 1 / 8 := by norm_num
  obtain ⟨C, hC, heng⟩ := anchored_jet_bound L hε0 le_rfl hρ (by linarith) hη (by linarith)
    N κ hN hκ D
  refine ⟨C, hC, ?_⟩
  intro e A Kn B₀ hA hKn hB₀ hcore hneigh upper q R x word hq hR hD hx
  set G := L.geometry with hG
  set o := G.obstacle with ho
  have ho0 : 0 < o := G.obstacle_positive
  have ho1 : o ≤ 1 := obstacle_le_one G
  set W := profileWeightSum S.slow with hWdef
  have hW0 : 0 ≤ W := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hq1 : 1 < q := lt_trans G.threshold_large hq
  have hq0 : 0 < q := by linarith
  set w := x.2.1 with hwdef
  set mx := max ‖w‖ q with hmx
  have hwlow := working_norm_lower L hq hR hx
  have hmxq : q ≤ mx := le_max_right _ _
  have hwt := radialJetWeight_bounds S.slow word
  set wt : ℝ := (radialJetWeight S.slow word : ℝ) with hwtdef
  have hwtW : wt ≤ W * D := hwt.2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hD) hW0)
  obtain ⟨hwa1, hwa2⟩ := weight_absorb ho0 ho1 hq1.le hwlow hwt.1 hwtW
  have hAmx : 16 * q ≤ A * mx := by nlinarith
  have hRt4 : 4 * q < min R (A * mx) := lt_min hR (by linarith)
  have hmain := heng e (fun _ _ _ _ => 0) upper q R x A B₀ Kn word hq hR hx hD hA hB₀ hKn
    (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => analyticOnNhd_const)
    (fun a ha => by simpa using hcore upper q _ _ hq hRt4 ha)
    (fun R₁ R₂ h1 h2 h3 h4 hz hw a ha => hneigh upper q R₁ R₂ x.1 x.2.1 a hq h1 h2 h3 hz hw ha)
  simp only [sub_zero] at hmain
  refine hmain.trans ?_
  have hX0 : 0 < jetCauchyFactor L D := jetCauchyFactor_pos L D
  have hAwt : (A * mx) ^ wt ≤ A ^ (W * D) * ((2 / o) ^ (W * D) * ‖w‖ ^ wt) := by
    rw [Real.mul_rpow (by linarith) (by linarith)]
    refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith) hwtW) hwa1
      (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  have hexp1 : Real.exp (-(κ / 2) * (A * mx)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : B₀ * jetCauchyFactor L D * (A * mx) ^ wt ≤
      B₀ * jetCauchyFactor L D * A ^ (W * D) * ((2 / o) ^ (W * D) * ‖w‖ ^ wt) := by
    calc B₀ * jetCauchyFactor L D * (A * mx) ^ wt
        ≤ B₀ * jetCauchyFactor L D * (A ^ (W * D) * ((2 / o) ^ (W * D) * ‖w‖ ^ wt)) :=
          mul_le_mul_of_nonneg_left hAwt (by positivity)
      _ = _ := by ring
  have h2 : C * Kn * Real.exp (-(κ / 2) * (A * mx)) ≤ C * Kn * ((2 / o) ^ (W * D) * ‖w‖ ^ wt) := by
    calc C * Kn * Real.exp (-(κ / 2) * (A * mx)) ≤ C * Kn * 1 :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hwa2 (by positivity)
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [show Real.rpow ‖w‖ wt = ‖w‖ ^ wt from rfl]
  ring

end Hilbert16.AdditiveA
