import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveB.ComparisonDefs
import Hilbert16.AdditiveB.FormalParts
import Hilbert16.AdditiveB.Pending.AnchorComparison
import Hilbert16.AdditiveB.Pending.RadialBoxJets
import Hilbert16.AdditiveB.Pending.ResidualEntryAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Entry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Neighbouring anchors of the actual residual coefficients from the anchor comparison -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Fix `kind r d D`; take `c M` from `residual_anchor_comparison T kind r`.
Targets: for `w ∈ [q, R]` the point `(w : ℂ)` lies in the low region of `R`
(`T.geometry.radial_room`, height `0`, `w ≤ R < factor R`) with depth `≥ (factor - 1) R ≥ 7 R`,
and `(q : ℂ) ∈ innerRoom upper q R` (`radial_room` at `q`, modulus `q`).
Let `ρ₁ := T.profileRadius`, `η₁ := min T.parameterRadius (T.stateRadius / 8)`. For `a` in the slow
box `radialProfileBox S.slow (additiveBSlowCenter S) ρ₁ η₁ R'`, the point
`additiveBSlowPoint S q w a` has profile/ordinary part in the box of `(T.profileRadius,
T.parameterRadius, R')` and state within `T.stateRadius / 8` of the center; its state disk of
radius `T.stateRadius / 8` stays within `T.stateRadius / 4`. Hence the difference
`φ a := coef_kind^R − coef_kind^{R'}` at `r.index ν` is bounded by `M ν exp (-(c · 7 R))` on the
slow box together with that state disk; by Cauchy in the state slot
(`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`-type bound, radius
`T.stateRadius / 8`) the `d`-th state derivative, which is the entry difference, is bounded by
`d! (8 / T.stateRadius) ^ d M ν exp (-(7 c R))` on the slow box. It is analytic there
(`residual_entry_analytic` at both anchors composed with the linear map `additiveBSlowPoint`).
`jet_le_of_radial_box_bound` with `(ρ₁, η₁)` (`R ≥ 1`, `R ≤ R' ≤ 2 R`) bounds the jets at `z`
in the half box, which contains the box of `(ρ, o)` (`ρ ≤ ρ₁ / 16`, `o ≤ η₁ / 2`), by that bound
times `A ^ D R ^ (W D)`; finally `R ^ (W D) exp (-(7 c R)) ≤ C_D exp (-(c R))`. Put
`M' ν := C M ν` (summable on `f ≤ T.fastRadius / 2`: compare with `(T.fastRadius / 2) ^ |ν|`),
`K := 1 + Σ' ν, M' ν f ^ |ν|`, `c' := c`. -/
/-- Neighbouring anchors on rooms that are a sixteenth of the transformation's profile and
ordinary rooms and half its fast radius. Source: `06-additive.tex:696–726`. -/
private lemma residual_neighbor_polygon_subset (G : AdditiveLateralGeometry)
    {upper : Bool} {q R R' : ℝ} (hRR : R ≤ R') :
    additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ⊆
      additivePolygon G.factor G.slope G.obstacle G.tilt q R' upper := by
  intro w hw
  rcases hw with ⟨hleft, hright, hslope, hobstacle⟩
  refine ⟨?_, ?_, ?_, hobstacle⟩
  · have hfac : 0 < G.factor := by linarith [G.factor_large]
    nlinarith [mul_le_mul_of_nonneg_left hRR hfac.le]
  · have hfac : 0 < G.factor := by linarith [G.factor_large]
    nlinarith [mul_le_mul_of_nonneg_left hRR hfac.le]
  · have hfac : 0 < G.factor := by linarith [G.factor_large]
    have hslope0 : 0 ≤ G.slope := by linarith [G.slope_large]
    have hwidth : G.factor * R - |w.re| ≤ G.factor * R' - |w.re| := by
      nlinarith [mul_le_mul_of_nonneg_left hRR hfac.le]
    have hscaled := mul_le_mul_of_nonneg_left hwidth hslope0
    linarith

private lemma residual_neighbor_innerRoom_subset (G : AdditiveLateralGeometry)
    {upper : Bool} {q R R' : ℝ} (hRR : R ≤ R') :
    G.innerRoom upper q R ⊆ G.innerRoom upper q R' := by
  intro z hz
  rcases hz with ⟨hzPoly, hzLo, hzHi⟩
  exact ⟨residual_neighbor_polygon_subset G hRR hzPoly, hzLo, hzHi⟩

private lemma residual_neighbor_box_anchor_subset (S : SlowProfileList) {p : ℕ}
    (center : ComplexSpace p) {ρ η R R' : ℝ} (hR : 0 < R) (hRR : R ≤ R') :
    radialProfileBox S center ρ η R' ⊆ radialProfileBox S center ρ η R := by
  intro a ha
  simp only [radialProfileBox, Set.mem_setOf_eq] at ha ⊢
  rcases ha with ⟨haProf, haPar⟩
  refine ⟨?_, haPar⟩
  apply lt_of_le_of_lt ?_ haProf
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  have hfac :
      ‖(if 0 < additiveSlowWeight S i then
        (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ ≤
      ‖(if 0 < additiveSlowWeight S i then
        (Real.rpow R' (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ := by
    by_cases hi : 0 < additiveSlowWeight S i
    · have hp : Real.rpow R (additiveSlowWeight S i : ℝ) ≤
          Real.rpow R' (additiveSlowWeight S i : ℝ) :=
        Real.rpow_le_rpow hR.le hRR (by exact_mod_cast hi.le)
      simpa [hi, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hR.le _),
        abs_of_nonneg (Real.rpow_nonneg (le_trans hR.le hRR) _)] using hp
    · simp [hi]
  calc
    ‖a (Fin.castAdd p i) *
        (if 0 < additiveSlowWeight S i then
          (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ =
        ‖a (Fin.castAdd p i)‖ *
          ‖(if 0 < additiveSlowWeight S i then
            (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ := norm_mul _ _
    _ ≤ ‖a (Fin.castAdd p i)‖ *
          ‖(if 0 < additiveSlowWeight S i then
            (Real.rpow R' (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ :=
      mul_le_mul_of_nonneg_left hfac (norm_nonneg _)
    _ = ‖a (Fin.castAdd p i) *
        (if 0 < additiveSlowWeight S i then
          (Real.rpow R' (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ := (norm_mul _ _).symm
    _ ≤ ‖fun j : Fin (S.count + 1) => a (Fin.castAdd p j) *
        (if 0 < additiveSlowWeight S j then
          (Real.rpow R' (additiveSlowWeight S j : ℝ) : ℂ) else 1)‖ :=
      norm_le_pi_norm
        (fun j : Fin (S.count + 1) => a (Fin.castAdd p j) *
          (if 0 < additiveSlowWeight S j then
            (Real.rpow R' (additiveSlowWeight S j : ℝ) : ℂ) else 1)) i

private lemma residual_neighbor_parameter_domains {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (upper : Bool) {q R R' : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) (hRR : R ≤ R')
    {z w : ℂ} {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz : z ∈ T.geometry.innerRoom upper q R)
    (hw : w ∈ residualLowRegion T.geometry upper q R)
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      T.profileRadius T.parameterRadius R') {u : ℂ}
    (hu : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius / 4) :
    ((z, w, a), u) ∈ additiveBParameterDomain T.geometry S T.profileRadius
        T.parameterRadius T.stateRadius upper q R ∧
      ((z, w, a), u) ∈ additiveBParameterDomain T.geometry S T.profileRadius
        T.parameterRadius T.stateRadius upper q R' := by
  have hqpos : 0 < q := by linarith [T.geometry.threshold_large]
  have hRpos : 0 < R := by linarith
  have hz' : z ∈ T.geometry.innerRoom upper q R' :=
    residual_neighbor_innerRoom_subset T.geometry hRR hz
  have hwR : w ∈ T.geometry.domain upper q R := by
    change w ∈ additiveExtendedPolygon T.geometry.factor T.geometry.slope
      T.geometry.obstacle T.geometry.tilt T.geometry.vertexRadius q R upper
    exact Or.inl (Or.inl hw.1)
  have hw' : w ∈ T.geometry.domain upper q R' := by
    change w ∈ additiveExtendedPolygon T.geometry.factor T.geometry.slope
      T.geometry.obstacle T.geometry.tilt T.geometry.vertexRadius q R' upper
    exact Or.inl (Or.inl (residual_neighbor_polygon_subset T.geometry hRR hw.1))
  have ha' : a ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      T.profileRadius T.parameterRadius R :=
    residual_neighbor_box_anchor_subset S.slow (complexify S.parameterCenter) hRpos hRR ha
  have hu' : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by
    exact hu.trans_le (by linarith [T.stateRadius_positive])
  exact ⟨⟨hz, hwR, ha', hu'⟩, ⟨hz', hw', ha, hu'⟩⟩

private lemma norm_additiveBSlowParameters_sub_center_le (S : AdditiveBSpec)
    (a : AdditiveBSlowArguments S) :
    ‖(fun i : Fin S.ordinaryDimension =>
        a (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))) -
      complexify S.parameterCenter‖ ≤
    ‖(fun i : Fin (1 + S.ordinaryDimension) =>
        a (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ?_
  intro i
  have hcomp := norm_le_pi_norm
    ((fun i : Fin (1 + S.ordinaryDimension) =>
      a (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S)
    (Fin.natAdd 1 i)
  simpa [additiveBSlowCenter, Pi.sub_apply] using hcomp

private lemma norm_additiveBSlowState_sub_center_le (S : AdditiveBSpec)
    (a : AdditiveBSlowArguments S) :
    ‖a (Fin.natAdd (S.slow.count + 1)
        (Fin.castAdd S.ordinaryDimension (0 : Fin 1)) : Fin (S.slow.count + 1 + (1 + S.ordinaryDimension))) -
      (S.stateCenter : ℂ)‖ ≤
    ‖(fun i : Fin (1 + S.ordinaryDimension) =>
        a (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ := by
  have hcomp := norm_le_pi_norm
    ((fun i : Fin (1 + S.ordinaryDimension) =>
      a (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S)
    (Fin.castAdd S.ordinaryDimension (0 : Fin 1))
  simpa [additiveBSlowCenter, Pi.sub_apply] using hcomp

private lemma residual_slowPoint_profile_coord (S : AdditiveBSpec) (q w : ℂ)
    (a : AdditiveBSlowArguments S) (i : Fin (S.slow.count + 1)) :
    (additiveBSlowPoint S q w a).1.2.2 (Fin.castAdd S.ordinaryDimension i) =
      a (Fin.castAdd (1 + S.ordinaryDimension) i) := by
  simp only [additiveBSlowPoint, Fin.append_left]

private lemma residual_slowPoint_parameter_coord (S : AdditiveBSpec) (q w : ℂ)
    (a : AdditiveBSlowArguments S) (i : Fin S.ordinaryDimension) :
    (additiveBSlowPoint S q w a).1.2.2 (Fin.natAdd (S.slow.count + 1) i) =
      a (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i)) := by
  simp only [additiveBSlowPoint, Fin.append_right]

private lemma residual_slowPoint_state_eq (S : AdditiveBSpec) (q w : ℂ)
    (a : AdditiveBSlowArguments S) :
    (additiveBSlowPoint S q w a).2 =
      a (Fin.natAdd (S.slow.count + 1)
        (Fin.castAdd S.ordinaryDimension (0 : Fin 1))) := rfl

private lemma residual_slowPoint_profile_fun (S : AdditiveBSpec) (q w : ℂ)
    (a : AdditiveBSlowArguments S) (R : ℝ) :
    (fun i : Fin (S.slow.count + 1) =>
      (additiveBSlowPoint S q w a).1.2.2 (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)) =
    (fun i : Fin (S.slow.count + 1) =>
      a (Fin.castAdd (1 + S.ordinaryDimension) i) *
        (if 0 < additiveSlowWeight S.slow i then
          (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)) := by
  funext i
  rw [residual_slowPoint_profile_coord]

private lemma residual_slowPoint_parameter_fun (S : AdditiveBSpec) (q w : ℂ)
    (a : AdditiveBSlowArguments S) :
    (fun i : Fin S.ordinaryDimension =>
      (additiveBSlowPoint S q w a).1.2.2 (Fin.natAdd (S.slow.count + 1) i)) =
    (fun i : Fin S.ordinaryDimension =>
      a (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))) := by
  funext i
  rw [residual_slowPoint_parameter_coord]

private lemma analyticOnNhd_additiveBSlowPoint (S : AdditiveBSpec) (q w : ℂ) :
    AnalyticOnNhd ℂ (fun a : AdditiveBSlowArguments S => additiveBSlowPoint S q w a)
      Set.univ := by
  have h_coord (j : Fin (S.slow.count + 1 + S.ordinaryDimension)) :
      AnalyticOnNhd ℂ (fun a : AdditiveBSlowArguments S =>
        Fin.append (fun i => a (Fin.castAdd (1 + S.ordinaryDimension) i))
          (fun i => a (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))) j) Set.univ := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [Fin.append_left]
      exact (ContinuousLinearMap.proj (R := ℂ)
        (Fin.castAdd (1 + S.ordinaryDimension) k) :
          AdditiveBSlowArguments S →L[ℂ] ℂ).analyticOnNhd Set.univ
    · simp only [Fin.append_right]
      exact (ContinuousLinearMap.proj (R := ℂ)
        (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 k)) :
          AdditiveBSlowArguments S →L[ℂ] ℂ).analyticOnNhd Set.univ
  have hpi := AnalyticOnNhd.pi h_coord
  let slowProfile : AdditiveBSlowArguments S →
      ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) := fun a =>
    Fin.append (fun i => a (Fin.castAdd (1 + S.ordinaryDimension) i))
      (fun i => a (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i)) )
  have h1 : AnalyticOnNhd ℂ (fun a : AdditiveBSlowArguments S =>
      (q, w, slowProfile a)) Set.univ := by
    simpa [slowProfile] using analyticOnNhd_const.prod (analyticOnNhd_const.prod hpi)
  have h2 : AnalyticOnNhd ℂ (fun a : AdditiveBSlowArguments S =>
      a (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension (0 : Fin 1))))
      Set.univ :=
    (ContinuousLinearMap.proj (R := ℂ)
      (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension (0 : Fin 1))) :
        AdditiveBSlowArguments S →L[ℂ] ℂ).analyticOnNhd Set.univ
  exact h1.prod h2

private lemma residual_slowPoint_domains {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (upper : Bool) {q R R' η : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) (hRR : R ≤ R')
    (hη : η ≤ min T.parameterRadius (T.stateRadius / 8))
    {w : ℂ} {a : AdditiveBSlowArguments S}
    (hz : (q : ℂ) ∈ T.geometry.innerRoom upper q R)
    (hw : w ∈ residualLowRegion T.geometry upper q R)
    (ha : a ∈ radialProfileBox S.slow (additiveBSlowCenter S)
      T.profileRadius η R') :
    additiveBSlowPoint S (q : ℂ) w a ∈
        additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
          T.stateRadius upper q R ∧
      additiveBSlowPoint S (q : ℂ) w a ∈
        additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
          T.stateRadius upper q R' := by
  have hqpos : 0 < q := by linarith [T.geometry.threshold_large]
  have hRpos : 0 < R := by linarith
  have haProf :
      ‖fun i : Fin (S.slow.count + 1) =>
        (additiveBSlowPoint S (q : ℂ) w a).1.2.2 (Fin.castAdd S.ordinaryDimension i) *
          (if 0 < additiveSlowWeight S.slow i then
            (Real.rpow R' (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ <
        T.profileRadius := by
    rw [residual_slowPoint_profile_fun]
    simpa [radialProfileBox] using ha.1
  have haParamSmall :
      ‖(fun i : Fin S.ordinaryDimension =>
          (additiveBSlowPoint S (q : ℂ) w a).1.2.2
            (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ < η := by
    rw [residual_slowPoint_parameter_fun]
    exact (norm_additiveBSlowParameters_sub_center_le S a).trans_lt ha.2
  have haStateSmall :
      ‖(additiveBSlowPoint S (q : ℂ) w a).2 - (S.stateCenter : ℂ)‖ < η := by
    rw [residual_slowPoint_state_eq]
    exact (norm_additiveBSlowState_sub_center_le S a).trans_lt ha.2
  have haParam :
      (additiveBSlowPoint S (q : ℂ) w a).1.2.2 ∈
        radialProfileBox S.slow (complexify S.parameterCenter)
          T.profileRadius T.parameterRadius R' := by
    change _ ∧ _
    exact ⟨haProf, lt_of_lt_of_le haParamSmall (hη.trans (min_le_left _ _))⟩
  have haParamR :
      (additiveBSlowPoint S (q : ℂ) w a).1.2.2 ∈
        radialProfileBox S.slow (complexify S.parameterCenter)
          T.profileRadius T.parameterRadius R :=
    residual_neighbor_box_anchor_subset S.slow (complexify S.parameterCenter) hRpos hRR haParam
  have haState :
      ‖(additiveBSlowPoint S (q : ℂ) w a).2 - (S.stateCenter : ℂ)‖ < T.stateRadius := by
    exact lt_of_lt_of_le haStateSmall ((hη.trans (min_le_right _ _)).trans
      (by linarith [T.stateRadius_positive]))
  have hwR : w ∈ T.geometry.domain upper q R := by
    change w ∈ additiveExtendedPolygon T.geometry.factor T.geometry.slope
      T.geometry.obstacle T.geometry.tilt T.geometry.vertexRadius q R upper
    exact Or.inl (Or.inl hw.1)
  have hwR' : w ∈ T.geometry.domain upper q R' := by
    change w ∈ additiveExtendedPolygon T.geometry.factor T.geometry.slope
      T.geometry.obstacle T.geometry.tilt T.geometry.vertexRadius q R' upper
    exact Or.inl (Or.inl (residual_neighbor_polygon_subset T.geometry hRR hw.1))
  exact ⟨⟨hz, hwR, haParamR, haState⟩,
    ⟨residual_neighbor_innerRoom_subset T.geometry hRR hz, hwR', haParam, haState⟩⟩

private lemma residual_entry_difference_state_cauchy {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (kind upper : Bool) (q R R' : ℝ)
    (μ : AdditiveFastIndex S) (d : ℕ) (z w : ℂ)
    (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (u : ℂ) (B : ℝ) (hq : T.geometry.threshold < q) (hR : 4 * q < R)
    (hRR : R ≤ R') (hz : z ∈ T.geometry.innerRoom upper q R)
    (hw : w ∈ residualLowRegion T.geometry upper q R)
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      T.profileRadius T.parameterRadius R')
    (hu : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius / 8)
    (hB : ∀ v : ℂ, ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius / 4 →
      ‖residualCoefficientOf T kind upper q R μ ((z, w, a), v) -
        residualCoefficientOf T kind upper q R' μ ((z, w, a), v)‖ ≤ B) :
    ‖T.entry ⟨kind, μ, d⟩ upper q R ((z, w, a), u) -
      T.entry ⟨kind, μ, d⟩ upper q R' ((z, w, a), u)‖ ≤
      (d.factorial : ℝ) * B / (T.stateRadius / 8) ^ d := by
  let r : ℝ := T.stateRadius / 8
  let f : ℂ → ℂ := fun v => residualCoefficientOf T kind upper q R μ ((z, w, a), v)
  let g : ℂ → ℂ := fun v => residualCoefficientOf T kind upper q R' μ ((z, w, a), v)
  let φ : ℂ → ℂ := fun v => f v - g v
  have hr : 0 < r := by
    dsimp [r]
    exact div_pos T.stateRadius_positive (by norm_num)
  have huCenter : ‖u - (S.stateCenter : ℂ)‖ < r := by
    simpa [r] using hu
  let rplus : ℝ := r + (r - ‖u - (S.stateCenter : ℂ)‖) / 2
  have hrplus : r < rplus := by
    dsimp [rplus]
    linarith
  have hrplusPos : 0 < rplus := lt_trans hr hrplus
  have hplusCenter : rplus + ‖u - (S.stateCenter : ℂ)‖ < 2 * r := by
    dsimp [rplus]
    linarith
  have huBall : u ∈ Metric.ball u r := by
    simp [Metric.mem_ball, dist_self, hr]
  have huPlusBall : u ∈ Metric.ball u rplus := by
    simp [Metric.mem_ball, dist_self, hrplusPos]
  have hclosedSubset : closure (Metric.ball u r) ⊆ Metric.ball u rplus := by
    rw [closure_ball u hr.ne']
    exact Metric.closedBall_subset_ball hrplus
  have hdomains (v : ℂ) (hv : v ∈ Metric.closedBall u rplus) :
      ((z, w, a), v) ∈ additiveBParameterDomain T.geometry S T.profileRadius
        T.parameterRadius T.stateRadius upper q R ∧
      ((z, w, a), v) ∈ additiveBParameterDomain T.geometry S T.profileRadius
        T.parameterRadius T.stateRadius upper q R' := by
    have hdist : ‖v - u‖ ≤ rplus := by
      have hv' := Metric.mem_closedBall.mp hv
      simpa [dist_eq_norm] using hv'
    have hvState : ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius / 4 := by
      calc
        ‖v - (S.stateCenter : ℂ)‖ = ‖(v - u) + (u - (S.stateCenter : ℂ))‖ := by
          congr 1 <;> abel
        _ ≤ ‖v - u‖ + ‖u - (S.stateCenter : ℂ)‖ := norm_add_le _ _
        _ ≤ rplus + ‖u - (S.stateCenter : ℂ)‖ :=
          add_le_add_left hdist _
        _ < 2 * r := hplusCenter
        _ = T.stateRadius / 4 := by dsimp [r]; ring
    exact residual_neighbor_parameter_domains T upper hq hR hRR hz hw ha hvState
  have hcoeffR : AnalyticOnNhd ℂ
      (fun x => residualCoefficientOf T kind upper q R μ x)
      (additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
        T.stateRadius upper q R) := by
    cases kind <;> simp [residualCoefficientOf] <;>
      first | exact T.transform_analytic upper q R μ hq hR
            | exact T.drift_analytic upper q R μ hq hR
  have hcoeffR' : AnalyticOnNhd ℂ
      (fun x => residualCoefficientOf T kind upper q R' μ x)
      (additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
        T.stateRadius upper q R') := by
    cases kind <;> simp [residualCoefficientOf] <;>
      first | exact T.transform_analytic upper q R' μ hq (lt_of_lt_of_le hR (by linarith [hRR]))
            | exact T.drift_analytic upper q R' μ hq (lt_of_lt_of_le hR (by linarith [hRR]))
  have hline : AnalyticOnNhd ℂ (fun v : ℂ => ((z, w, a), v))
      (Metric.ball u rplus) := by
    exact analyticOnNhd_const.prod analyticOnNhd_id
  have hf : AnalyticOnNhd ℂ f (Metric.ball u rplus) := by
    dsimp [f]
    apply hcoeffR.comp hline
    intro v hv
    exact (hdomains v (Metric.ball_subset_closedBall hv)).1
  have hg : AnalyticOnNhd ℂ g (Metric.ball u rplus) := by
    dsimp [g]
    apply hcoeffR'.comp hline
    intro v hv
    exact (hdomains v (Metric.ball_subset_closedBall hv)).2
  have hφ : AnalyticOnNhd ℂ φ (Metric.ball u rplus) := by
    dsimp [φ]
    exact hf.sub hg
  have hdiff : DiffContOnCl ℂ φ (Metric.ball u r) := by
    apply DifferentiableOn.diffContOnCl
    intro v hv
    exact (hφ v (hclosedSubset hv)).differentiableAt.differentiableWithinAt
  have hcircle : ∀ v ∈ Metric.sphere u r, ‖φ v‖ ≤ B := by
    intro v hv
    have hvstate : ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius / 4 := by
      have hdist : ‖v - u‖ = r := by
        have hs := Metric.mem_sphere.mp hv
        simpa [dist_eq_norm] using hs
      calc
        ‖v - (S.stateCenter : ℂ)‖ = ‖(v - u) + (u - (S.stateCenter : ℂ))‖ := by
          congr 1 <;> abel
        _ ≤ ‖v - u‖ + ‖u - (S.stateCenter : ℂ)‖ := norm_add_le _ _
        _ < r + T.stateRadius / 8 := add_lt_add_of_le_of_lt hdist.le hu
        _ = T.stateRadius / 4 := by dsimp [r]; ring
    simpa [φ] using hB v hvstate
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    d hr hdiff hcircle
  have hentry :
      T.entry ⟨kind, μ, d⟩ upper q R ((z, w, a), u) -
        T.entry ⟨kind, μ, d⟩ upper q R' ((z, w, a), u) = iteratedDeriv d φ u := by
    have hf_d : ContDiffAt ℂ d f u := (hf u huPlusBall).contDiffAt.of_le le_top
    have hg_d : ContDiffAt ℂ d g u := (hg u huPlusBall).contDiffAt.of_le le_top
    have hsub := iteratedDeriv_sub (n := d) hf_d hg_d
    have hφeq : φ = f - g := by
      funext v
      rfl
    calc
      T.entry ⟨kind, μ, d⟩ upper q R ((z, w, a), u) -
          T.entry ⟨kind, μ, d⟩ upper q R' ((z, w, a), u) =
          iteratedDeriv d f u - iteratedDeriv d g u := by
        simp [AdditiveBResidualTransformation.entry, f, g, residualCoefficientOf]
      _ = iteratedDeriv d (f - g) u := hsub.symm
      _ = iteratedDeriv d φ u := by rw [hφeq]
  rw [← hentry] at hcauchy
  simpa [r] using hcauchy

private theorem residual_exists_rpow_mul_exp_le (N κ : ℝ)
    (hN : 0 ≤ N) (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
      R ^ N * Real.exp (-(κ * R)) ≤ K * Real.exp (-(κ / 2 * R)) := by
  let g : ℝ → ℝ := fun x => x ^ N * Real.exp (-(κ / 2 * x))
  have hdecay : Filter.Tendsto g Filter.atTop (nhds 0) := by
    simpa [g] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero N (κ / 2) (by linarith))
  have hsmall : ∀ᶠ x : ℝ in Filter.atTop, g x < 1 := by
    filter_upwards [hdecay.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with x hx
    change g x < 1 at hx
    exact hx
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1 hsmall
  let X : ℝ := max X₀ 1
  let K : ℝ := max (X ^ N) 1
  have h1X : 1 ≤ X := le_max_right _ _
  have hX₀X : X₀ ≤ X := le_max_left _ _
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨K, hK, ?_⟩
  intro R hR
  have hgK : g R ≤ K := by
    by_cases hRX : R ≤ X
    · have hpow : R ^ N ≤ X ^ N := Real.rpow_le_rpow (by linarith) hRX hN
      have hexp : Real.exp (-(κ / 2 * R)) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        exact neg_nonpos.mpr (mul_nonneg (by linarith) (by linarith))
      have hpow0 : 0 ≤ X ^ N := Real.rpow_nonneg (by linarith) _
      calc
        g R = R ^ N * Real.exp (-(κ / 2 * R)) := rfl
        _ ≤ X ^ N * Real.exp (-(κ / 2 * R)) :=
          mul_le_mul_of_nonneg_right hpow (le_of_lt (Real.exp_pos _))
        _ ≤ X ^ N * 1 := mul_le_mul_of_nonneg_left hexp hpow0
        _ = X ^ N := by ring
        _ ≤ K := le_max_left _ _
    · have hXR : X ≤ R := le_of_not_ge hRX
      have htail : g R < 1 := hX₀ R (le_trans hX₀X hXR)
      exact htail.le.trans (le_max_right (X ^ N) (1 : ℝ))
  have hsplit : Real.exp (-(κ * R)) =
      Real.exp (-(κ / 2 * R)) * Real.exp (-(κ / 2 * R)) := by
    rw [← Real.exp_add]
    congr 1 <;> ring
  calc
    R ^ N * Real.exp (-(κ * R)) = g R * Real.exp (-(κ / 2 * R)) := by
      rw [hsplit]
      dsimp [g]
      ring
    _ ≤ K * Real.exp (-(κ / 2 * R)) :=
      mul_le_mul_of_nonneg_right hgK (le_of_lt (Real.exp_pos _))

set_option maxHeartbeats 800000 in
theorem residual_neighbor_of_anchor {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (ρ o f : ℝ) (hρ : 0 < ρ) (hρT : ρ ≤ T.profileRadius / 16) (ho : 0 < o)
    (hoT : o ≤ min T.parameterRadius T.stateRadius / 16) (hf : 0 < f)
    (hfT : f ≤ T.fastRadius / 2) :
    ResidualNeighborComparisons T ρ o f := by
  classical
  intro kind r d D
  obtain ⟨c₀, M, hc₀, hM, hMsum, hcompare⟩ := residual_anchor_comparison T kind r
  let η : ℝ := min T.parameterRadius (T.stateRadius / 8)
  let W : ℝ := Hilbert16.AdditiveA.profileWeightSum S.slow
  let Ajet : ℝ := 1 + 4 * D * 2 ^ W / min T.profileRadius η
  let Cstate : ℝ := (d.factorial : ℝ) / (T.stateRadius / 8) ^ d
  have hW : 0 ≤ W := by
    dsimp [W, Hilbert16.AdditiveA.profileWeightSum]
    positivity
  have hη : 0 < η := by
    dsimp [η]
    exact lt_min T.parameterRadius_positive
      (div_pos T.stateRadius_positive (by norm_num))
  have hηle : η ≤ min T.parameterRadius (T.stateRadius / 8) := le_rfl
  have hmin : 0 < min T.profileRadius η := lt_min T.profileRadius_positive hη
  have hAjet : 0 < Ajet := by
    dsimp [Ajet]
    positivity
  have hCstate : 0 < Cstate := by
    have hrad : 0 < T.stateRadius / 8 := div_pos T.stateRadius_positive (by norm_num)
    have hradpow : 0 < (T.stateRadius / 8) ^ d := pow_pos hrad _
    have hfact : 0 < (d.factorial : ℝ) := by positivity
    dsimp [Cstate]
    exact div_pos hfact hradpow
  have hP : 0 ≤ W * D := mul_nonneg hW (Nat.cast_nonneg _)
  obtain ⟨Cabs, hCabs, habsorb⟩ := residual_exists_rpow_mul_exp_le
    (W * D) (6 * c₀) hP (by positivity)
  let Ctotal : ℝ := Cstate * Ajet ^ D * Cabs
  let M' : (Fin r.dimension → ℕ) → ℝ := fun ν => Ctotal * M ν
  let K : ℝ := max 1 (Ctotal * ∑' ν, M ν *
    (T.fastRadius / 2) ^ additiveFastDegree ν)
  have hCtotal : 0 < Ctotal := by
    dsimp [Ctotal]
    positivity
  have hM' : ∀ ν, 0 ≤ M' ν := by
    intro ν
    dsimp [M']
    exact mul_nonneg hCtotal.le (hM ν)
  have hK : 0 < K := by
    dsimp [K]
    exact lt_of_lt_of_le one_pos (le_max_left _ _)
  have hfs : 0 ≤ f ∧ f ≤ T.fastRadius / 2 := ⟨hf.le, hfT⟩
  have hscaled : Summable (fun ν : Fin r.dimension → ℕ =>
      Ctotal * (M ν * (T.fastRadius / 2) ^ additiveFastDegree ν)) :=
    hMsum.mul_left Ctotal
  have hM'sum_term (ν : Fin r.dimension → ℕ) :
      M' ν * f ^ additiveFastDegree ν ≤
        Ctotal * (M ν * (T.fastRadius / 2) ^ additiveFastDegree ν) := by
    dsimp [M']
    have hpow : f ^ additiveFastDegree ν ≤
        (T.fastRadius / 2) ^ additiveFastDegree ν := pow_le_pow_left₀ hfs.1 hfs.2 _
    calc
      Ctotal * M ν * f ^ additiveFastDegree ν =
          Ctotal * (M ν * f ^ additiveFastDegree ν) := by ring
      _ ≤ Ctotal * (M ν * (T.fastRadius / 2) ^ additiveFastDegree ν) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow (hM ν)) hCtotal.le
  have hM'sum : Summable (fun ν : Fin r.dimension → ℕ =>
      M' ν * f ^ additiveFastDegree ν) := by
    apply hscaled.of_nonneg_of_le
    · intro ν
      exact mul_nonneg (hM' ν) (pow_nonneg hfs.1 _)
    · intro ν
      dsimp [M']
      exact hM'sum_term ν
  have hM'sum_le :
      (∑' ν : Fin r.dimension → ℕ, M' ν * f ^ additiveFastDegree ν) ≤
        Ctotal * (∑' ν : Fin r.dimension → ℕ,
          M ν * (T.fastRadius / 2) ^ additiveFastDegree ν) := by
    calc
      _ ≤ ∑' ν : Fin r.dimension → ℕ,
          Ctotal * (M ν * (T.fastRadius / 2) ^ additiveFastDegree ν) :=
        hM'sum.tsum_le_tsum hM'sum_term hscaled
      _ = Ctotal * (∑' ν : Fin r.dimension → ℕ,
          M ν * (T.fastRadius / 2) ^ additiveFastDegree ν) := by
        rw [tsum_mul_left]
  have htotal :
      (∑' ν : Fin r.dimension → ℕ, M' ν * f ^ additiveFastDegree ν) ≤ K := by
    exact hM'sum_le.trans (le_max_right _ _)
  refine ⟨K, c₀, M', hK, hc₀, hM', hM'sum, htotal, ?_⟩
  intro upper q R R' w z word ν hq hR hRR hR2 hw hword hz
  have hqpos : 0 < q := by linarith [T.geometry.threshold_large]
  have hqR : q ≤ R := by linarith
  have hqmem : q ∈ Icc q R := ⟨le_rfl, hqR⟩
  obtain ⟨hqpoly, _⟩ := T.geometry.radial_room upper q R q hq hR hqmem
  have hqnorm : ‖(q : ℂ)‖ = q := by
    rw [Complex.norm_real, Real.norm_of_nonneg hqpos.le]
  have hinner : (q : ℂ) ∈ T.geometry.innerRoom upper q R := by
    refine ⟨hqpoly, ?_, ?_⟩ <;> rw [hqnorm] <;> nlinarith
  obtain ⟨hwpoly, _⟩ := T.geometry.radial_room upper q R w hq hR hw
  have hwpos : 0 < w := lt_of_lt_of_le hqpos hw.1
  have hlow : (w : ℂ) ∈ residualLowRegion T.geometry upper q R := by
    change (w : ℂ) ∈ additivePolygon T.geometry.factor T.geometry.slope
        T.geometry.obstacle T.geometry.tilt q R upper ∧
      2 * |(w : ℂ).im| < T.geometry.factor * R - |(w : ℂ).re|
    refine ⟨hwpoly, ?_⟩
    rw [Complex.ofReal_im, abs_zero, mul_zero, Complex.ofReal_re, abs_of_pos hwpos]
    have hRpos : 0 < R := by linarith
    have hfacR : 8 * R < T.geometry.factor * R :=
      mul_lt_mul_of_pos_right T.geometry.factor_large hRpos
    nlinarith [hw.2, hfacR]
  have hdepth : 7 * R ≤ residualVertexDepth T.geometry R (w : ℂ) := by
    unfold residualVertexDepth
    rw [Complex.ofReal_re, abs_of_pos hwpos]
    have hRpos : 0 < R := by linarith
    have hfacR : 8 * R < T.geometry.factor * R :=
      mul_lt_mul_of_pos_right T.geometry.factor_large hRpos
    nlinarith [hw.2, hfacR]
  have hηlower : min T.parameterRadius T.stateRadius / 8 ≤ η := by
    have hfirst : min T.parameterRadius T.stateRadius / 8 ≤ T.parameterRadius := by
      have hmin := min_le_left T.parameterRadius T.stateRadius
      nlinarith [T.parameterRadius_positive]
    have hsecond : min T.parameterRadius T.stateRadius / 8 ≤ T.stateRadius / 8 :=
      div_le_div_of_nonneg_right (min_le_right T.parameterRadius T.stateRadius) (by norm_num)
    dsimp [η]
    exact le_min hfirst hsecond
  have hoη : o ≤ η := by
    calc
      o ≤ min T.parameterRadius T.stateRadius / 16 := hoT
      _ ≤ min T.parameterRadius T.stateRadius / 8 := by
        have hm : 0 ≤ min T.parameterRadius T.stateRadius :=
          (lt_min T.parameterRadius_positive T.stateRadius_positive).le
        nlinarith
      _ ≤ η := hηlower
  have hslowBox : z ∈ radialProfileBox S.slow (additiveBSlowCenter S)
      T.profileRadius η R' := by
    rcases hz with ⟨hzprof, hzpar⟩
    refine ⟨lt_of_lt_of_le hzprof (by linarith [hρT, T.profileRadius_positive]), ?_⟩
    exact lt_of_lt_of_le hzpar hoη
  have hjetBox : z ∈ radialProfileBox S.slow (additiveBSlowCenter S)
      (T.profileRadius / 2) (η / 2) R' := by
    rcases hz with ⟨hzprof, hzpar⟩
    refine ⟨lt_of_lt_of_le hzprof (by linarith [hρT, T.profileRadius_positive]), ?_⟩
    have hhalf : o ≤ η / 2 := by linarith [hoT, hηlower]
    exact lt_of_lt_of_le hzpar hhalf
  have hRone : 1 ≤ R := by linarith [T.geometry.threshold_large, hq]
  have hR'valid : 4 * q < R' := lt_of_lt_of_le hR hRR
  let φ : ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension)) → ℂ :=
    fun a => T.entry ⟨kind, r.index ν, d⟩ upper q R
        (additiveBSlowPoint S (q : ℂ) (w : ℂ) a) -
      T.entry ⟨kind, r.index ν, d⟩ upper q R'
        (additiveBSlowPoint S (q : ℂ) (w : ℂ) a)
  have hφanalytic : AnalyticOnNhd ℂ φ
      (radialProfileBox S.slow (additiveBSlowCenter S) T.profileRadius η R') := by
    have hmap : AnalyticOnNhd ℂ
        (fun a : AdditiveBSlowArguments S => additiveBSlowPoint S (q : ℂ) (w : ℂ) a)
        (radialProfileBox S.slow (additiveBSlowCenter S) T.profileRadius η R') :=
      (analyticOnNhd_additiveBSlowPoint S (q : ℂ) (w : ℂ)).mono (Set.subset_univ _)
    have hentryR := residual_entry_analytic T ⟨kind, r.index ν, d⟩ upper q R hq hR
    have hentryR' := residual_entry_analytic T ⟨kind, r.index ν, d⟩ upper q R' hq hR'valid
    have hcompR : AnalyticOnNhd ℂ
        (fun a : AdditiveBSlowArguments S =>
          T.entry ⟨kind, r.index ν, d⟩ upper q R
            (additiveBSlowPoint S (q : ℂ) (w : ℂ) a))
        (radialProfileBox S.slow (additiveBSlowCenter S) T.profileRadius η R') := by
      apply AnalyticOnNhd.comp hentryR hmap
      intro a ha
      exact (residual_slowPoint_domains T upper hq hR hRR hηle hinner hlow ha).1
    have hcompR' : AnalyticOnNhd ℂ
        (fun a : AdditiveBSlowArguments S =>
          T.entry ⟨kind, r.index ν, d⟩ upper q R'
            (additiveBSlowPoint S (q : ℂ) (w : ℂ) a))
        (radialProfileBox S.slow (additiveBSlowCenter S) T.profileRadius η R') := by
      apply AnalyticOnNhd.comp hentryR' hmap
      intro a ha
      exact (residual_slowPoint_domains T upper hq hR hRR hηle hinner hlow ha).2
    dsimp [φ]
    exact hcompR.sub hcompR'
  have hφbound : ∀ a ∈ radialProfileBox S.slow (additiveBSlowCenter S)
      T.profileRadius η R', ‖φ a‖ ≤
        Cstate * M ν * Real.exp (-(7 * c₀ * R)) := by
    intro a ha
    have hdomains := residual_slowPoint_domains T upper hq hR hRR hηle hinner hlow ha
    have hstate8 :
        ‖(additiveBSlowPoint S (q : ℂ) (w : ℂ) a).2 - (S.stateCenter : ℂ)‖ <
          T.stateRadius / 8 := by
      rw [residual_slowPoint_state_eq]
      exact lt_of_lt_of_le
        ((norm_additiveBSlowState_sub_center_le S a).trans_lt ha.2)
        (hηle.trans (min_le_right T.parameterRadius (T.stateRadius / 8)))
    have hparam :
        (additiveBSlowPoint S (q : ℂ) (w : ℂ) a).1.2.2 ∈
          radialProfileBox S.slow (complexify S.parameterCenter)
            T.profileRadius T.parameterRadius R' := by
      change _ ∧ _
      constructor
      · rw [residual_slowPoint_profile_fun]
        simpa [radialProfileBox] using ha.1
      · rw [residual_slowPoint_parameter_fun]
        exact lt_of_lt_of_le
          ((norm_additiveBSlowParameters_sub_center_le S a).trans_lt ha.2)
          (hηle.trans (min_le_left T.parameterRadius (T.stateRadius / 8)))
    have hcoef : ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius / 4 →
        ‖residualCoefficientOf T kind upper q R (r.index ν)
            ((q, (w : ℂ), (additiveBSlowPoint S (q : ℂ) (w : ℂ) a).1.2.2), u) -
          residualCoefficientOf T kind upper q R' (r.index ν)
            ((q, (w : ℂ), (additiveBSlowPoint S (q : ℂ) (w : ℂ) a).1.2.2), u)‖ ≤
          M ν * Real.exp (-(c₀ * residualVertexDepth T.geometry R (w : ℂ))) := by
      intro u hu
      exact hcompare upper q R R' hq hR hRR (q : ℂ) hinner (w : ℂ) hlow
        (additiveBSlowPoint S (q : ℂ) (w : ℂ) a).1.2.2 hparam u hu ν
    have hcauchy := residual_entry_difference_state_cauchy T kind upper q R R'
      (r.index ν) d (q : ℂ) (w : ℂ)
      (additiveBSlowPoint S (q : ℂ) (w : ℂ) a).1.2.2
      (additiveBSlowPoint S (q : ℂ) (w : ℂ) a).2
      (M ν * Real.exp (-(c₀ * residualVertexDepth T.geometry R (w : ℂ))))
      hq hR hRR hinner hlow hparam hstate8 hcoef
    have hexp : Real.exp (-(c₀ * residualVertexDepth T.geometry R (w : ℂ))) ≤
        Real.exp (-(c₀ * (7 * R))) :=
      Real.exp_le_exp.mpr (by nlinarith [hdepth, hc₀])
    have hconst : 0 ≤ Cstate * M ν := mul_nonneg hCstate.le (hM ν)
    have hbound :
        ‖T.entry ⟨kind, r.index ν, d⟩ upper q R
            (additiveBSlowPoint S (q : ℂ) (w : ℂ) a) -
          T.entry ⟨kind, r.index ν, d⟩ upper q R'
            (additiveBSlowPoint S (q : ℂ) (w : ℂ) a)‖ ≤
          Cstate * M ν * Real.exp (-(7 * c₀ * R)) := by
      calc
        _ ≤ (d.factorial : ℝ) *
              (M ν * Real.exp (-(c₀ * residualVertexDepth T.geometry R (w : ℂ)))) /
                (T.stateRadius / 8) ^ d := hcauchy
        _ = Cstate * M ν *
              Real.exp (-(c₀ * residualVertexDepth T.geometry R (w : ℂ))) := by
          dsimp [Cstate]
          ring
        _ ≤ Cstate * M ν * Real.exp (-(c₀ * (7 * R))) :=
          mul_le_mul_of_nonneg_left hexp hconst
        _ = Cstate * M ν * Real.exp (-(7 * c₀ * R)) := by congr 2 <;> ring
    simpa [φ] using hbound
  have hjet := jet_le_of_radial_box_bound (Sl := S.slow)
    (c := additiveBSlowCenter S) (ρ := T.profileRadius) (η := η) (R := R) (R' := R')
    (B := Cstate * M ν * Real.exp (-(7 * c₀ * R)))
    T.profileRadius_positive hη (by linarith) hRR hR2
    hφanalytic hφbound hjetBox word hword
  have habsorbR : R ^ (W * D) * Real.exp (-(6 * c₀ * R)) ≤
      Cabs * Real.exp (-(3 * c₀ * R)) := by
    simpa [show (6 * c₀ : ℝ) / 2 = 3 * c₀ by ring] using habsorb R hRone
  have hexp3 : Real.exp (-(3 * c₀ * R)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith [hc₀, hRone]
  have hsplit : Real.exp (-(7 * c₀ * R)) =
      Real.exp (-(6 * c₀ * R)) * Real.exp (-(c₀ * R)) := by
    rw [← Real.exp_add]
    congr 1 <;> ring
  have hjetFinal : ‖complexProfileJet word φ z‖ ≤ M' ν * Real.exp (-(c₀ * R)) := by
    let Cν : ℝ := Cstate * Ajet ^ D * M ν
    have hCν : 0 ≤ Cν := by
      dsimp [Cν]
      exact mul_nonneg
        (mul_nonneg hCstate.le (pow_nonneg hAjet.le _)) (hM ν)
    calc
      ‖complexProfileJet word φ z‖ ≤
          (Cstate * M ν * Real.exp (-(7 * c₀ * R))) * Ajet ^ D *
            R ^ (W * D) := hjet
      _ = Cν * (R ^ (W * D) * Real.exp (-(6 * c₀ * R))) *
            Real.exp (-(c₀ * R)) := by
        dsimp [Cν]
        rw [hsplit]
        ring
      _ ≤ Cν * (Cabs * Real.exp (-(3 * c₀ * R))) *
            Real.exp (-(c₀ * R)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left habsorbR hCν)
          (Real.exp_nonneg _)
      _ ≤ Cν * Cabs * Real.exp (-(c₀ * R)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (by simpa using mul_le_mul_of_nonneg_left hexp3 hCabs.le) hCν)
          (Real.exp_nonneg _)
      _ = M' ν * Real.exp (-(c₀ * R)) := by
        dsimp [Cν, M', Ctotal]
        ring
  simpa [φ] using hjetFinal

end Hilbert16.AdditiveB
