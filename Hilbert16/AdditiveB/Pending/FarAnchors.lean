import Hilbert16.AdditiveB.ComparisonDefs
import Hilbert16.AdditiveB.Pending.AnchorComparison
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Entry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Entries of far anchors at points of small modulus -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma far_polygon_anchor_subset (G : AdditiveLateralGeometry)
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

private lemma far_norm_sub_triangle (x y z : ℂ) :
    ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  calc
    ‖x - z‖ = ‖(x - y) + (y - z)‖ := by congr 1 <;> ring
    _ ≤ ‖x - y‖ + ‖y - z‖ := norm_add_le _ _

private lemma far_radialProfileBox_anchor_subset (S : SlowProfileList) {p : ℕ}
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
          norm_le_pi_norm (fun j : Fin (S.count + 1) => a (Fin.castAdd p j) *
            (if 0 < additiveSlowWeight S j then
              (Real.rpow R' (additiveSlowWeight S j : ℝ) : ℂ) else 1)) i

/- Proof sketch. Take `c M` from `residual_anchor_comparison T kind r`. For `16 max ‖w‖ q ≤ R₁` and
`w` in the polygon of `R₁`: `2 |Im w| + |Re w| ≤ 3 ‖w‖ ≤ 3 R₁ / 16 < T.geometry.factor * R₁`
(`factor_large`), so `w ∈ residualLowRegion T.geometry upper q R₁`, with depth
`factor R₁ - |Re w| ≥ 7 R₁`. Write `additiveBSlowPoint S z w a = ((z, w, a'), u)`: `a'` lies in the box
of `(T.profileRadius, T.parameterRadius, R₂)` (same profile slots; ordinary slots within
`min T.parameterRadius (T.stateRadius / 8)`) and `‖u - center‖ < T.stateRadius / 8`. The entry
difference is the `d`-th state derivative of the coefficient difference at `(z, w, a')`, analytic in
the state (`T.transform_analytic` / `drift_analytic` at both anchors; the points with state within
`T.stateRadius / 4` lie in both parameter domains). Cauchy on the circle of radius
`T.stateRadius / 8` about `u` (inside the disk of radius `T.stateRadius / 4`) bounds it by
`d! (8 / T.stateRadius)^d M ν exp (-(7 c R₁))`. Put `M' ν := d! (8 / T.stateRadius)^d M ν`, `c' := 7 c`. -/
/-- For each kind, fixed-side request and state order, the entries of two anchors `R₁ ≤ R₂` differ
by summable majorants on half the fast radius times `exp (-(c R₁))` at points with
`16 max (‖w‖, q) ≤ R₁`, on the slow box of the larger anchor. Source: `06-additive.tex:696–726`. -/
theorem residual_entry_far_anchors {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (kind : Bool) (r : AdditiveBTailRequest S) (d : ℕ) :
    ∃ (c : ℝ) (M : (Fin r.dimension → ℕ) → ℝ), 0 < c ∧ (∀ ν, 0 ≤ M ν) ∧
      Summable (fun ν => M ν * (T.fastRadius / 2) ^ additiveFastDegree ν) ∧
      ∀ (upper : Bool) (q R₁ R₂ : ℝ), T.geometry.threshold < q → 4 * q < R₁ → R₁ ≤ R₂ →
      ∀ (z w : ℂ), 16 * max ‖w‖ q ≤ R₁ → z ∈ T.geometry.innerRoom upper q R₁ →
      w ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle T.geometry.tilt
        q R₁ upper →
      ∀ a ∈ radialProfileBox S.slow (additiveBSlowCenter S) T.profileRadius
        (min T.parameterRadius (T.stateRadius / 8)) R₂, ∀ ν,
        ‖T.entry ⟨kind, r.index ν, d⟩ upper q R₂ (additiveBSlowPoint S z w a) -
            T.entry ⟨kind, r.index ν, d⟩ upper q R₁ (additiveBSlowPoint S z w a)‖ ≤
          M ν * Real.exp (-(c * R₁)) := by
  obtain ⟨c, M, hc, hM, hsum, hcompare⟩ := residual_anchor_comparison T kind r
  let C : ℝ := (d.factorial : ℝ) * (8 / T.stateRadius) ^ d
  let c' : ℝ := 7 * c
  let M' : (Fin r.dimension → ℕ) → ℝ := fun ν => C * M ν
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (Nat.cast_nonneg _) <| pow_nonneg
      (div_nonneg (by norm_num) T.stateRadius_positive.le) _
  refine ⟨c', M', ?_, ?_, ?_, ?_⟩
  · dsimp [c']
    positivity
  · intro ν
    exact mul_nonneg hC (hM ν)
  · simpa [M', mul_assoc, mul_left_comm, mul_comm] using hsum.mul_left C
  · intro upper q R₁ R₂ hq hR₁ hR₁R₂ z w hsmall hz hw a ha ν
    have hqpos : 0 < q := by linarith [T.geometry.threshold_large, hq]
    have hR₁pos : 0 < R₁ := by linarith
    have hR₂ : 4 * q < R₂ := lt_of_lt_of_le hR₁ hR₁R₂
    have hnorm : ‖w‖ ≤ R₁ / 16 := by
      have hle : 16 * ‖w‖ ≤ R₁ := by
        calc
          16 * ‖w‖ ≤ 16 * max ‖w‖ q := by gcongr; exact le_max_left _ _
          _ ≤ R₁ := hsmall
      nlinarith
    have hre : |w.re| ≤ R₁ / 16 := by
      exact (Complex.abs_re_le_norm w).trans hnorm
    have him : |w.im| ≤ R₁ / 16 := by
      exact (Complex.abs_im_le_norm w).trans hnorm
    have hwlow : w ∈ residualLowRegion T.geometry upper q R₁ := by
      refine ⟨hw, ?_⟩
      change 2 * |w.im| < T.geometry.factor * R₁ - |w.re|
      have hfactor : 8 * R₁ < T.geometry.factor * R₁ :=
        mul_lt_mul_of_pos_right T.geometry.factor_large hR₁pos
      nlinarith [hre, him, hfactor]
    have hdepth : 7 * R₁ ≤ residualVertexDepth T.geometry R₁ w := by
      unfold residualVertexDepth
      have hfactor : 8 * R₁ < T.geometry.factor * R₁ :=
        mul_lt_mul_of_pos_right T.geometry.factor_large hR₁pos
      nlinarith [hre, hfactor]
    have haBox := ha
    change
      ‖fun i : Fin (S.slow.count + 1) =>
          a (Fin.castAdd (1 + S.ordinaryDimension) i) *
            (if 0 < additiveSlowWeight S.slow i then
              (Real.rpow R₂ (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ <
        T.profileRadius ∧
      ‖(fun i : Fin (1 + S.ordinaryDimension) =>
          a (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ <
        min T.parameterRadius (T.stateRadius / 8) at haBox
    let profiles : Fin (S.slow.count + 1) → ℂ := fun i =>
      a (Fin.castAdd (1 + S.ordinaryDimension) i)
    let parameters : Fin S.ordinaryDimension → ℂ := fun i =>
      a (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))
    let base : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
      Fin.append profiles parameters
    let state : ℂ :=
      a (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension (0 : Fin 1)))
    have hprofile :
        ‖fun i : Fin (S.slow.count + 1) =>
          base (Fin.castAdd S.ordinaryDimension i) *
            (if 0 < additiveSlowWeight S.slow i then
              (Real.rpow R₂ (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ <
          T.profileRadius := by
      have heq :
          (fun i : Fin (S.slow.count + 1) =>
            base (Fin.castAdd S.ordinaryDimension i) *
              (if 0 < additiveSlowWeight S.slow i then
                (Real.rpow R₂ (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)) =
          fun i => a (Fin.castAdd (1 + S.ordinaryDimension) i) *
            (if 0 < additiveSlowWeight S.slow i then
              (Real.rpow R₂ (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1) := by
        funext i
        simp [base, profiles, Fin.append_left]
      rw [heq]
      exact haBox.1
    have hparameter_le :
        ‖(fun i : Fin S.ordinaryDimension => base (Fin.natAdd (S.slow.count + 1) i)) -
            complexify S.parameterCenter‖ ≤
          ‖(fun i : Fin (1 + S.ordinaryDimension) =>
              a (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro i
      have heq :
          ((fun j : Fin S.ordinaryDimension =>
              base (Fin.natAdd (S.slow.count + 1) j)) - complexify S.parameterCenter) i =
            ((fun j : Fin (1 + S.ordinaryDimension) =>
                a (Fin.natAdd (S.slow.count + 1) j)) - additiveBSlowCenter S)
              (Fin.natAdd 1 i) := by
        simp [base, parameters, additiveBSlowCenter, Fin.append_right]
      rw [heq]
      exact norm_le_pi_norm _ (Fin.natAdd 1 i)
    have hparameter :
        ‖(fun i : Fin S.ordinaryDimension => base (Fin.natAdd (S.slow.count + 1) i)) -
            complexify S.parameterCenter‖ < T.parameterRadius :=
      lt_of_le_of_lt hparameter_le
        (lt_of_lt_of_le haBox.2 (min_le_left _ _))
    have hbaseR₂ : base ∈ radialProfileBox S.slow (complexify S.parameterCenter)
        T.profileRadius T.parameterRadius R₂ := by
      exact ⟨hprofile, hparameter⟩
    have hbaseR₁ : base ∈ radialProfileBox S.slow (complexify S.parameterCenter)
        T.profileRadius T.parameterRadius R₁ :=
      far_radialProfileBox_anchor_subset S.slow (complexify S.parameterCenter)
        hR₁pos hR₁R₂ hbaseR₂
    have hstate_le : ‖state - (S.stateCenter : ℂ)‖ ≤
        ‖(fun i : Fin (1 + S.ordinaryDimension) =>
          a (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ := by
      have heq : state - (S.stateCenter : ℂ) =
          ((fun i : Fin (1 + S.ordinaryDimension) =>
            a (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S)
            (Fin.castAdd S.ordinaryDimension (0 : Fin 1)) := by
        simp [state, additiveBSlowCenter]
      rw [heq]
      exact norm_le_pi_norm _ (Fin.castAdd S.ordinaryDimension (0 : Fin 1))
    have hstate_small : ‖state - (S.stateCenter : ℂ)‖ < T.stateRadius / 8 :=
      lt_of_le_of_lt hstate_le (lt_of_lt_of_le haBox.2 (min_le_right _ _))
    have hpoint : additiveBSlowPoint S z w a = ((z, w, base), state) := by
      simp [additiveBSlowPoint, base, profiles, parameters, state,
        Fin.append_left, Fin.append_right]
    have hwR₂ : w ∈ additivePolygon T.geometry.factor T.geometry.slope
        T.geometry.obstacle T.geometry.tilt q R₂ upper :=
      far_polygon_anchor_subset T.geometry hR₁R₂ hw
    have hzR₂ : z ∈ T.geometry.innerRoom upper q R₂ := by
      rcases hz with ⟨hzpoly, hzlo, hzhi⟩
      exact ⟨far_polygon_anchor_subset T.geometry hR₁R₂ hzpoly, hzlo, hzhi⟩
    have hcenter : ∀ v : ℂ, ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius →
        ((z, w, base), v) ∈ additiveBParameterDomain T.geometry S T.profileRadius
          T.parameterRadius T.stateRadius upper q R₁ ∧
        ((z, w, base), v) ∈ additiveBParameterDomain T.geometry S T.profileRadius
          T.parameterRadius T.stateRadius upper q R₂ := by
      intro v hv
      have hdomain₁ : ((z, w, base), v) ∈ additiveBParameterDomain T.geometry S
          T.profileRadius T.parameterRadius T.stateRadius upper q R₁ :=
        ⟨hz, Or.inl (Or.inl hw), hbaseR₁, hv⟩
      have hdomain₂ : ((z, w, base), v) ∈ additiveBParameterDomain T.geometry S
          T.profileRadius T.parameterRadius T.stateRadius upper q R₂ :=
        ⟨hzR₂, Or.inl (Or.inl hwR₂), hbaseR₂, hv⟩
      exact ⟨hdomain₁, hdomain₂⟩
    let F : ℂ → ℂ := fun v =>
      residualCoefficientOf T kind upper q R₂ (r.index ν) ((z, w, base), v) -
        residualCoefficientOf T kind upper q R₁ (r.index ν) ((z, w, base), v)
    have hdiff : DifferentiableOn ℂ F (Metric.ball (S.stateCenter : ℂ) T.stateRadius) := by
      intro v hv
      have hvcenter : ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius := by
        simpa [Metric.mem_ball, dist_eq_norm] using hv
      have hdom := hcenter v hvcenter
      have hmap : AnalyticAt ℂ (fun u : ℂ => ((z, w, base), u)) v :=
        analyticAt_const.prod analyticAt_id
      have hleft : AnalyticAt ℂ
          (fun u => residualCoefficientOf T kind upper q R₁ (r.index ν)
            ((z, w, base), u)) v := by
        cases kind with
        | false =>
            have h := (T.drift_analytic upper q R₁ (r.index ν) hq hR₁
              ((z, w, base), v) hdom.1).comp hmap
            simpa [residualCoefficientOf, Function.comp_def] using h
        | true =>
            have h := (T.transform_analytic upper q R₁ (r.index ν) hq hR₁
              ((z, w, base), v) hdom.1).comp hmap
            simpa [residualCoefficientOf, Function.comp_def] using h
      have hright : AnalyticAt ℂ
          (fun u => residualCoefficientOf T kind upper q R₂ (r.index ν)
            ((z, w, base), u)) v := by
        cases kind with
        | false =>
            have h := (T.drift_analytic upper q R₂ (r.index ν) hq hR₂
              ((z, w, base), v) hdom.2).comp hmap
            simpa [residualCoefficientOf, Function.comp_def] using h
        | true =>
            have h := (T.transform_analytic upper q R₂ (r.index ν) hq hR₂
              ((z, w, base), v) hdom.2).comp hmap
            simpa [residualCoefficientOf, Function.comp_def] using h
      have hF : AnalyticAt ℂ F v := by
        dsimp [F]
        exact hright.sub hleft
      exact hF.differentiableAt.differentiableWithinAt
    let δ : ℝ := T.stateRadius / 8
    have hδ : 0 < δ := by dsimp [δ]; exact div_pos T.stateRadius_positive (by norm_num)
    have hstatePoint_small : ‖state - (S.stateCenter : ℂ)‖ < δ := by
      simpa [δ] using hstate_small
    have hclosed : Metric.closedBall state δ ⊆
        Metric.ball (S.stateCenter : ℂ) T.stateRadius := by
      intro v hv
      have hv' : ‖v - state‖ ≤ δ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hv
      have hvcenter : ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius := by
        calc
          ‖v - (S.stateCenter : ℂ)‖ ≤ ‖v - state‖ + ‖state - (S.stateCenter : ℂ)‖ :=
            far_norm_sub_triangle v state (S.stateCenter : ℂ)
          _ < δ + δ := add_lt_add_of_le_of_lt hv' hstatePoint_small
          _ < T.stateRadius := by dsimp [δ]; nlinarith [T.stateRadius_positive]
      simpa [Metric.mem_ball, dist_eq_norm] using hvcenter
    have hbound : ∀ v ∈ Metric.sphere state δ,
        ‖F v‖ ≤ M ν * Real.exp (-(c * residualVertexDepth T.geometry R₁ w)) := by
      intro v hv
      have hv' : ‖v - state‖ = δ := by
        simpa [Metric.mem_sphere, dist_eq_norm] using hv
      have hvcenter : ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius / 4 := by
        calc
          ‖v - (S.stateCenter : ℂ)‖ ≤ ‖v - state‖ + ‖state - (S.stateCenter : ℂ)‖ :=
            far_norm_sub_triangle v state (S.stateCenter : ℂ)
          _ < δ + δ := add_lt_add_of_le_of_lt (le_of_eq hv') hstatePoint_small
          _ = T.stateRadius / 4 := by dsimp [δ]; ring
      have hcmp := hcompare upper q R₁ R₂ hq hR₁ hR₁R₂ z hz w hwlow base hbaseR₂
        v hvcenter ν
      change ‖residualCoefficientOf T kind upper q R₂ (r.index ν) ((z, w, base), v) -
          residualCoefficientOf T kind upper q R₁ (r.index ν) ((z, w, base), v)‖ ≤ _
      rw [norm_sub_rev]
      exact hcmp
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le d hδ
      (hdiff.diffContOnCl_ball hclosed)
      (fun v hv => hbound v hv)
    have hstateDomain : ‖state - (S.stateCenter : ℂ)‖ < T.stateRadius := by
      nlinarith [hstate_small, T.stateRadius_positive]
    have hdomState := hcenter state hstateDomain
    have hstateMap : AnalyticAt ℂ
        (fun u : ℂ => ((z, w, base), u)) state := analyticAt_const.prod analyticAt_id
    have hleftState : AnalyticAt ℂ
        (fun u => residualCoefficientOf T kind upper q R₂ (r.index ν) ((z, w, base), u)) state := by
      cases kind with
      | false =>
          have h := (T.drift_analytic upper q R₂ (r.index ν) hq hR₂
            ((z, w, base), state) hdomState.2).comp hstateMap
          simpa [residualCoefficientOf, Function.comp_def] using h
      | true =>
          have h := (T.transform_analytic upper q R₂ (r.index ν) hq hR₂
            ((z, w, base), state) hdomState.2).comp hstateMap
          simpa [residualCoefficientOf, Function.comp_def] using h
    have hrightState : AnalyticAt ℂ
        (fun u => residualCoefficientOf T kind upper q R₁ (r.index ν) ((z, w, base), u)) state := by
      cases kind with
      | false =>
          have h := (T.drift_analytic upper q R₁ (r.index ν) hq hR₁
            ((z, w, base), state) hdomState.1).comp hstateMap
          simpa [residualCoefficientOf, Function.comp_def] using h
      | true =>
          have h := (T.transform_analytic upper q R₁ (r.index ν) hq hR₁
            ((z, w, base), state) hdomState.1).comp hstateMap
          simpa [residualCoefficientOf, Function.comp_def] using h
    have hentry :
        T.entry ⟨kind, r.index ν, d⟩ upper q R₂ (additiveBSlowPoint S z w a) -
          T.entry ⟨kind, r.index ν, d⟩ upper q R₁ (additiveBSlowPoint S z w a) =
            iteratedDeriv d F state := by
      have hlin := iteratedDeriv_sub (n := d) (hleftState.contDiffAt.of_le le_top)
        (hrightState.contDiffAt.of_le le_top)
      rw [hpoint]
      change
        iteratedDeriv d (fun u => if kind then
          T.transformCoefficient upper q R₂ (r.index ν) ((z, w, base), u) else
          T.driftCoefficient upper q R₂ (r.index ν) ((z, w, base), u)) state -
        iteratedDeriv d (fun u => if kind then
          T.transformCoefficient upper q R₁ (r.index ν) ((z, w, base), u) else
          T.driftCoefficient upper q R₁ (r.index ν) ((z, w, base), u)) state =
        iteratedDeriv d
          ((fun u => if kind then
              T.transformCoefficient upper q R₂ (r.index ν) ((z, w, base), u) else
              T.driftCoefficient upper q R₂ (r.index ν) ((z, w, base), u)) -
            (fun u => if kind then
              T.transformCoefficient upper q R₁ (r.index ν) ((z, w, base), u) else
              T.driftCoefficient upper q R₁ (r.index ν) ((z, w, base), u))) state
      exact hlin.symm
    have hfac :
        (d.factorial : ℝ) *
            (M ν * Real.exp (-(c * residualVertexDepth T.geometry R₁ w))) / δ ^ d =
          C * (M ν * Real.exp (-(c * residualVertexDepth T.geometry R₁ w))) := by
      dsimp [C, δ]
      rw [div_pow]
      field_simp [ne_of_gt T.stateRadius_positive]
      have hbase : T.stateRadius * (8 / T.stateRadius) = 8 := by
        field_simp [ne_of_gt T.stateRadius_positive]
      have hcancel : T.stateRadius ^ d * (8 / T.stateRadius) ^ d = 8 ^ d := by
        rw [← mul_pow, hbase]
      calc
        _ = M ν * (T.stateRadius ^ d * (8 / T.stateRadius) ^ d) := by rw [hcancel]
        _ = M ν * T.stateRadius ^ d * (8 / T.stateRadius) ^ d := by ring
    have hexp : Real.exp (-(c * residualVertexDepth T.geometry R₁ w)) ≤
        Real.exp (-(c' * R₁)) := by
      have hmul := mul_le_mul_of_nonneg_left hdepth hc.le
      have harg : -(c * residualVertexDepth T.geometry R₁ w) ≤ -(c' * R₁) := by
        dsimp [c']
        nlinarith [hmul]
      exact Real.exp_le_exp.mpr harg
    calc
      ‖T.entry ⟨kind, r.index ν, d⟩ upper q R₂ (additiveBSlowPoint S z w a) -
          T.entry ⟨kind, r.index ν, d⟩ upper q R₁ (additiveBSlowPoint S z w a)‖ =
        ‖iteratedDeriv d F state‖ := by rw [← hentry]
      _ ≤ (d.factorial : ℝ) *
          (M ν * Real.exp (-(c * residualVertexDepth T.geometry R₁ w))) / δ ^ d := by
        exact hcauchy
      _ = C * (M ν * Real.exp (-(c * residualVertexDepth T.geometry R₁ w))) := hfac
      _ = (C * M ν) * Real.exp (-(c * residualVertexDepth T.geometry R₁ w)) := by ring
      _ ≤ (C * M ν) * Real.exp (-(c' * R₁)) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg hC (hM ν))
      _ = M' ν * Real.exp (-(c' * R₁)) := by rfl

end Hilbert16.AdditiveB
