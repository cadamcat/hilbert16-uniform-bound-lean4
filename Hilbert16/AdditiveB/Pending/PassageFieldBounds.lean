import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
/-! # Size and Lipschitz bounds of the residual field near zero fast profiles -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Metric Hilbert16.Blueprint

private theorem passage_analyticAt_finAppend {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {m n : ℕ} {f : V → ComplexSpace m} {g : V → ComplexSpace n}
    {x : V} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => Fin.append (f y) (g y)) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hf) j
  · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp hg) j

private theorem passage_analyticAt_scaleVector {m : ℕ} (v : ComplexSpace m) (x : ℂ) :
    AnalyticAt ℂ (fun t : ℂ => t • v) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  change AnalyticAt ℂ (fun t : ℂ => t * v i) x
  exact analyticAt_id.mul (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => v i) x)

/-- The residual field is bounded by its two fast tuples throughout the strict field box. -/
theorem passage_field_value_bound_of_room (S : AdditiveBSpec)
    {X : ComplexSpace S.slow.count} {E : ComplexSpace S.left.count}
    {H : ComplexSpace S.right.count} {η : ComplexSpace S.ordinaryDimension} {z : ℂ}
    (hX : ‖X‖ < S.profileRadius)
    (hE : ‖E‖ < S.profileRadius) (hH : ‖H‖ < S.profileRadius)
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    (hz : ‖z - (S.stateCenter : ℂ)‖ < S.stateRadius) :
    ‖S.field.value (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
      (fun _ : Fin 1 => z)) η)‖ ≤
        8 * S.field.bound / S.profileRadius * (‖E‖ + ‖H‖) := by
  have hprof := S.profileRadius_positive
  let t : ℝ := max ‖E‖ ‖H‖
  have hEt : ‖E‖ ≤ t := le_max_left _ _
  have hHt : ‖H‖ ≤ t := le_max_right _ _
  have htsum : t ≤ ‖E‖ + ‖H‖ := by
    dsimp [t]
    exact max_le (le_add_of_nonneg_right (norm_nonneg H))
      (le_add_of_nonneg_left (norm_nonneg E))
  by_cases ht0 : t = 0
  · have hE0 : E = 0 := norm_eq_zero.mp (by dsimp [t] at ht0; linarith [hEt, norm_nonneg E])
    have hH0 : H = 0 := norm_eq_zero.mp (by dsimp [t] at ht0; linarith [hHt, norm_nonneg H])
    subst E
    subst H
    have hzero := S.zero_fast X z η hX hz hη
    simpa using hzero
  · have ht_nonneg : 0 ≤ t := by dsimp [t]; positivity
    have htpos : 0 < t := by
      by_contra h
      have htle : t ≤ 0 := le_of_not_gt h
      have : t = 0 := le_antisymm htle ht_nonneg
      exact ht0 this
    have htroom : t < S.profileRadius := max_lt hE hH
    let ρ : ℝ := S.profileRadius / t
    have hρone : 1 < ρ := by
      dsimp [ρ]
      exact (lt_div_iff₀ htpos).2 (by simpa using htroom)
    let arg : ℂ → ComplexSpace
        (S.slow.count + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
      fun w => Fin.append (Fin.append (Fin.append (Fin.append X (w • E)) (w • H))
        (fun _ : Fin 1 => z)) η
    let f : ℂ → ℂ := fun w => S.field.value (arg w)
    have hdomain : ∀ w ∈ ball (0 : ℂ) ρ,
        arg w ∈ S.field.domain := by
      intro w hw
      have hwnorm : ‖w‖ < ρ := by
        simpa [Metric.mem_ball, dist_zero_right] using hw
      have hwt : ‖w‖ * t < S.profileRadius := by
        dsimp [ρ] at hwnorm
        exact (lt_div_iff₀ htpos).mp hwnorm
      have hEw : ‖w • E‖ < S.profileRadius := by
        calc ‖w • E‖ = ‖w‖ * ‖E‖ := norm_smul _ _
          _ ≤ ‖w‖ * t := mul_le_mul_of_nonneg_left hEt (norm_nonneg w)
          _ < S.profileRadius := hwt
      have hHw : ‖w • H‖ < S.profileRadius := by
        calc ‖w • H‖ = ‖w‖ * ‖H‖ := norm_smul _ _
          _ ≤ ‖w‖ * t := mul_le_mul_of_nonneg_left hHt (norm_nonneg w)
          _ < S.profileRadius := hwt
      exact S.larger_room X (w • E) (w • H) z η hX hEw hHw hz hη
    have harg_analytic : ∀ w : ℂ, AnalyticAt ℂ arg w := by
      intro w
      dsimp [arg]
      refine passage_analyticAt_finAppend
        (passage_analyticAt_finAppend
          (passage_analyticAt_finAppend
            (passage_analyticAt_finAppend analyticAt_const
              (passage_analyticAt_scaleVector E w))
            (passage_analyticAt_scaleVector H w))
          ?_) analyticAt_const
      apply analyticAt_pi_iff.mpr
      intro i
      exact analyticAt_const
    have hdiff : DifferentiableOn ℂ f (ball (0 : ℂ) ρ) := by
      intro w hw
      have hf : AnalyticAt ℂ S.field.value (arg w) :=
        S.field.analytic _ (hdomain w hw)
      have hcomp := hf.comp (harg_analytic w)
      simpa [f, Function.comp_def] using hcomp.differentiableAt.differentiableWithinAt
    have hfzero : f 0 = 0 := by
      simpa [f, arg] using S.zero_fast X z η hX hz hη
    have hmaps : MapsTo f (ball (0 : ℂ) ρ) (closedBall (f 0) S.field.bound) := by
      intro w hw
      rw [hfzero, mem_closedBall_zero_iff]
      exact S.field.bounded _ (hdomain w hw)
    have h1ball : (1 : ℂ) ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff]
      simpa using hρone
    have hschwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps h1ball
    rw [hfzero, dist_zero_right, dist_zero_right] at hschwarz
    have hval : ‖f 1‖ ≤ S.field.bound / ρ * ‖(1 : ℂ)‖ := hschwarz
    have hval' : ‖f 1‖ ≤ S.field.bound * t / S.profileRadius := by
      have heq : S.field.bound / ρ * ‖(1 : ℂ)‖ =
          S.field.bound * t / S.profileRadius := by
        dsimp [ρ]
        simp only [norm_one, mul_one]
        field_simp
      rwa [heq] at hval
    have htarget : S.field.bound * t / S.profileRadius ≤
        8 * S.field.bound / S.profileRadius * (‖E‖ + ‖H‖) := by
      calc S.field.bound * t / S.profileRadius =
          (S.field.bound / S.profileRadius) * t := by ring
        _ ≤ (S.field.bound / S.profileRadius) * (‖E‖ + ‖H‖) :=
          mul_le_mul_of_nonneg_left htsum
            (div_nonneg S.field.bound_positive.le hprof.le)
        _ ≤ 8 * S.field.bound / S.profileRadius * (‖E‖ + ‖H‖) := by
          have hsum : 0 ≤ ‖E‖ + ‖H‖ := add_nonneg (norm_nonneg E) (norm_nonneg H)
          have hb : 0 ≤ S.field.bound / S.profileRadius :=
            div_nonneg S.field.bound_positive.le hprof.le
          have hprod : 0 ≤ (S.field.bound / S.profileRadius) * (‖E‖ + ‖H‖) :=
            mul_nonneg hb hsum
          calc
            (S.field.bound / S.profileRadius) * (‖E‖ + ‖H‖) ≤
                8 * (S.field.bound / S.profileRadius) * (‖E‖ + ‖H‖) := by nlinarith
            _ = 8 * S.field.bound / S.profileRadius * (‖E‖ + ‖H‖) := by ring
    have hfeq : f 1 = S.field.value
        (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
          (fun _ : Fin 1 => z)) η) := by
      simp [f, arg]
    rw [← hfeq]
    exact hval'.trans htarget

/-- The state Lipschitz coefficient is proportional to the fast tuples
on each closed state ball strictly inside the field room. -/
theorem passage_field_state_lipschitz_of_room (S : AdditiveBSpec)
    {X : ComplexSpace S.slow.count} {E : ComplexSpace S.left.count}
    {H : ComplexSpace S.right.count} {η : ComplexSpace S.ordinaryDimension}
    (hX : ‖X‖ < S.profileRadius)
    (hE : ‖E‖ < S.profileRadius) (hH : ‖H‖ < S.profileRadius)
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    {r : ℝ} (hr : r < S.stateRadius)
    {z z' : ℂ} (hz : ‖z - (S.stateCenter : ℂ)‖ ≤ r)
    (hz' : ‖z' - (S.stateCenter : ℂ)‖ ≤ r) :
    ‖S.field.value (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
        (fun _ : Fin 1 => z)) η) -
      S.field.value (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
        (fun _ : Fin 1 => z')) η)‖ ≤
      16 * S.field.bound / (S.profileRadius * (S.stateRadius - r)) *
        (‖E‖ + ‖H‖) * ‖z - z'‖ := by
  let c : ℂ := S.stateCenter
  let arg : ℂ → ComplexSpace
      (S.slow.count + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
    fun w => Fin.append (Fin.append (Fin.append (Fin.append X E) H)
      (fun _ : Fin 1 => w)) η
  let f : ℂ → ℂ := fun w => S.field.value (arg w)
  let B : ℝ := 8 * S.field.bound / S.profileRadius * (‖E‖ + ‖H‖)
  let C : ℝ := 16 * S.field.bound / (S.profileRadius * (S.stateRadius - r)) *
    (‖E‖ + ‖H‖)
  have hdomain : ∀ w ∈ ball c S.stateRadius,
      arg w ∈ S.field.domain := by
    intro w hw
    have hw' : ‖w - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      simpa [c, Metric.mem_ball, dist_eq_norm] using hw
    exact S.larger_room X E H w η hX hE hH hw' hη
  have hanalytic : ∀ w ∈ ball c S.stateRadius, AnalyticAt ℂ f w := by
    intro w hw
    have harg : AnalyticAt ℂ arg w := by
      dsimp [arg]
      exact passage_analyticAt_finAppend
        (passage_analyticAt_finAppend
          (passage_analyticAt_finAppend
            (passage_analyticAt_finAppend analyticAt_const analyticAt_const)
            analyticAt_const)
          (by
            apply analyticAt_pi_iff.mpr
            intro i
            exact analyticAt_id))
        analyticAt_const
    have hf : AnalyticAt ℂ S.field.value (arg w) := S.field.analytic _ (hdomain w hw)
    have hcomp := hf.comp harg
    simpa [f, Function.comp_def] using hcomp
  have hdiff : DifferentiableOn ℂ f (ball c S.stateRadius) := by
    intro w hw
    exact (hanalytic w hw).differentiableAt.differentiableWithinAt
  have hbound : ∀ w ∈ ball c S.stateRadius, ‖f w‖ ≤ B := by
    intro w hw
    have hw' : ‖w - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      simpa [c, Metric.mem_ball, dist_eq_norm] using hw
    simpa [f, B] using passage_field_value_bound_of_room S hX hE hH hη hw'
  have hzmem : z ∈ closedBall c (r) := by
    simpa [c, mem_closedBall, dist_eq_norm] using hz
  have hz'mem : z' ∈ closedBall c (r) := by
    simpa [c, mem_closedBall, dist_eq_norm] using hz'
  have hderiv : ∀ w ∈ closedBall c (r), ‖deriv f w‖ ≤ C := by
    intro w hw
    let δ : ℝ := (S.stateRadius - r) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hr)
    have hwc : dist w c ≤ r := by
      simpa [mem_closedBall] using hw
    have hsub : closure (ball w δ) ⊆ ball c S.stateRadius := by
      rw [closure_ball _ hδ.ne']
      intro u hu
      rw [mem_closedBall] at hu
      have huw : dist u w ≤ δ := by simpa [dist_comm] using hu
      have huc : dist u c < S.stateRadius := calc
        dist u c ≤ dist u w + dist w c := dist_triangle _ _ _
        _ ≤ δ + r := add_le_add huw hwc
        _ < S.stateRadius := by dsimp only [δ]; linarith only [hr]
      exact mem_ball.mpr huc
    have hd : DiffContOnCl ℂ f (ball w δ) := (hdiff.mono hsub).diffContOnCl
    have hsphere : ∀ u ∈ sphere w δ, ‖f u‖ ≤ B := by
      intro u hu
      apply hbound u
      apply hsub
      rw [closure_ball _ hδ.ne']
      exact sphere_subset_closedBall hu
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hd hsphere
    have hcoeff : B / δ = C := by
      dsimp [B, C, δ]
      have hprof := S.profileRadius_positive.ne'
      have hstate := (sub_pos.mpr hr).ne'
      field_simp
      ring
    calc ‖deriv f w‖ ≤ B / δ := hcauchy
      _ = C := hcoeff
  have hdiffClosed : ∀ w ∈ closedBall c (r), DifferentiableAt ℂ f w := by
    intro w hw
    have hwfull : w ∈ ball c S.stateRadius := by
      rw [mem_ball, dist_eq_norm]
      have hwc : dist w c ≤ r := by simpa [mem_closedBall] using hw
      have hwc' : dist w c < S.stateRadius := hwc.trans_lt hr
      simpa [mem_ball, dist_eq_norm] using hwc'
    exact (hanalytic w hwfull).differentiableAt
  have hconv := convex_closedBall c (r)
  have hlip := hconv.norm_image_sub_le_of_norm_deriv_le hdiffClosed hderiv hz'mem hzmem
  simpa [f, B, C, c, dist_eq_norm] using hlip

/- Proof sketch (06-additive.tex:62–68,155–158). Write `v(X, E, H, z, η)` for the appended
argument and `t := max ‖E‖ ‖H‖ ≤ ‖E‖ + ‖H‖`. If `t = 0` the value is `0` (`S.zero_fast`).
Otherwise, for `ρ' < S.profileRadius` put `f λ := S.field.value (v X (λ (ρ'/t) E) (λ (ρ'/t) H) z η)`
on the unit disk: analytic (`S.field.analytic` composed with an affine map, membership by
`S.larger_room`: `‖X‖ < ρ_S`, fast parts `< ρ'`, state and parameters inside), `‖f‖ ≤ bound`
(`S.field.bounded`), `f 0 = 0` (`S.zero_fast`). Schwarz (`Complex.dist_le_div_mul_dist_of_mapsTo_ball`,
Mathlib.Analysis.Complex.Schwarz, `f` maps `ball 0 1` into `ball 0 bound'` for `bound' > bound`):
`‖f λ‖ ≤ bound ‖λ‖`; at `λ = t/ρ'` and `ρ' → ρ_S`: `‖value‖ ≤ bound t / ρ_S`.
This holds for every state `z''` with `‖z'' - c‖ < S.stateRadius`. Lipschitz: for
`‖z - c‖, ‖z' - c‖ ≤ r/2` (`r = S.stateRadius`) the segment stays in the closed ball of radius
`r/2`; on it `g u := value (v X E H u η)` has `‖g'‖ ≤ (bound t / ρ_S) / (r/2)` by the Cauchy
estimate on the circle of radius `r/2 - ε'` (`norm_deriv_le_of_forall_mem_sphere_norm_le`),
and `Convex.norm_image_sub_le_of_norm_deriv_le` gives the Lipschitz bound with constant
`2 bound t / (ρ_S r)`. The stated constants `8` and `32` leave room. -/
/-- Near zero fast profiles the residual field is bounded by a multiple of the fast profiles
and Lipschitz in the state with a multiple of the fast profiles as constant: on half the
slow box, a quarter of the fast box and half the parameter room; the bound holds on the whole
state room, the Lipschitz bound on half of it.
Source: `06-additive.tex:62–68,155–158`. -/
theorem passage_field_bounds (S : AdditiveBSpec) {X : ComplexSpace S.slow.count}
    {E : ComplexSpace S.left.count} {H : ComplexSpace S.right.count}
    {η : ComplexSpace S.ordinaryDimension} (hX : ‖X‖ ≤ S.profileRadius / 2)
    (hE : ‖E‖ ≤ S.profileRadius / 4) (hH : ‖H‖ ≤ S.profileRadius / 4)
    (hη : ‖η - complexify S.parameterCenter‖ ≤ S.parameterRadius / 2) :
    (∀ z : ℂ, ‖z - (S.stateCenter : ℂ)‖ < S.stateRadius →
      ‖S.field.value (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
        (fun _ : Fin 1 => z)) η)‖ ≤ 8 * S.field.bound / S.profileRadius * (‖E‖ + ‖H‖)) ∧
    ∀ z z' : ℂ, ‖z - (S.stateCenter : ℂ)‖ ≤ S.stateRadius / 2 →
      ‖z' - (S.stateCenter : ℂ)‖ ≤ S.stateRadius / 2 →
      ‖S.field.value (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
          (fun _ : Fin 1 => z)) η) -
        S.field.value (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
          (fun _ : Fin 1 => z')) η)‖ ≤
        32 * S.field.bound / (S.profileRadius * S.stateRadius) * (‖E‖ + ‖H‖) * ‖z - z'‖ := by
  have Xp : ‖X‖ < S.profileRadius := hX.trans_lt (half_lt_self S.profileRadius_positive)
  have Ep : ‖E‖ < S.profileRadius := hE.trans_lt (by linarith only [S.profileRadius_positive])
  have Hp : ‖H‖ < S.profileRadius := hH.trans_lt (by linarith only [S.profileRadius_positive])
  have ηp : ‖η - complexify S.parameterCenter‖ < S.parameterRadius :=
    hη.trans_lt (half_lt_self S.parameterRadius_positive)
  refine ⟨fun z hz => passage_field_value_bound_of_room S Xp Ep Hp ηp hz, ?_⟩
  intro z z' hz hz'
  have h := passage_field_state_lipschitz_of_room S Xp Ep Hp ηp (half_lt_self S.stateRadius_positive) hz hz'
  convert h using 2
  <;> field_simp [S.profileRadius_positive.ne', S.stateRadius_positive.ne']
  <;> ring

end Hilbert16.AdditiveB

#print axioms Hilbert16.AdditiveB.passage_field_value_bound_of_room
#print axioms Hilbert16.AdditiveB.passage_field_state_lipschitz_of_room
