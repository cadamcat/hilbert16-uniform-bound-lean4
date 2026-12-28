import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
/-! # Cauchy bounds for word jets -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint

private theorem additiveWordJet_analytic {a : ℕ} {K : ScalarKernel a} (model : PrimitiveCertificate K)
    {F : ℂ → ℂ → ComplexSpace a → ℂ} {V : Set (ℂ × ℂ × ComplexSpace a)}
    (hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ComplexSpace a => F p.1 p.2.1 p.2.2) V)
    (word : List (Fin a)) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ × ComplexSpace a => additiveWordJet model F word p.1 p.2.1 p.2.2) V := by
  induction word with
  | nil => exact hF
  | cons j rest ih =>
    let v : ℂ × ℂ × ComplexSpace a :=
      (((model.clock 0 (Pi.single j (1 : ℝ)) : ℝ) : ℂ),
        ((model.clock 1 (Pi.single j (1 : ℝ)) : ℝ) : ℂ),
        complexify (model.withoutClocks (Pi.single j (1 : ℝ))))
    exact (ContinuousLinearMap.apply ℂ ℂ v).comp_analyticOnNhd ih.fderiv

private theorem norm_deriv_le_of_doubled_ball {g : ℂ → ℂ} {c : ℂ} {r B : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (Metric.ball c (2 * r))) (hB : ∀ u ∈ Metric.ball c (2 * r), ‖g u‖ ≤ B)
    {u : ℂ} (hu : u ∈ Metric.ball c r) : ‖deriv g u‖ ≤ B / r := by
  have hsub : Metric.closedBall u r ⊆ Metric.ball c (2 * r) := by
    intro z hz
    refine Metric.mem_ball.2 (lt_of_le_of_lt (dist_triangle z u c) ?_)
    rw [two_mul]
    exact add_lt_add_of_le_of_lt (Metric.mem_closedBall.1 hz) (Metric.mem_ball.1 hu)
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hg.diffContOnCl_ball hsub) fun z hz => hB z (hsub (Metric.sphere_subset_closedBall hz))

private lemma deriv_comp_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : E → ℂ} {p v : E} (hG : DifferentiableAt ℂ G p) :
    deriv (fun t : ℂ => G (p + t • v)) 0 = fderiv ℂ G p v := by
  have hγ : HasDerivAt (fun t : ℂ => p + t • v) v 0 := by
    have h1 : HasDerivAt (fun t : ℂ => t) 1 0 := hasDerivAt_id 0
    have h2 : HasDerivAt (fun t : ℂ => t • v) v 0 := by
      simpa using h1.smul_const v
    exact h2.const_add p
  have hp : p = (fun t : ℂ => p + t • v) 0 := by simp
  have hcomp : HasDerivAt (G ∘ (fun t : ℂ => p + t • v)) (fderiv ℂ G p v) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 hG.hasFDerivAt hγ hp
  exact hcomp.deriv

/- Proof sketch. Induction on the word, generalizing `r` and `W` (keep `V`, `M`). `[]`: `C := M`
(`W ⊆ V` since `p ∈ ball p r`). `j :: rest`: let `v` be the direction of the definition and
`W' := {p | Metric.ball p (r / 2) ⊆ V}`; the induction hypothesis at `r / 2`, `W'` gives
`‖G_rest‖ ≤ C'` on `W'`, and `G_rest` is analytic on `V` (`AnalyticOnNhd.fderiv`, as in
`additiveWordJet_analytic`). For `p ∈ W` and `t : ℂ` with `‖t‖ ‖v‖ < r / 2`, the point `p + t v`
lies in `W'` (its `r / 2`-ball is inside `ball p r ⊆ V`). The one-variable function
`t ↦ G_rest (p + t • v)` is differentiable on the disc of radius `ρ := r / (2 (‖v‖ + 1))` and
bounded by `C'`, so its derivative at `0`, which is `fderiv ℂ G_rest p v` (chain rule), has norm
`≤ C' / ρ` (Cauchy: `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` on a slightly smaller
circle, or `norm_deriv_le_of_doubled_ball` of `AdditiveB/Pending/DerivDoubledBall.lean`). Take
`C := C' / ρ`. -/
/-- A function holomorphic and bounded on `V` has every word jet bounded on any set whose points
have their `r`-balls in `V`. Source: `06-additive.tex:1197–1208`. -/
theorem additiveWordJet_bound {a : ℕ} {K : ScalarKernel a} (model : PrimitiveCertificate K)
    {F : ℂ → ℂ → ComplexSpace a → ℂ} {V W : Set (ℂ × ℂ × ComplexSpace a)} {M r : ℝ} (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ComplexSpace a => F p.1 p.2.1 p.2.2) V)
    (hM : ∀ p ∈ V, ‖F p.1 p.2.1 p.2.2‖ ≤ M)
    (hW : ∀ p ∈ W, Metric.ball p r ⊆ V) (word : List (Fin a)) :
    ∃ C : ℝ, ∀ p ∈ W, ‖additiveWordJet model F word p.1 p.2.1 p.2.2‖ ≤ C := by
  revert W r hr hW
  induction word with
  | nil =>
    intro W r hr hW
    refine ⟨M, fun p hp => ?_⟩
    have hpV : p ∈ V := hW p hp (Metric.mem_ball_self hr)
    exact hM p hpV
  | cons j rest ih =>
    intro W r hr hW
    let v : ℂ × ℂ × ComplexSpace a :=
      (((model.clock 0 (Pi.single j (1 : ℝ)) : ℝ) : ℂ),
        ((model.clock 1 (Pi.single j (1 : ℝ)) : ℝ) : ℂ),
        complexify (model.withoutClocks (Pi.single j (1 : ℝ))))
    let G_rest : ℂ × ℂ × ComplexSpace a → ℂ :=
      fun p => additiveWordJet model F rest p.1 p.2.1 p.2.2
    have hG_an : AnalyticOnNhd ℂ G_rest V := additiveWordJet_analytic model hF rest
    let r' := r / 2
    have hr' : 0 < r' := half_pos hr
    let W' : Set (ℂ × ℂ × ComplexSpace a) := {p | Metric.ball p r' ⊆ V}
    have hW' : ∀ p ∈ W', Metric.ball p r' ⊆ V := fun p hp => hp
    obtain ⟨C', hC'⟩ := @ih W' r' hr' hW'
    have hv1 : 0 < ‖v‖ + 1 := by linarith [norm_nonneg v]
    have hdenom : 0 < 2 * (‖v‖ + 1) := by linarith
    let ρ := r' / (2 * (‖v‖ + 1))
    have hρ : 0 < ρ := div_pos hr' hdenom
    have h2ρ : 2 * ρ = r' / (‖v‖ + 1) := by
      dsimp [ρ]
      rw [← mul_div_assoc, mul_div_mul_left _ _ (two_ne_zero' ℝ)]
    refine ⟨C' / ρ, fun p hp => ?_⟩
    have hpV : p ∈ V := hW p hp (Metric.mem_ball_self hr)
    have hp_diff : DifferentiableAt ℂ G_rest p := (hG_an p hpV).differentiableAt
    have hderiv_eq : deriv (fun t : ℂ => G_rest (p + t • v)) 0 = fderiv ℂ G_rest p v :=
      deriv_comp_add_smul hp_diff
    let g : ℂ → ℂ := fun t => G_rest (p + t • v)
    have hu_ball (u : ℂ) (hu : u ∈ Metric.ball 0 (2 * ρ)) :
        Metric.ball (p + u • v) r' ⊆ V := by
      have hu_lt : ‖u‖ < r' / (‖v‖ + 1) := by
        have hu' : dist u 0 < 2 * ρ := Metric.mem_ball.1 hu
        rw [dist_zero_right] at hu'
        rwa [← h2ρ]
      have hdist : dist (p + u • v) p < r' := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
        have hle : ‖u‖ * ‖v‖ ≤ ‖u‖ * (‖v‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg u)
        have hlt : ‖u‖ * (‖v‖ + 1) < r' := by
          have := mul_lt_mul_of_pos_right hu_lt hv1
          rwa [div_mul_cancel₀ _ (ne_of_gt hv1)] at this
        exact lt_of_le_of_lt hle hlt
      intro z hz
      have hz_dist : dist z p < r := by
        have hz1 : dist z (p + u • v) < r' := Metric.mem_ball.1 hz
        have htri := dist_triangle z (p + u • v) p
        have : r' + r' = r := add_halves r
        linarith
      exact hW p hp (Metric.mem_ball.2 hz_dist)
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * ρ)) := by
      intro u hu
      have hball := hu_ball u hu
      have hpuV : p + u • v ∈ V := hball (Metric.mem_ball_self hr')
      have hdiff_G : DifferentiableAt ℂ G_rest (p + u • v) := (hG_an _ hpuV).differentiableAt
      have hdiff_aff : Differentiable ℂ (fun t : ℂ => p + t • v) :=
        (differentiable_id.smul_const v).const_add p
      exact (hdiff_G.comp u (hdiff_aff u)).differentiableWithinAt
    have hg_bound : ∀ u ∈ Metric.ball 0 (2 * ρ), ‖g u‖ ≤ C' := by
      intro u hu
      exact hC' (p + u • v) (hu_ball u hu)
    have hbound := norm_deriv_le_of_doubled_ball hρ hg_diff hg_bound (Metric.mem_ball_self hρ)
    rw [hderiv_eq] at hbound
    exact hbound

end Hilbert16.AdditiveB
