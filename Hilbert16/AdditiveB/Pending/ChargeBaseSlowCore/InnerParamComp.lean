import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Arguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerFamily
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerParam
import Hilbert16.Blueprint.Controls
/-! # Substituting an inner factor into a parametric inner family -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner SlowChargeInnerLink InnerValid chargeArguments)
open scoped BigOperators

/-- A function holomorphic and bounded by `M` on the disc of radius `ρ` is Lipschitz on the closed disc of radius
`3 ρ / 4`, with constant `8 M / ρ`. Cauchy's estimate on the circle of radius `ρ / 8` stays inside the disc
(`3 ρ / 4 + ρ / 8 = 7 ρ / 8`). -/
private theorem comp_disc_lip {f : ℂ → ℂ} {c : ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hd : DifferentiableOn ℂ f (Metric.ball c ρ))
    (hM : ∀ x ∈ Metric.ball c ρ, ‖f x‖ ≤ M)
    {u u' : ℂ} (hu : u ∈ Metric.closedBall c (3 * ρ / 4))
    (hu' : u' ∈ Metric.closedBall c (3 * ρ / 4)) :
    ‖f u - f u'‖ ≤ 8 * M / ρ * ‖u - u'‖ := by
  have hsub : Metric.closedBall c (3 * ρ / 4) ⊆ Metric.ball c ρ :=
    Metric.closedBall_subset_ball (by linarith)
  have hdiff : ∀ x ∈ Metric.closedBall c (3 * ρ / 4), DifferentiableAt ℂ f x :=
    fun x hx => (hd x (hsub hx)).differentiableAt (Metric.isOpen_ball.mem_nhds (hsub hx))
  have hderiv : ∀ x ∈ Metric.closedBall c (3 * ρ / 4), ‖deriv f x‖ ≤ 8 * M / ρ := by
    intro x hx
    have hR : 0 < ρ / 8 := by linarith
    have hcl0 : Metric.closedBall x (ρ / 8) ⊆ Metric.ball c ρ := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz hx
      rw [Metric.mem_ball, dist_eq_norm]
      have htri : z - c = (z - x) + (x - c) := by abel
      rw [htri]
      calc ‖(z - x) + (x - c)‖ ≤ ‖z - x‖ + ‖x - c‖ := norm_add_le _ _
        _ ≤ ρ / 8 + 3 * ρ / 4 := add_le_add hz hx
        _ < ρ := by linarith
    have hcl : closure (Metric.ball x (ρ / 8)) ⊆ Metric.ball c ρ :=
      Metric.closure_ball_subset_closedBall.trans hcl0
    have hsph : ∀ z ∈ Metric.sphere x (ρ / 8), ‖f z‖ ≤ M := by
      intro z hz
      have hz' : z ∈ Metric.closedBall x (ρ / 8) := Metric.sphere_subset_closedBall hz
      exact hM z (hcl0 hz')
    have hcau := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
      ((hd.mono hcl).diffContOnCl) hsph
    calc ‖deriv f x‖ ≤ M / (ρ / 8) := hcau
      _ = 8 * M / ρ := by field_simp
  exact Convex.norm_image_sub_le_of_norm_deriv_le hdiff hderiv
    (convex_closedBall c (3 * ρ / 4)) hu' hu

/-- The slice in the state of a parametric inner family is Lipschitz on the closed disc of radius `3 ρ / 4`. -/
private theorem param_slice_lip {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (G : SlowChargeInnerParam d r θ₀ α₀ room upper) {R : ℝ} {q z : ℂ}
    {w : ComplexSpace a} (hv : InnerValid θ₀ α₀ upper d r R q z) (hw : w ∈ room) {u u' : ℂ}
    (hu : u ∈ Metric.closedBall G.center (3 * G.radius / 4))
    (hu' : u' ∈ Metric.closedBall G.center (3 * G.radius / 4)) :
    ‖G.inner R q z w u - G.inner R q z w u'‖ ≤ 8 * G.gevrey / G.radius * ‖u - u'‖ := by
  have hv0 := hv
  obtain ⟨hq, hqR, hz, hcap⟩ := hv
  have hdiff : DifferentiableOn ℂ (fun v => G.inner R q z w v) (Metric.ball G.center G.radius) := by
    intro v hvb
    have hdom : (q, z, w, v) ∈ {p : ℂ × ℂ × ComplexSpace a × ℂ |
        p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧ ‖p.2.1‖ < 2 * r ∧
        p.2.2.1 ∈ room ∧ ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖ ∧
        p.2.2.2 ∈ Metric.ball G.center G.radius} := ⟨hq, hqR, hz, hw, hcap, hvb⟩
    have hA := G.inner_analytic R (q, z, w, v) hdom
    exact (hA.comp (f := fun x : ℂ => (q, z, w, x))
      (analyticAt_const.prod (analyticAt_const.prod
        (analyticAt_const.prod analyticAt_id)))).differentiableAt.differentiableWithinAt
  have hbd : ∀ v ∈ Metric.ball G.center G.radius, ‖G.inner R q z w v‖ ≤ G.gevrey :=
    fun v hvb => G.inner_bound R q z w v hv0 hw hvb
  exact comp_disc_lip G.radius_pos hdiff hbd hu hu'

/-- Geometric sums with ratio at most one half are at most two. -/
private theorem geom_sum_le_two {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 2) (n : ℕ) :
    ∑ i ∈ Finset.range n, τ ^ i ≤ 2 := by
  have h := geom_sum_mul τ n
  have hn : 0 ≤ τ ^ n := pow_nonneg h0 n
  have hS : 0 ≤ ∑ i ∈ Finset.range n, τ ^ i := Finset.sum_nonneg fun i _ => pow_nonneg h0 i
  nlinarith [mul_nonneg hS (by linarith : (0 : ℝ) ≤ 1 / 2 - τ)]

/-- A factorial is at most the power of any upper bound for its index. -/
private theorem factorial_le_pow_of_le {k N : ℕ} (h : k ≤ N) :
    (k.factorial : ℝ) ≤ (N : ℝ) ^ k := by
  have h1 : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
  have h2 : k ^ k ≤ N ^ k := Nat.pow_le_pow_left h k
  exact_mod_cast h1.trans h2

/-- The bound `(N + 1) ^ N ≤ e ^ (N + 1) N!`. -/
private theorem succ_pow_le_exp_mul_factorial (N : ℕ) :
    ((N : ℝ) + 1) ^ N ≤ Real.exp ((N : ℝ) + 1) * (N.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (x := (N : ℝ) + 1) (by positivity) (N + 1)
  have hf : ((N + 1).factorial : ℝ) = ((N : ℝ) + 1) * (N.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hfpos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  rw [hf, div_le_iff₀ (mul_pos hpos hfpos)] at h
  have hpow : ((N : ℝ) + 1) ^ (N + 1) = ((N : ℝ) + 1) ^ N * ((N : ℝ) + 1) := pow_succ _ _
  rw [hpow] at h
  refine le_of_mul_le_mul_right ?_ hpos
  calc ((N : ℝ) + 1) ^ N * ((N : ℝ) + 1)
      ≤ Real.exp ((N : ℝ) + 1) * (((N : ℝ) + 1) * (N.factorial : ℝ)) := h
    _ = Real.exp ((N : ℝ) + 1) * (N.factorial : ℝ) * ((N : ℝ) + 1) := by ring

/-- Cauchy's estimate for the `n`-th Taylor coefficient at `0` of a function that is differentiable on
the closed disc of radius `σ` and bounded there by `C`. -/
private theorem cauchy_iteratedDeriv_le {F : ℂ → ℂ} {σ C : ℝ} (n : ℕ) (hσ : 0 < σ)
    (hd : ∀ s : ℂ, ‖s‖ ≤ σ → DifferentiableAt ℂ F s) (hC : ∀ s : ℂ, ‖s‖ = σ → ‖F s‖ ≤ C) :
    ‖iteratedDeriv n F 0‖ ≤ n.factorial * C / σ ^ n := by
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hσ ⟨?_, ?_⟩ ?_
  · intro s hs
    exact (hd s (le_of_lt (mem_ball_zero_iff.mp hs))).differentiableWithinAt
  · rw [closure_ball (0 : ℂ) hσ.ne']
    intro s hs
    exact (hd s (mem_closedBall_zero_iff.mp hs)).continuousAt.continuousWithinAt
  · intro s hs
    exact hC s (mem_sphere_zero_iff_norm.mp hs)

/-- The `n`-th derivative in the first variable at `0` of a function of a pair is the derivative of the
joint map in the direction `(1, 0)`. -/
private theorem slice_iteratedDeriv_eq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (H : ℂ × P → ℂ) (U : Set (ℂ × P)) (hU : IsOpen U) (hH : AnalyticOnNhd ℂ H U) (n : ℕ)
    (p : P) (hp : ((0 : ℂ), p) ∈ U) :
    iteratedDeriv n (fun s : ℂ => H (s, p)) 0 =
      iteratedFDeriv ℂ n H ((0 : ℂ), p) (fun _ => ((1 : ℂ), (0 : P))) := by
  let L : ℂ →L[ℂ] ℂ × P := ContinuousLinearMap.inl ℂ ℂ P
  let c : ℂ × P := ((0 : ℂ), p)
  let f : ℂ × P → ℂ := fun z => H (z + c)
  let s : Set (ℂ × P) := (fun z => z + c) ⁻¹' U
  have hs : IsOpen s := hU.preimage (continuous_id.add continuous_const)
  have hfc : ContDiffOn ℂ n f s :=
    (hH.contDiffOn hU.uniqueDiffOn).comp ((contDiff_id.add contDiff_const).contDiffOn)
      (fun z hz => hz)
  have hLs : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  have hx : L 0 ∈ s := by
    simp only [s, Set.mem_preimage, map_zero, zero_add]
    simpa [c] using hp
  have key := ContinuousLinearMap.iteratedFDerivWithin_comp_right L hfc hs.uniqueDiffOn
    hLs.uniqueDiffOn hx (i := n) (by exact_mod_cast le_rfl)
  have hcomp : f ∘ L = fun t : ℂ => H (t, p) := by
    funext t
    simp [f, c, L]
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hcomp]
  rw [iteratedFDerivWithin_of_isOpen n hLs (show (0 : ℂ) ∈ L ⁻¹' s from hx)] at key
  rw [iteratedFDerivWithin_of_isOpen n hs hx] at key
  rw [key]
  have hshift := iteratedFDeriv_comp_add_right (𝕜 := ℂ) (f := H) n c (L 0)
  have hfun : (fun z => H (z + c)) = f := rfl
  rw [hfun] at hshift
  rw [hshift]
  simp [c, L]

/-- Evaluating a finite sum of `c l * 0 ^ l` gives the constant term. -/
private theorem sum_range_mul_zero_pow (f : ℕ → ℂ) (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), f l * (0 : ℂ) ^ l = f 0 := by
  rw [Finset.sum_range_succ']
  simp

/-- The first-variable derivative of order `n` at `0` of a function of a pair is analytic in the second
variable wherever the joint map is analytic at `(0, p)`. -/
private theorem analyticAt_slice_iteratedFDeriv {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (H : ℂ × P → ℂ) (n : ℕ) (p0 : P) (hH : AnalyticAt ℂ H ((0 : ℂ), p0)) :
    AnalyticAt ℂ (fun p : P => iteratedFDeriv ℂ n H ((0 : ℂ), p) (fun _ => ((1 : ℂ), (0 : P))))
      p0 := by
  have hA : AnalyticOnNhd ℂ H {x : ℂ × P | AnalyticAt ℂ H x} := fun x hx => hx
  have hI : AnalyticOnNhd ℂ (iteratedFDeriv ℂ n H) {x : ℂ × P | AnalyticAt ℂ H x} :=
    hA.iteratedFDeriv n
  have hI0 : AnalyticAt ℂ (iteratedFDeriv ℂ n H) ((0 : ℂ), p0) := hI _ hH
  have hinr : AnalyticAt ℂ (fun p : P => ((0 : ℂ), p)) p0 :=
    (ContinuousLinearMap.inr ℂ ℂ P).analyticAt p0
  have hcomp : AnalyticAt ℂ (fun p : P => iteratedFDeriv ℂ n H ((0 : ℂ), p)) p0 :=
    hI0.comp hinr
  have hev := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => ℂ × P) ℂ
    (fun _ => ((1 : ℂ), (0 : P)))).analyticAt (iteratedFDeriv ℂ n H ((0 : ℂ), p0))
  exact AnalyticAt.comp (f := fun p : P => iteratedFDeriv ℂ n H ((0 : ℂ), p)) (x := p0) hev hcomp

/-- The `n`-th Taylor coefficient in the first variable of a joint analytic map is analytic in the
second variable. -/
private theorem analyticAt_iteratedDeriv_slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (H : ℂ × P → ℂ) (n : ℕ) (p0 : P) (hH : AnalyticAt ℂ H ((0 : ℂ), p0)) :
    AnalyticAt ℂ (fun p : P => iteratedDeriv n (fun s : ℂ => H (s, p)) 0) p0 := by
  have hU : IsOpen {x : ℂ × P | AnalyticAt ℂ H x} := isOpen_analyticAt ℂ H
  have hA : AnalyticOnNhd ℂ H {x : ℂ × P | AnalyticAt ℂ H x} := fun x hx => hx
  have hV : IsOpen ((fun p : P => ((0 : ℂ), p)) ⁻¹' {x : ℂ × P | AnalyticAt ℂ H x}) :=
    hU.preimage (continuous_const.prodMk continuous_id)
  have hmem : p0 ∈ (fun p : P => ((0 : ℂ), p)) ⁻¹' {x : ℂ × P | AnalyticAt ℂ H x} := hH
  have hev : (fun p : P => iteratedDeriv n (fun s : ℂ => H (s, p)) 0) =ᶠ[nhds p0]
      (fun p : P => iteratedFDeriv ℂ n H ((0 : ℂ), p) (fun _ => ((1 : ℂ), (0 : P)))) := by
    filter_upwards [hV.mem_nhds hmem] with p hp
    exact slice_iteratedDeriv_eq H _ hU hA n p hp
  exact (analyticAt_slice_iteratedFDeriv H n p0 hH).congr hev.symm

/-- Cauchy's estimate for the `n`-th derivative at the centre of a disc, from a bound on its boundary circle. -/
private lemma inf_cauchy {g : ℂ → ℂ} {s M : ℝ} (n : ℕ) (hs : 0 < s)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 (2 * s)))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) s, ‖g z‖ ≤ M) :
    ‖iteratedDeriv n g 0‖ ≤ (n.factorial : ℝ) * M / s ^ n := by
  have hcl : closure (Metric.ball (0 : ℂ) s) ⊆ Metric.ball 0 (2 * s) :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hs
    ((hg.mono hcl).diffContOnCl) hM

/-- Taylor remainder of order `N` at the centre of a disc, on the half disc: the power series of a function
holomorphic on the double disc, with the coefficient bounds of `inf_cauchy`, is summed by a geometric series. -/
private lemma inf_taylor_rem {g : ℂ → ℂ} {s M : ℝ} (N : ℕ) (hs : 0 < s)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 (2 * s)))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) s, ‖g z‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ s / 2) :
    ‖g z - ∑ α ∈ Finset.range N, (iteratedDeriv α g 0 / (α.factorial : ℂ)) * z ^ α‖ ≤
      2 * M * (‖z‖ / s) ^ N := by
  have hpt : ((s : ℂ)) ∈ Metric.sphere (0 : ℂ) s := by
    simp [Metric.mem_sphere, abs_of_pos hs]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ hpt)
  have hθ0 : 0 ≤ ‖z‖ / s := div_nonneg (norm_nonneg z) hs.le
  have hθ2 : ‖z‖ / s ≤ 1 / 2 := by
    rw [div_le_iff₀ hs]; linarith
  have hzmem : z ∈ Metric.ball (0 : ℂ) (2 * s) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hsum := Complex.hasSum_taylorSeries_on_ball hg hzmem
  set a : ℕ → ℂ := fun n => ((n.factorial : ℂ))⁻¹ • (z - 0) ^ n • iteratedDeriv n g 0 with ha
  have hfin : ∑ α ∈ Finset.range N, (iteratedDeriv α g 0 / (α.factorial : ℂ)) * z ^ α =
      ∑ i ∈ Finset.range N, a i := by
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [ha, smul_eq_mul, sub_zero]
    ring
  have hterm : ∀ n : ℕ, ‖a n‖ ≤ M * (‖z‖ / s) ^ n := by
    intro n
    have hc := inf_cauchy n hs hg hM
    have hfac : (0 : ℝ) < n.factorial := by positivity
    simp only [ha, norm_smul, norm_pow, sub_zero, norm_inv, Complex.norm_natCast]
    have hnorm : ‖iteratedDeriv n g 0‖ ≤ (n.factorial : ℝ) * M / s ^ n := hc
    calc ((n.factorial : ℝ))⁻¹ * (‖z‖ ^ n * ‖iteratedDeriv n g 0‖)
        ≤ ((n.factorial : ℝ))⁻¹ * (‖z‖ ^ n * ((n.factorial : ℝ) * M / s ^ n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm (by positivity)) (by positivity)
      _ = M * (‖z‖ / s) ^ n := by
          rw [div_pow]
          field_simp
  have htail := (hasSum_nat_add_iff' N).mpr hsum
  have hgeo := (hasSum_geometric_of_lt_one hθ0 (by linarith : ‖z‖ / s < 1)).mul_left (M * (‖z‖ / s) ^ N)
  have hbd := htail.norm_le_of_bounded hgeo (fun n => by
    calc ‖a (n + N)‖ ≤ M * (‖z‖ / s) ^ (n + N) := hterm _
      _ = M * (‖z‖ / s) ^ N * (‖z‖ / s) ^ n := by ring)
  have hsub : g z - ∑ α ∈ Finset.range N, (iteratedDeriv α g 0 / (α.factorial : ℂ)) * z ^ α =
      g z - ∑ i ∈ Finset.range N, a i := by rw [hfin]
  rw [hsub]
  refine hbd.trans ?_
  have h2 : (1 - ‖z‖ / s)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hpow : 0 ≤ M * (‖z‖ / s) ^ N := mul_nonneg hM0 (pow_nonneg hθ0 N)
  calc M * (‖z‖ / s) ^ N * (1 - ‖z‖ / s)⁻¹ ≤ M * (‖z‖ / s) ^ N * 2 :=
        mul_le_mul_of_nonneg_left h2 hpow
    _ = 2 * M * (‖z‖ / s) ^ N := by ring

/-- Two functions holomorphic on a disc, whose difference is at most `K ‖s‖^(n+1)` near zero, have equal `n`-th
derivatives at zero. Cauchy's estimate on the circle of radius `R` gives `n! K R` for the `n`-th derivative of the
difference, and `R` tends to zero. -/
private theorem term_iteratedDeriv_eq_of_bound (F G : ℂ → ℂ) {δ K : ℝ} (hδ : 0 < δ)
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) δ)) (hG : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) δ))
    (n : ℕ) (hK : 0 ≤ K) (hb : ∀ s : ℂ, ‖s‖ < δ → ‖F s - G s‖ ≤ K * ‖s‖ ^ (n + 1)) :
    iteratedDeriv n F 0 = iteratedDeriv n G 0 := by
  have hFa : AnalyticOnNhd ℂ F (Metric.ball 0 δ) := hF.analyticOnNhd Metric.isOpen_ball
  have hGa : AnalyticOnNhd ℂ G (Metric.ball 0 δ) := hG.analyticOnNhd Metric.isOpen_ball
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) δ := Metric.mem_ball_self hδ
  have hsub : iteratedDeriv n (fun s => F s - G s) 0 = iteratedDeriv n F 0 - iteratedDeriv n G 0 :=
    iteratedDeriv_sub (hFa 0 h0).contDiffAt (hGa 0 h0).contDiffAt
  have hD : DifferentiableOn ℂ (fun s => F s - G s) (Metric.ball (0 : ℂ) δ) := hF.sub hG
  have hkey : ∀ R : ℝ, 0 < R → R < δ → ‖iteratedDeriv n (fun s => F s - G s) 0‖ ≤
      (n.factorial : ℝ) * K * R := by
    intro R hR hRδ
    have hsub' : closure (Metric.ball (0 : ℂ) R) ⊆ Metric.ball (0 : ℂ) δ :=
      (Metric.closure_ball_subset_closedBall).trans (Metric.closedBall_subset_ball hRδ)
    have hdc : DiffContOnCl ℂ (fun s => F s - G s) (Metric.ball (0 : ℂ) R) :=
      (hD.mono hsub').diffContOnCl
    have hC : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖F z - G z‖ ≤ K * R ^ (n + 1) := by
      intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      rw [← hz]
      exact hb z (by rw [hz]; exact hRδ)
    have hcau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hdc hC
    refine hcau.trans ?_
    have hRn : (0 : ℝ) < R ^ n := pow_pos hR n
    rw [div_le_iff₀ hRn]
    have hpow : K * R ^ (n + 1) = K * R * R ^ n := by ring
    rw [hpow]
    have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hfac hK, mul_nonneg (mul_nonneg hfac hK) (le_of_lt hR), hRn]
  have hzero : iteratedDeriv n (fun s => F s - G s) 0 = 0 := by
    by_contra hne
    have hpos : 0 < ‖iteratedDeriv n (fun s => F s - G s) 0‖ := norm_pos_iff.mpr hne
    set A : ℝ := (n.factorial : ℝ) * K with hA
    have hA0 : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) hK
    set ε : ℝ := ‖iteratedDeriv n (fun s => F s - G s) 0‖ / (A + 1) with hε
    have hε0 : 0 < ε := by positivity
    set R : ℝ := min (δ / 2) ε with hR
    have hR0 : 0 < R := lt_min (by linarith) hε0
    have hRδ : R < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hRε : R ≤ ε := min_le_right _ _
    have h1 := hkey R hR0 hRδ
    have h2 : A * R ≤ A * ε := mul_le_mul_of_nonneg_left hRε hA0
    have h3 : A * ε < ‖iteratedDeriv n (fun s => F s - G s) 0‖ := by
      rw [hε, mul_div_assoc']
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    have h4 : (n.factorial : ℝ) * K * R = A * R := by rw [hA]
    linarith
  rw [hsub] at hzero
  exact sub_eq_zero.mp hzero

/-- `(1/2)^J ≤ exp(-J/2)`. -/
private theorem term_half_pow_le (J : ℕ) : (1 / 2 : ℝ) ^ J ≤ Real.exp (-((J : ℝ) / 2)) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (-((J : ℝ) / 2)) = (Real.exp (-(1 / 2))) ^ J := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [h2]
  exact pow_le_pow_left₀ (by norm_num) h1 J

/-- Truncation of the inner formal series in the small variable `s`. -/
private def compHTrunc {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (H : SlowChargeInner d r θ₀ α₀ room upper) (J : ℕ) (z : ℂ) (w : ComplexSpace a) (s : ℂ) : ℂ :=
  ∑ l ∈ Finset.range J, H.innerFormal l z w * s ^ l

/-- Truncation of the composed formal series, with the inner series truncated at the same order. -/
private def compPoly {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) (H : SlowChargeInner d r θ₀ α₀ room upper)
    (J : ℕ) (z : ℂ) (w : ComplexSpace a) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range J, G.innerFormal j z w (compHTrunc H J z w s) * s ^ j

/-- Coefficient of `s ^ k` in the composed truncation of order `k + 1`. -/
private def compCoeff {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) (H : SlowChargeInner d r θ₀ α₀ room upper)
    (k : ℕ) (z : ℂ) (w : ComplexSpace a) : ℂ :=
  iteratedDeriv k (fun s : ℂ => compPoly G H (k + 1) z w s) 0 / (k.factorial : ℂ)

private theorem compHTrunc_zero {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (H : SlowChargeInner d r θ₀ α₀ room upper) {J : ℕ} (hJ : 1 ≤ J)
    (z : ℂ) (w : ComplexSpace a) :
    compHTrunc H J z w 0 = H.innerFormal 0 z w := by
  have hJ' : J = (J - 1) + 1 := by omega
  simp only [compHTrunc]
  rw [hJ']
  simpa using sum_range_mul_zero_pow (fun l => H.innerFormal l z w) (J - 1)

private theorem compHTrunc_sub_le {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (H : SlowChargeInner d r θ₀ α₀ room upper) {g0 : ℝ} (hg0 : 0 ≤ g0)
    (hgH : H.gevrey ≤ g0) {J : ℕ} (hJ : 1 ≤ J) {z : ℂ} (hz : ‖z‖ < H.formalRadius)
    {w : ComplexSpace a} (hw : w ∈ room) {s : ℂ}
    (hτ : ‖s‖ * g0 * (J : ℝ) ≤ 1 / 2) :
    ‖compHTrunc H J z w s - H.innerFormal 0 z w‖ ≤ 2 * g0 * (‖s‖ * g0 * (J : ℝ)) := by
  set τ : ℝ := ‖s‖ * g0 * (J : ℝ) with hτdef
  have hτ0 : 0 ≤ τ := by
    rw [hτdef]
    positivity
  have hτle : τ ≤ 1 / 2 := by rwa [hτdef]
  have hsplit : compHTrunc H J z w s =
      ∑ l ∈ Finset.range (J - 1), H.innerFormal (l + 1) z w * s ^ (l + 1) + H.innerFormal 0 z w := by
    have hJ' : J = (J - 1) + 1 := by omega
    simp only [compHTrunc]
    rw [hJ', Finset.sum_range_succ']
    simp
  have hsub : compHTrunc H J z w s - H.innerFormal 0 z w =
      ∑ l ∈ Finset.range (J - 1), H.innerFormal (l + 1) z w * s ^ (l + 1) := by
    rw [hsplit]
    abel
  rw [hsub]
  have hterm : ∀ l ∈ Finset.range (J - 1),
      ‖H.innerFormal (l + 1) z w * s ^ (l + 1)‖ ≤ g0 * τ ^ (l + 1) := by
    intro l hl
    have hlJ : l + 1 ≤ J := by
      have := Finset.mem_range.mp hl
      omega
    rw [norm_mul, norm_pow]
    have hb0 := H.innerFormal_bound (l + 1) z w hz hw
    have hgp : H.gevrey ^ (l + 1 + 1) ≤ g0 ^ (l + 1 + 1) :=
      pow_le_pow_left₀ (by linarith [H.one_le_gevrey]) hgH _
    have hfac : ((l + 1).factorial : ℝ) ≤ (J : ℝ) ^ (l + 1) :=
      factorial_le_pow_of_le hlJ
    have hpow : g0 ^ (l + 1 + 1) = g0 * g0 ^ (l + 1) := by
      rw [show l + 1 + 1 = (l + 1) + 1 by omega, pow_succ, mul_comm]
    calc ‖H.innerFormal (l + 1) z w‖ * ‖s‖ ^ (l + 1)
        ≤ (H.gevrey ^ (l + 1 + 1) * ((l + 1).factorial : ℝ)) * ‖s‖ ^ (l + 1) :=
          mul_le_mul_of_nonneg_right hb0 (pow_nonneg (norm_nonneg _) _)
      _ ≤ (g0 ^ (l + 1 + 1) * ((l + 1).factorial : ℝ)) * ‖s‖ ^ (l + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgp (Nat.cast_nonneg _))
            (pow_nonneg (norm_nonneg _) _)
      _ ≤ (g0 ^ (l + 1 + 1) * (J : ℝ) ^ (l + 1)) * ‖s‖ ^ (l + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (pow_nonneg hg0 _))
            (pow_nonneg (norm_nonneg _) _)
      _ = g0 * (g0 * (J : ℝ) * ‖s‖) ^ (l + 1) := by
          rw [hpow]
          ring
      _ = g0 * τ ^ (l + 1) := by
          have hcomm : g0 * (J : ℝ) * ‖s‖ = ‖s‖ * g0 * (J : ℝ) := by ring
          rw [hcomm, ← hτdef]
  calc ‖∑ l ∈ Finset.range (J - 1), H.innerFormal (l + 1) z w * s ^ (l + 1)‖
      ≤ ∑ l ∈ Finset.range (J - 1), ‖H.innerFormal (l + 1) z w * s ^ (l + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ Finset.range (J - 1), g0 * τ ^ (l + 1) := Finset.sum_le_sum hterm
    _ = g0 * τ * ∑ l ∈ Finset.range (J - 1), τ ^ l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ ≤ g0 * τ * 2 := mul_le_mul_of_nonneg_left (geom_sum_le_two hτ0 hτle _) (mul_nonneg hg0 hτ0)
    _ = 2 * g0 * τ := by ring

private theorem compHTrunc_closedBall {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (G : SlowChargeInnerParam d r θ₀ α₀ room upper)
    (H : SlowChargeInner d r θ₀ α₀ room upper) {g0 c0 : ℝ} (hg0 : 0 ≤ g0) (hgH : H.gevrey ≤ g0)
    (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hc0ρ : 2 * g0 * c0 ≤ G.radius / 4) {J : ℕ} (hJ : 1 ≤ J)
    {z : ℂ} (hz : ‖z‖ < H.formalRadius) {w : ComplexSpace a} (hw : w ∈ room)
    (h0 : ‖H.innerFormal 0 z w - G.center‖ ≤ G.radius / 2) {s : ℂ}
    (hτ : ‖s‖ * g0 * (J : ℝ) ≤ c0) :
    compHTrunc H J z w s ∈ Metric.closedBall G.center (3 * G.radius / 4) := by
  have hτh : ‖s‖ * g0 * (J : ℝ) ≤ 1 / 2 := le_trans hτ hc0h
  have htail := compHTrunc_sub_le H hg0 hgH hJ hz hw hτh
  have hτ0 : 0 ≤ ‖s‖ * g0 * (J : ℝ) := by positivity
  have hdisc : 2 * g0 * (‖s‖ * g0 * (J : ℝ)) ≤ G.radius / 4 := by
    have hmul : 2 * g0 * (‖s‖ * g0 * (J : ℝ)) ≤ 2 * g0 * c0 :=
      mul_le_mul_of_nonneg_left hτ (mul_nonneg (by norm_num) hg0)
    exact hmul.trans hc0ρ
  rw [Metric.mem_closedBall, dist_eq_norm]
  calc ‖compHTrunc H J z w s - G.center‖
      ≤ ‖compHTrunc H J z w s - H.innerFormal 0 z w‖ + ‖H.innerFormal 0 z w - G.center‖ := by
        have : compHTrunc H J z w s - G.center =
            (compHTrunc H J z w s - H.innerFormal 0 z w) + (H.innerFormal 0 z w - G.center) := by abel
        rw [this]
        exact norm_add_le _ _
    _ ≤ 2 * g0 * (‖s‖ * g0 * (J : ℝ)) + G.radius / 2 := add_le_add htail h0
    _ ≤ G.radius / 4 + G.radius / 2 := by linarith
    _ = 3 * G.radius / 4 := by ring

private theorem comp_innerFormal_lip {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (G : SlowChargeInnerParam d r θ₀ α₀ room upper) (j : ℕ) {z : ℂ}
    {w : ComplexSpace a} (hz : ‖z‖ < G.formalRadius) (hw : w ∈ room) {M : ℝ}
    (hM : ∀ u ∈ Metric.ball G.center G.radius, ‖G.innerFormal j z w u‖ ≤ M) {u u' : ℂ}
    (hu : u ∈ Metric.closedBall G.center (3 * G.radius / 4))
    (hu' : u' ∈ Metric.closedBall G.center (3 * G.radius / 4)) :
    ‖G.innerFormal j z w u - G.innerFormal j z w u'‖ ≤ 8 * M / G.radius * ‖u - u'‖ := by
  have hdiff : DifferentiableOn ℂ (fun v => G.innerFormal j z w v)
      (Metric.ball G.center G.radius) := by
    intro v hv
    have hA := G.innerFormal_analytic j (z, w, v)
      (Set.mk_mem_prod (mem_ball_zero_iff.mpr hz) (Set.mk_mem_prod hw hv))
    exact (hA.comp (f := fun x : ℂ => (z, w, x))
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).differentiableAt.differentiableWithinAt
  exact comp_disc_lip G.radius_pos hdiff hM hu hu'

private theorem comp_formal_norm {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (G : SlowChargeInnerParam d r θ₀ α₀ room upper) {g0 : ℝ} (hg0 : 0 ≤ g0)
    (hgG : G.gevrey ≤ g0) (j : ℕ) {z : ℂ} {w : ComplexSpace a} (hz : ‖z‖ < G.formalRadius)
    (hw : w ∈ room) {u : ℂ} (hu : u ∈ Metric.ball G.center G.radius) :
    ‖G.innerFormal j z w u‖ ≤ g0 ^ (j + 1) * (j.factorial : ℝ) := by
  have hb := G.innerFormal_bound j z w u hz hw hu
  have hgp : G.gevrey ^ (j + 1) ≤ g0 ^ (j + 1) :=
    pow_le_pow_left₀ (by linarith [G.one_le_gevrey]) hgG _
  exact hb.trans (mul_le_mul_of_nonneg_right hgp (Nat.cast_nonneg _))

private theorem compPoly_norm_le {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (G : SlowChargeInnerParam d r θ₀ α₀ room upper)
    (H : SlowChargeInner d r θ₀ α₀ room upper) {g0 c0 : ℝ} (hg0 : 0 ≤ g0) (hgG : G.gevrey ≤ g0)
    (hgH : H.gevrey ≤ g0) (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hc0ρ : 2 * g0 * c0 ≤ G.radius / 4)
    {J : ℕ} (hJ : 1 ≤ J) {z : ℂ} (hzG : ‖z‖ < G.formalRadius) (hzH : ‖z‖ < H.formalRadius)
    {w : ComplexSpace a} (hw : w ∈ room) (h0 : ‖H.innerFormal 0 z w - G.center‖ ≤ G.radius / 2)
    {s : ℂ} (hτ : ‖s‖ * g0 * (J : ℝ) ≤ c0) :
    ‖compPoly G H J z w s‖ ≤ 2 * g0 := by
  have hcl := compHTrunc_closedBall G H hg0 hgH hc0 hc0h hc0ρ hJ hzH hw h0 hτ
  have hu : compHTrunc H J z w s ∈ Metric.ball G.center G.radius := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hcl
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hcl (by linarith [G.radius_pos])
  set τ : ℝ := ‖s‖ * g0 * (J : ℝ) with hτdef
  have hτ0 : 0 ≤ τ := by rw [hτdef]; positivity
  have hτh : τ ≤ 1 / 2 := by
    rw [hτdef]
    exact le_trans hτ hc0h
  have hgj : ∀ j : ℕ, 0 ≤ g0 ^ (j + 1) * (j.factorial : ℝ) :=
    fun j => mul_nonneg (pow_nonneg hg0 _) (Nat.cast_nonneg _)
  have hterm : ∀ j ∈ Finset.range J,
      ‖G.innerFormal j z w (compHTrunc H J z w s) * s ^ j‖ ≤ g0 * τ ^ j := by
    intro j hj
    have hjJ : j ≤ J := by have := Finset.mem_range.mp hj; omega
    rw [norm_mul, norm_pow]
    have hO := comp_formal_norm G hg0 hgG j hzG hw hu
    have hfac : (j.factorial : ℝ) ≤ (J : ℝ) ^ j := factorial_le_pow_of_le hjJ
    calc ‖G.innerFormal j z w (compHTrunc H J z w s)‖ * ‖s‖ ^ j
        ≤ (g0 ^ (j + 1) * (j.factorial : ℝ)) * ‖s‖ ^ j :=
          mul_le_mul_of_nonneg_right hO (pow_nonneg (norm_nonneg _) _)
      _ ≤ (g0 ^ (j + 1) * (J : ℝ) ^ j) * ‖s‖ ^ j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (pow_nonneg hg0 _))
            (pow_nonneg (norm_nonneg _) _)
      _ = g0 * (g0 * (J : ℝ) * ‖s‖) ^ j := by
          have hpow : g0 ^ (j + 1) = g0 * g0 ^ j := by
            rw [← pow_succ']
          rw [hpow]
          ring
      _ = g0 * τ ^ j := by
          have hcomm : g0 * (J : ℝ) * ‖s‖ = ‖s‖ * g0 * (J : ℝ) := by ring
          rw [hcomm, ← hτdef]
  have hgτ : 0 ≤ g0 * τ := mul_nonneg hg0 hτ0
  simp only [compPoly]
  calc ‖∑ j ∈ Finset.range J, G.innerFormal j z w (compHTrunc H J z w s) * s ^ j‖
      ≤ ∑ j ∈ Finset.range J, ‖G.innerFormal j z w (compHTrunc H J z w s) * s ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range J, g0 * τ ^ j := Finset.sum_le_sum hterm
    _ = g0 * ∑ j ∈ Finset.range J, τ ^ j := by rw [Finset.mul_sum]
    _ ≤ g0 * 2 := mul_le_mul_of_nonneg_left (geom_sum_le_two hτ0 hτh _) hg0
    _ = 2 * g0 := by ring

private theorem compPoly_analyticAt_s {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (G : SlowChargeInnerParam d r θ₀ α₀ room upper)
    (H : SlowChargeInner d r θ₀ α₀ room upper) {J : ℕ} {z : ℂ} {w : ComplexSpace a} {s : ℂ}
    (hz : ‖z‖ < G.formalRadius) (hw : w ∈ room)
    (hu : compHTrunc H J z w s ∈ Metric.ball G.center G.radius) :
    AnalyticAt ℂ (fun s' : ℂ => compPoly G H J z w s') s := by
  have htrunc : AnalyticAt ℂ (fun s' : ℂ => compHTrunc H J z w s') s := by
    simp only [compHTrunc]
    exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (analyticAt_id.pow l)
  have harg : AnalyticAt ℂ (fun s' : ℂ => (z, w, compHTrunc H J z w s')) s :=
    analyticAt_const.prod (analyticAt_const.prod htrunc)
  simp only [compPoly]
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  have hG := G.innerFormal_analytic j (z, w, compHTrunc H J z w s)
    (Set.mk_mem_prod (mem_ball_zero_iff.mpr hz) (Set.mk_mem_prod hw hu))
  exact ((hG.comp (f := fun s' : ℂ => (z, w, compHTrunc H J z w s')) harg).mul
    (analyticAt_id.pow j))

private theorem compPoly_joint_analyticAt {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (G : SlowChargeInnerParam d r θ₀ α₀ room upper)
    (H : SlowChargeInner d r θ₀ α₀ room upper)
    (hmem0 : ∀ (z : ℂ) (w : ComplexSpace a), ‖z‖ < min G.formalRadius H.formalRadius → w ∈ room →
      ‖H.innerFormal 0 z w - G.center‖ ≤ G.radius / 2)
    (k : ℕ) {z : ℂ} {w : ComplexSpace a}
    (hz : ‖z‖ < min G.formalRadius H.formalRadius) (hw : w ∈ room) :
    AnalyticAt ℂ (fun x : ℂ × (ℂ × ComplexSpace a) => compPoly G H (k + 1) x.2.1 x.2.2 x.1)
      ((0 : ℂ), (z, w)) := by
  set x0 : ℂ × (ℂ × ComplexSpace a) := ((0 : ℂ), (z, w))
  have hzG : ‖z‖ < G.formalRadius := lt_of_lt_of_le hz (min_le_left _ _)
  have hzH : ‖z‖ < H.formalRadius := lt_of_lt_of_le hz (min_le_right _ _)
  have hhalf : ‖H.innerFormal 0 z w - G.center‖ ≤ G.radius / 2 := hmem0 z w hz hw
  have hball0 : H.innerFormal 0 z w ∈ Metric.ball G.center G.radius := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hhalf (by linarith [G.radius_pos])
  have hzero : compHTrunc H (k + 1) z w 0 = H.innerFormal 0 z w :=
    compHTrunc_zero H (by omega) z w
  have hzpt : AnalyticAt ℂ (fun x : ℂ × (ℂ × ComplexSpace a) => x.2.1) x0 :=
    analyticAt_fst.comp analyticAt_snd
  have hwpt : AnalyticAt ℂ (fun x : ℂ × (ℂ × ComplexSpace a) => x.2.2) x0 :=
    analyticAt_snd.comp analyticAt_snd
  have hzw : AnalyticAt ℂ (fun x : ℂ × (ℂ × ComplexSpace a) => (x.2.1, x.2.2)) x0 :=
    hzpt.prod hwpt
  have htrunc : AnalyticAt ℂ (fun x : ℂ × (ℂ × ComplexSpace a) =>
      compHTrunc H (k + 1) x.2.1 x.2.2 x.1) x0 := by
    simp only [compHTrunc]
    refine Finset.analyticAt_fun_sum _ fun l _ => ?_
    have hH := H.innerFormal_analytic l (z, w) (Set.mk_mem_prod (mem_ball_zero_iff.mpr hzH) hw)
    exact ((hH.comp (f := fun x : ℂ × (ℂ × ComplexSpace a) => (x.2.1, x.2.2)) hzw).mul
      (analyticAt_fst.pow l))
  have harg : AnalyticAt ℂ (fun x : ℂ × (ℂ × ComplexSpace a) =>
      (x.2.1, x.2.2, compHTrunc H (k + 1) x.2.1 x.2.2 x.1)) x0 :=
    hzpt.prod (hwpt.prod htrunc)
  have hval : (z, w, compHTrunc H (k + 1) z w 0) = (z, w, H.innerFormal 0 z w) := by
    simp [hzero]
  simp only [compPoly]
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  have hG := G.innerFormal_analytic j (z, w, compHTrunc H (k + 1) z w 0)
    (by rw [hval]; exact Set.mk_mem_prod (mem_ball_zero_iff.mpr hzG) (Set.mk_mem_prod hw hball0))
  exact ((hG.comp (f := fun x : ℂ × (ℂ × ComplexSpace a) =>
      (x.2.1, x.2.2, compHTrunc H (k + 1) x.2.1 x.2.2 x.1)) harg).mul (analyticAt_fst.pow j))

private theorem compHTrunc_diff_le {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (H : SlowChargeInner d r θ₀ α₀ room upper) {g0 : ℝ} (hg0 : 0 ≤ g0)
    (hgH : H.gevrey ≤ g0) {z : ℂ} (hz : ‖z‖ < H.formalRadius) {w : ComplexSpace a} (hw : w ∈ room)
    {N n : ℕ} (hn : n + 1 ≤ N) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    ‖compHTrunc H N z w s - compHTrunc H (n + 1) z w s‖ ≤
      (∑ l ∈ Finset.range N, g0 ^ (l + 1) * (l.factorial : ℝ)) * ‖s‖ ^ (n + 1) := by
  simp only [compHTrunc]
  rw [← Finset.sum_range_add_sum_Ico _ hn, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ l ∈ Finset.Ico (n + 1) N, ‖H.innerFormal l z w * s ^ l‖
      ≤ ∑ l ∈ Finset.Ico (n + 1) N, g0 ^ (l + 1) * (l.factorial : ℝ) * ‖s‖ ^ (n + 1) := by
        refine Finset.sum_le_sum fun l hl => ?_
        rw [Finset.mem_Ico] at hl
        rw [norm_mul, norm_pow]
        have hb0 := H.innerFormal_bound l z w hz hw
        have hgp : H.gevrey ^ (l + 1) ≤ g0 ^ (l + 1) :=
          pow_le_pow_left₀ (by linarith [H.one_le_gevrey]) hgH _
        have hb : ‖H.innerFormal l z w‖ ≤ g0 ^ (l + 1) * (l.factorial : ℝ) :=
          hb0.trans (mul_le_mul_of_nonneg_right hgp (Nat.cast_nonneg _))
        have hp : ‖s‖ ^ l ≤ ‖s‖ ^ (n + 1) := pow_le_pow_of_le_one (norm_nonneg _) hs hl.1
        exact mul_le_mul hb hp (pow_nonneg (norm_nonneg _) _)
          (mul_nonneg (pow_nonneg hg0 _) (Nat.cast_nonneg _))
    _ ≤ ∑ l ∈ Finset.range N, g0 ^ (l + 1) * (l.factorial : ℝ) * ‖s‖ ^ (n + 1) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ =>
          mul_nonneg (mul_nonneg (pow_nonneg hg0 _) (Nat.cast_nonneg _)) (pow_nonneg (norm_nonneg _) _)
        intro l hl
        rw [Finset.mem_Ico] at hl
        rw [Finset.mem_range]
        omega
    _ = (∑ l ∈ Finset.range N, g0 ^ (l + 1) * (l.factorial : ℝ)) * ‖s‖ ^ (n + 1) := by
        rw [← Finset.sum_mul]

private theorem compPoly_diff_le {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (G : SlowChargeInnerParam d r θ₀ α₀ room upper)
    (H : SlowChargeInner d r θ₀ α₀ room upper) {g0 c0 : ℝ} (hg0 : 0 ≤ g0) (hg1 : 1 ≤ g0)
    (hgG : G.gevrey ≤ g0) (hgH : H.gevrey ≤ g0) (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2)
    (hc0ρ : 2 * g0 * c0 ≤ G.radius / 4) {z : ℂ} (hzG : ‖z‖ < G.formalRadius)
    (hzH : ‖z‖ < H.formalRadius) {w : ComplexSpace a} (hw : w ∈ room)
    (h0 : ‖H.innerFormal 0 z w - G.center‖ ≤ G.radius / 2) {N n : ℕ} (hN : 1 ≤ N)
    (hn : n + 1 ≤ N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, ‖s‖ < c0 / (g0 * (N : ℝ)) →
      ‖compPoly G H N z w s - compPoly G H (n + 1) z w s‖ ≤ K * ‖s‖ ^ (n + 1) := by
  set A : ℝ := ∑ l ∈ Finset.range N, g0 ^ (l + 1) * (l.factorial : ℝ)
  set Mj : ℕ → ℝ := fun j => g0 ^ (j + 1) * (j.factorial : ℝ)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun l _ => mul_nonneg (pow_nonneg hg0 _) (Nat.cast_nonneg _)
  have hM0 : ∀ j, 0 ≤ Mj j := fun j => mul_nonneg (pow_nonneg hg0 _) (Nat.cast_nonneg _)
  have hρ : 0 < G.radius := G.radius_pos
  refine ⟨∑ j ∈ Finset.range (n + 1), 8 * Mj j / G.radius * A + ∑ j ∈ Finset.range N, Mj j, ?_, ?_⟩
  · have h1 : 0 ≤ ∑ j ∈ Finset.range (n + 1), 8 * Mj j / G.radius * A :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (hM0 j)) hρ.le) hA0
    have h2 : 0 ≤ ∑ j ∈ Finset.range N, Mj j := Finset.sum_nonneg fun j _ => hM0 j
    linarith
  intro s hs
  have hgpos : 0 < g0 := lt_of_lt_of_le one_pos hg1
  have hδle : c0 / (g0 * (N : ℝ)) ≤ c0 := by
    have hNpos : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact div_le_self hc0.le (by nlinarith [hg1, hNpos])
  have hs1 : ‖s‖ ≤ 1 := by
    have : ‖s‖ < c0 := lt_of_lt_of_le hs hδle
    linarith [hc0h]
  have hτN : ‖s‖ * g0 * (N : ℝ) ≤ c0 := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hden : 0 < g0 * (N : ℝ) := mul_pos hgpos hNpos
    have hs' : ‖s‖ ≤ c0 / (g0 * (N : ℝ)) := hs.le
    rw [le_div_iff₀ hden] at hs'
    simpa [mul_assoc] using hs'
  have hτn : ‖s‖ * g0 * ((n + 1 : ℕ) : ℝ) ≤ c0 := by
    have hle : ((n + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
    have hmul : ‖s‖ * g0 * ((n + 1 : ℕ) : ℝ) ≤ ‖s‖ * g0 * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hle (mul_nonneg (norm_nonneg _) hg0)
    exact hmul.trans hτN
  have hclN := compHTrunc_closedBall G H hg0 hgH hc0 hc0h hc0ρ hN hzH hw h0 hτN
  have hcln := compHTrunc_closedBall G H hg0 hgH hc0 hc0h hc0ρ (by omega : 1 ≤ n + 1)
    hzH hw h0 hτn
  have hball : ∀ {t : ℂ}, t ∈ Metric.closedBall G.center (3 * G.radius / 4) →
      t ∈ Metric.ball G.center G.radius := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm] at ht
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt ht (by linarith)
  have hbound : ∀ j : ℕ, ∀ u ∈ Metric.ball G.center G.radius,
      ‖G.innerFormal j z w u‖ ≤ Mj j := fun j u hu => by
    simpa [Mj] using comp_formal_norm G hg0 hgG j hzG hw hu
  have hdec : compPoly G H N z w s - compPoly G H (n + 1) z w s =
      ∑ j ∈ Finset.range (n + 1),
        (G.innerFormal j z w (compHTrunc H N z w s) -
          G.innerFormal j z w (compHTrunc H (n + 1) z w s)) * s ^ j +
        ∑ j ∈ Finset.Ico (n + 1) N, G.innerFormal j z w (compHTrunc H N z w s) * s ^ j := by
    have hsum := Finset.sum_range_add_sum_Ico
      (fun j => G.innerFormal j z w (compHTrunc H N z w s) * s ^ j) hn
    simp only [compPoly] at hsum ⊢
    rw [← hsum]
    have hsub : ∑ j ∈ Finset.range (n + 1), G.innerFormal j z w (compHTrunc H N z w s) * s ^ j -
        ∑ j ∈ Finset.range (n + 1),
          G.innerFormal j z w (compHTrunc H (n + 1) z w s) * s ^ j =
        ∑ j ∈ Finset.range (n + 1),
          (G.innerFormal j z w (compHTrunc H N z w s) -
            G.innerFormal j z w (compHTrunc H (n + 1) z w s)) * s ^ j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hrearr : (∑ j ∈ Finset.range (n + 1), G.innerFormal j z w (compHTrunc H N z w s) * s ^ j +
        ∑ j ∈ Finset.Ico (n + 1) N, G.innerFormal j z w (compHTrunc H N z w s) * s ^ j) -
        ∑ j ∈ Finset.range (n + 1), G.innerFormal j z w (compHTrunc H (n + 1) z w s) * s ^ j =
        (∑ j ∈ Finset.range (n + 1), G.innerFormal j z w (compHTrunc H N z w s) * s ^ j -
          ∑ j ∈ Finset.range (n + 1), G.innerFormal j z w (compHTrunc H (n + 1) z w s) * s ^ j) +
        ∑ j ∈ Finset.Ico (n + 1) N, G.innerFormal j z w (compHTrunc H N z w s) * s ^ j := by abel
    rw [hrearr, hsub]
  rw [hdec]
  refine (norm_add_le _ _).trans ?_
  have hdiffT : ‖compHTrunc H N z w s - compHTrunc H (n + 1) z w s‖ ≤ A * ‖s‖ ^ (n + 1) := by
    simpa [A] using compHTrunc_diff_le H hg0 hgH hzH hw hn hs1
  have hpart1 : ‖∑ j ∈ Finset.range (n + 1),
      (G.innerFormal j z w (compHTrunc H N z w s) -
        G.innerFormal j z w (compHTrunc H (n + 1) z w s)) * s ^ j‖ ≤
      ∑ j ∈ Finset.range (n + 1), 8 * Mj j / G.radius * A * ‖s‖ ^ (n + 1) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow]
    have hL := comp_innerFormal_lip G j hzG hw (hbound j) hclN hcln
    have hLs : ‖G.innerFormal j z w (compHTrunc H N z w s) -
        G.innerFormal j z w (compHTrunc H (n + 1) z w s)‖ ≤
        8 * Mj j / G.radius * (A * ‖s‖ ^ (n + 1)) := by
      calc _ ≤ 8 * Mj j / G.radius * ‖compHTrunc H N z w s - compHTrunc H (n + 1) z w s‖ := hL
        _ ≤ 8 * Mj j / G.radius * (A * ‖s‖ ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left hdiffT
              (div_nonneg (mul_nonneg (by norm_num) (hM0 j)) hρ.le)
    have hpj : ‖s‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hs1
    calc ‖G.innerFormal j z w (compHTrunc H N z w s) -
          G.innerFormal j z w (compHTrunc H (n + 1) z w s)‖ * ‖s‖ ^ j
        ≤ 8 * Mj j / G.radius * (A * ‖s‖ ^ (n + 1)) * ‖s‖ ^ j :=
          mul_le_mul_of_nonneg_right hLs (pow_nonneg (norm_nonneg _) _)
      _ ≤ 8 * Mj j / G.radius * (A * ‖s‖ ^ (n + 1)) * 1 :=
          mul_le_mul_of_nonneg_left hpj
            (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (hM0 j)) hρ.le)
              (mul_nonneg hA0 (pow_nonneg (norm_nonneg _) _)))
      _ = 8 * Mj j / G.radius * A * ‖s‖ ^ (n + 1) := by ring
  have hpart2 : ‖∑ j ∈ Finset.Ico (n + 1) N,
      G.innerFormal j z w (compHTrunc H N z w s) * s ^ j‖ ≤
      (∑ j ∈ Finset.range N, Mj j) * ‖s‖ ^ (n + 1) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.Ico (n + 1) N, ‖G.innerFormal j z w (compHTrunc H N z w s) * s ^ j‖
        ≤ ∑ j ∈ Finset.Ico (n + 1) N, Mj j * ‖s‖ ^ (n + 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          rw [norm_mul, norm_pow]
          have hO := hbound j _ (hball hclN)
          have hp : ‖s‖ ^ j ≤ ‖s‖ ^ (n + 1) := pow_le_pow_of_le_one (norm_nonneg _) hs1 hj.1
          exact mul_le_mul hO hp (pow_nonneg (norm_nonneg _) _) (hM0 j)
      _ = (∑ j ∈ Finset.Ico (n + 1) N, Mj j) * ‖s‖ ^ (n + 1) := by rw [← Finset.sum_mul]
      _ ≤ (∑ j ∈ Finset.range N, Mj j) * ‖s‖ ^ (n + 1) := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) _)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj => by rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega)
            (fun j _ _ => hM0 j)
  calc _ ≤ (∑ j ∈ Finset.range (n + 1), 8 * Mj j / G.radius * A * ‖s‖ ^ (n + 1)) +
        (∑ j ∈ Finset.range N, Mj j) * ‖s‖ ^ (n + 1) := add_le_add hpart1 hpart2
    _ = (∑ j ∈ Finset.range (n + 1), 8 * Mj j / G.radius * A + ∑ j ∈ Finset.range N, Mj j) *
          ‖s‖ ^ (n + 1) := by
        simp only [Finset.sum_mul, add_mul]

private theorem compPoly_deriv_eq {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (G : SlowChargeInnerParam d r θ₀ α₀ room upper)
    (H : SlowChargeInner d r θ₀ α₀ room upper) {g0 c0 : ℝ} (hg0 : 0 ≤ g0) (hg1 : 1 ≤ g0)
    (hgG : G.gevrey ≤ g0) (hgH : H.gevrey ≤ g0) (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2)
    (hc0ρ : 2 * g0 * c0 ≤ G.radius / 4) {z : ℂ} (hzG : ‖z‖ < G.formalRadius)
    (hzH : ‖z‖ < H.formalRadius) {w : ComplexSpace a} (hw : w ∈ room)
    (h0 : ‖H.innerFormal 0 z w - G.center‖ ≤ G.radius / 2) {N n : ℕ} (hN : 1 ≤ N)
    (hn : n + 1 ≤ N) :
    iteratedDeriv n (fun s : ℂ => compPoly G H N z w s) 0 =
      iteratedDeriv n (fun s : ℂ => compPoly G H (n + 1) z w s) 0 := by
  have hgpos : 0 < g0 := lt_of_lt_of_le one_pos hg1
  obtain ⟨K, hK, hb⟩ := compPoly_diff_le G H hg0 hg1 hgG hgH hc0 hc0h hc0ρ hzG hzH hw h0 hN hn
  set δ : ℝ := c0 / (g0 * (N : ℝ))
  have hδ : 0 < δ := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    exact div_pos hc0 (mul_pos hgpos hNpos)
  have hball_of : ∀ {J : ℕ} {s : ℂ}, 1 ≤ J → ‖s‖ * g0 * (J : ℝ) ≤ c0 →
      compHTrunc H J z w s ∈ Metric.ball G.center G.radius := by
    intro J s hJ hτ
    have hcl := compHTrunc_closedBall G H hg0 hgH hc0 hc0h hc0ρ hJ hzH hw h0 hτ
    rw [Metric.mem_closedBall, dist_eq_norm] at hcl
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hcl (by linarith [G.radius_pos])
  have hF : DifferentiableOn ℂ (fun s : ℂ => compPoly G H N z w s) (Metric.ball 0 δ) := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hden : 0 < g0 * (N : ℝ) := mul_pos hgpos hNpos
    have hle : ‖s‖ * g0 * (N : ℝ) ≤ c0 := by
      have hs' : ‖s‖ ≤ δ := hs.le
      rw [le_div_iff₀ hden] at hs'
      simpa [δ, mul_assoc] using hs'
    exact (compPoly_analyticAt_s G H hzG hw (hball_of hN hle)).differentiableAt.differentiableWithinAt
  have hGfun : DifferentiableOn ℂ (fun s : ℂ => compPoly G H (n + 1) z w s) (Metric.ball 0 δ) := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hden : 0 < g0 * (N : ℝ) := mul_pos hgpos hNpos
    have hleN : ‖s‖ * g0 * (N : ℝ) ≤ c0 := by
      have hs' : ‖s‖ ≤ δ := hs.le
      rw [le_div_iff₀ hden] at hs'
      simpa [δ, mul_assoc] using hs'
    have hle : ‖s‖ * g0 * ((n + 1 : ℕ) : ℝ) ≤ c0 := by
      have hcast : ((n + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
      exact (mul_le_mul_of_nonneg_left hcast (mul_nonneg (norm_nonneg _) hg0)).trans hleN
    exact (compPoly_analyticAt_s G H hzG hw
      (hball_of (by omega) hle)).differentiableAt.differentiableWithinAt
  exact term_iteratedDeriv_eq_of_bound _ _ hδ hF hGfun n hK (fun s hs => hb s hs)

private theorem compCoeff_norm_le {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (G : SlowChargeInnerParam d r θ₀ α₀ room upper)
    (H : SlowChargeInner d r θ₀ α₀ room upper) {g0 c0 : ℝ} (hg1 : 1 ≤ g0) (hgG : G.gevrey ≤ g0)
    (hgH : H.gevrey ≤ g0) (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2)
    (hc0ρ : c0 ≤ G.radius / (8 * g0)) (k : ℕ) {z : ℂ}
    (hz : ‖z‖ < min G.formalRadius H.formalRadius) {w : ComplexSpace a} (hw : w ∈ room)
    (h0 : ‖H.innerFormal 0 z w - G.center‖ ≤ G.radius / 2) :
    ‖compCoeff G H k z w‖ ≤ (g0 * Real.exp 1 / c0) ^ (k + 1) * (k.factorial : ℝ) := by
  have hg0 : 0 ≤ g0 := by linarith
  have hgpos : 0 < g0 := by linarith
  have h8 : 2 * g0 * c0 ≤ G.radius / 4 := by
    have hmul : c0 * (8 * g0) ≤ G.radius := (le_div_iff₀ (by positivity)).mp hc0ρ
    nlinarith
  have hzG : ‖z‖ < G.formalRadius := lt_of_lt_of_le hz (min_le_left _ _)
  have hzH : ‖z‖ < H.formalRadius := lt_of_lt_of_le hz (min_le_right _ _)
  set σ : ℝ := c0 / (g0 * ((k : ℝ) + 1))
  have hσpos : 0 < σ := by positivity
  have hσeq : σ * (g0 * ((k : ℝ) + 1)) = c0 := by
    unfold σ
    field_simp
  have hdiff : ∀ s : ℂ, ‖s‖ ≤ σ → DifferentiableAt ℂ (fun t => compPoly G H (k + 1) z w t) s := by
    intro s hs
    have hτ : ‖s‖ * g0 * ((k + 1 : ℕ) : ℝ) ≤ c0 := by
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by norm_cast
      rw [hcast]
      calc ‖s‖ * g0 * ((k : ℝ) + 1) = ‖s‖ * (g0 * ((k : ℝ) + 1)) := by ring
        _ ≤ σ * (g0 * ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hs (mul_nonneg hg0 (by positivity))
        _ = c0 := hσeq
    have hcl := compHTrunc_closedBall G H hg0 hgH hc0 hc0h h8 (by omega : 1 ≤ k + 1)
      hzH hw h0 hτ
    have hu : compHTrunc H (k + 1) z w s ∈ Metric.ball G.center G.radius := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hcl
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt hcl (by linarith [G.radius_pos])
    exact (compPoly_analyticAt_s G H hzG hw hu).differentiableAt
  have hC : ∀ s : ℂ, ‖s‖ = σ → ‖compPoly G H (k + 1) z w s‖ ≤ 2 * g0 := by
    intro s hs
    have hτ : ‖s‖ * g0 * ((k + 1 : ℕ) : ℝ) ≤ c0 := by
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by norm_cast
      rw [hs, hcast]
      calc σ * g0 * ((k : ℝ) + 1) = σ * (g0 * ((k : ℝ) + 1)) := by ring
        _ ≤ c0 := le_of_eq hσeq
    exact compPoly_norm_le G H hg0 hgG hgH hc0 hc0h h8 (by omega) hzG hzH hw h0 hτ
  have hcauchy := cauchy_iteratedDeriv_le (F := fun t => compPoly G H (k + 1) z w t) k hσpos hdiff hC
  have hdiv : ‖compCoeff G H k z w‖ ≤ 2 * g0 / σ ^ k := by
    have hfpos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    simp only [compCoeff, norm_div, Complex.norm_natCast]
    calc ‖iteratedDeriv k (fun s : ℂ => compPoly G H (k + 1) z w s) 0‖ / (k.factorial : ℝ)
        ≤ ((k.factorial : ℝ) * (2 * g0) / σ ^ k) / (k.factorial : ℝ) :=
          div_le_div_of_nonneg_right hcauchy hfpos.le
      _ = 2 * g0 / σ ^ k := by field_simp
  have hsucc := succ_pow_le_exp_mul_factorial k
  have hexp : Real.exp ((k : ℝ) + 1) = Real.exp 1 ^ (k + 1) := by
    calc Real.exp ((k : ℝ) + 1) = Real.exp ((k : ℝ) * 1 + 1) := by ring_nf
      _ = Real.exp ((k : ℝ) * 1) * Real.exp 1 := by rw [Real.exp_add]
      _ = Real.exp 1 ^ k * Real.exp 1 := by rw [Real.exp_nat_mul]
      _ = Real.exp 1 ^ (k + 1) := by rw [← pow_succ]
  have hpow : ((k : ℝ) + 1) ^ k ≤ Real.exp 1 ^ (k + 1) * (k.factorial : ℝ) := by
    calc ((k : ℝ) + 1) ^ k ≤ Real.exp ((k : ℝ) + 1) * (k.factorial : ℝ) := hsucc
      _ = Real.exp 1 ^ (k + 1) * (k.factorial : ℝ) := by rw [hexp]
  have hσinv : σ⁻¹ = g0 * ((k : ℝ) + 1) / c0 := by
    unfold σ
    field_simp
  have hmain : 2 * g0 / σ ^ k ≤
      (g0 * Real.exp 1 / c0) ^ (k + 1) * (k.factorial : ℝ) := by
    have hrewrite : 2 * g0 / σ ^ k = 2 * g0 ^ (k + 1) * ((k : ℝ) + 1) ^ k / c0 ^ k := by
      calc 2 * g0 / σ ^ k = 2 * g0 * σ⁻¹ ^ k := by rw [div_eq_mul_inv, ← inv_pow]
        _ = 2 * g0 * (g0 * ((k : ℝ) + 1) / c0) ^ k := by rw [hσinv]
        _ = 2 * g0 * (g0 ^ k * ((k : ℝ) + 1) ^ k / c0 ^ k) := by rw [div_pow, mul_pow]
        _ = 2 * g0 ^ (k + 1) * ((k : ℝ) + 1) ^ k / c0 ^ k := by
            have hgs : g0 * g0 ^ k = g0 ^ (k + 1) := by rw [← pow_succ']
            calc 2 * g0 * (g0 ^ k * ((k : ℝ) + 1) ^ k / c0 ^ k)
                = 2 * (g0 * g0 ^ k) * ((k : ℝ) + 1) ^ k / c0 ^ k := by ring
              _ = 2 * g0 ^ (k + 1) * ((k : ℝ) + 1) ^ k / c0 ^ k := by rw [hgs]
    rw [hrewrite]
    have hnum : 2 * g0 ^ (k + 1) * ((k : ℝ) + 1) ^ k ≤
        2 * g0 ^ (k + 1) * (Real.exp 1 ^ (k + 1) * (k.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) (pow_nonneg hg0 _))
    have hdivle : 2 * g0 ^ (k + 1) * ((k : ℝ) + 1) ^ k / c0 ^ k ≤
        2 * g0 ^ (k + 1) * (Real.exp 1 ^ (k + 1) * (k.factorial : ℝ)) / c0 ^ k :=
      div_le_div_of_nonneg_right hnum (pow_nonneg hc0.le _)
    have hid : 2 * g0 ^ (k + 1) * (Real.exp 1 ^ (k + 1) * (k.factorial : ℝ)) / c0 ^ k =
        2 * c0 * ((g0 * Real.exp 1 / c0) ^ (k + 1) * (k.factorial : ℝ)) := by
      have hc0k : c0 ^ (k + 1) = c0 ^ k * c0 := by rw [pow_succ]
      calc 2 * g0 ^ (k + 1) * (Real.exp 1 ^ (k + 1) * (k.factorial : ℝ)) / c0 ^ k
          = 2 * c0 * (g0 ^ (k + 1) * Real.exp 1 ^ (k + 1) * (k.factorial : ℝ) / c0 ^ (k + 1)) := by
            rw [hc0k]
            field_simp
        _ = 2 * c0 * ((g0 * Real.exp 1 / c0) ^ (k + 1) * (k.factorial : ℝ)) := by
            rw [div_pow, mul_pow]
            ring
    have htwo : 2 * c0 ≤ 1 := by linarith
    have hnn : 0 ≤ (g0 * Real.exp 1 / c0) ^ (k + 1) * (k.factorial : ℝ) := by positivity
    calc 2 * g0 ^ (k + 1) * ((k : ℝ) + 1) ^ k / c0 ^ k
        ≤ 2 * g0 ^ (k + 1) * (Real.exp 1 ^ (k + 1) * (k.factorial : ℝ)) / c0 ^ k := hdivle
      _ = 2 * c0 * ((g0 * Real.exp 1 / c0) ^ (k + 1) * (k.factorial : ℝ)) := hid
      _ ≤ 1 * ((g0 * Real.exp 1 / c0) ^ (k + 1) * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right htwo hnn
      _ = (g0 * Real.exp 1 / c0) ^ (k + 1) * (k.factorial : ℝ) := by ring
  exact hdiv.trans hmain

private theorem comp_formal_exists {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (hr : 0 < r) (hθ₀ : 2 ≤ θ₀)
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) (H : SlowChargeInner d r θ₀ α₀ room upper)
    (hmem : ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z →
      w ∈ room → ‖H.inner R q z w - G.center‖ ≤ G.radius / 2)
    (hmem0 : ∀ (z : ℂ) (w : ComplexSpace a), ‖z‖ < min G.formalRadius H.formalRadius →
      w ∈ room → ‖H.innerFormal 0 z w - G.center‖ ≤ G.radius / 2)
    (F : ℝ → ℂ → ℂ → ComplexSpace a → ℂ)
    (hF : ∀ R q z w, F R q z w = G.inner R q z w (H.inner R q z w)) :
    ∃ (innerFormal : ℕ → ℂ → ComplexSpace a → ℂ) (formalRadius g : ℝ),
      4 * r < formalRadius ∧ 1 ≤ g ∧
      (∀ k, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => innerFormal k p.1 p.2)
        (Metric.ball 0 formalRadius ×ˢ room)) ∧
      (∀ (k : ℕ) (z : ℂ) (w : ComplexSpace a), ‖z‖ < formalRadius → w ∈ room →
        ‖innerFormal k z w‖ ≤ g ^ (k + 1) * (k.factorial : ℝ)) ∧
      ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
        ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
        ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
        ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
        ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖F R q z w - ∑ k ∈ Finset.range J, innerFormal k z w * q⁻¹ ^ k‖ ≤
            constant * Real.exp (-(decay * ‖q‖)) := by
  set g0 : ℝ := max G.gevrey H.gevrey
  have hg1 : 1 ≤ g0 := le_trans G.one_le_gevrey (le_max_left _ _)
  have hg0 : 0 ≤ g0 := by linarith
  have hgpos : 0 < g0 := by linarith
  have hgG : G.gevrey ≤ g0 := le_max_left _ _
  have hgH : H.gevrey ≤ g0 := le_max_right _ _
  set c0 : ℝ := min (1 / 2) (G.radius / (8 * g0))
  have hc0 : 0 < c0 := by
    have := G.radius_pos
    exact lt_min (by norm_num) (div_pos this (by positivity))
  have hc0h : c0 ≤ 1 / 2 := min_le_left _ _
  have hc0ρ : c0 ≤ G.radius / (8 * g0) := min_le_right _ _
  have h8 : 2 * g0 * c0 ≤ G.radius / 4 := by
    have hmul : c0 * (8 * g0) ≤ G.radius := (le_div_iff₀ (by positivity)).mp hc0ρ
    nlinarith
  set ρF : ℝ := min G.formalRadius H.formalRadius
  set gF : ℝ := g0 * Real.exp 1 / c0
  have hρ : 4 * r < ρF := lt_min G.formalRadius_gt H.formalRadius_gt
  have hgF : 1 ≤ gF := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [le_div_iff₀ hc0]
    nlinarith [hc0h, hg1]
  refine ⟨fun k z w => compCoeff G H k z w, ρF, gF, hρ, hgF, ?_, ?_, ?_⟩
  · intro k p hp
    rw [Set.mem_prod] at hp
    have hz : ‖p.1‖ < ρF := mem_ball_zero_iff.mp hp.1
    have hz' : ‖p.1‖ < min G.formalRadius H.formalRadius := by simpa [ρF] using hz
    have hjoint := compPoly_joint_analyticAt G H hmem0 k hz' hp.2
    have hslice := analyticAt_iteratedDeriv_slice
      (fun x : ℂ × (ℂ × ComplexSpace a) => compPoly G H (k + 1) x.2.1 x.2.2 x.1) k p hjoint
    simpa [compCoeff] using hslice.div_const (c := (k.factorial : ℂ))
  · intro k z w hz hw
    have hz' : ‖z‖ < min G.formalRadius H.formalRadius := by simpa [ρF] using hz
    exact compCoeff_norm_le G H hg1 hgG hgH hc0 hc0h hc0ρ k hz' hw (hmem0 z w hz' hw)
  · obtain ⟨pG, hpG, hGform⟩ := G.inner_formal
    obtain ⟨pH, hpH, hHform⟩ := H.inner_formal
    refine ⟨min pG (min pH (c0 / (4 * g0))), ?_, ?_⟩
    · exact lt_min hpG (lt_min hpH (by positivity))
    · intro proportion hp hple
      have hpGle : proportion ≤ pG := le_trans hple (min_le_left _ _)
      have hpHle : proportion ≤ pH := le_trans hple (le_trans (min_le_right _ _) (min_le_left _ _))
      have hpc0 : proportion ≤ c0 / (4 * g0) :=
        le_trans hple (le_trans (min_le_right _ _) (min_le_right _ _))
      obtain ⟨dG, cG, hdG, hcG, hGrem⟩ := hGform proportion hp hpGle
      obtain ⟨dH, cH, hdH, hcH, hHrem⟩ := hHform proportion hp hpHle
      set decay : ℝ := min dG (min dH (proportion / 4))
      set constant : ℝ := 8 * G.gevrey / G.radius * cH + cG + 4 * g0
      refine ⟨decay, constant, ?_, ?_, ?_⟩
      · exact lt_min hdG (lt_min hdH (by positivity))
      · have := G.radius_pos
        have := G.one_le_gevrey
        positivity
      · intro R q z w hv hw J hJlo hJhi
        have hqroom : q ∈ additiveInnerRoom θ₀ α₀ upper := hv.1
        have hre : θ₀ < q.re := by
          unfold additiveInnerRoom at hqroom
          exact hqroom.1
        have hq2 : 2 ≤ ‖q‖ := by linarith [Complex.re_le_norm q]
        have hJpos : 1 ≤ J := by
          by_contra hJ
          have hJ0 : J = 0 := by omega
          have : proportion * ‖q‖ ≤ 0 := by simpa [hJ0] using hJlo
          have hpos : 0 < proportion * ‖q‖ := mul_pos hp (by linarith)
          linarith
        have hz : ‖z‖ < 2 * r := hv.2.2.1
        have hzF : ‖z‖ < min G.formalRadius H.formalRadius := by
          have h2 : 2 * r < ρF := by linarith [hρ, hr]
          exact lt_trans hz (by simpa [ρF] using h2)
        have hzG : ‖z‖ < G.formalRadius := lt_of_lt_of_le hzF (min_le_left _ _)
        have hzH : ‖z‖ < H.formalRadius := lt_of_lt_of_le hzF (min_le_right _ _)
        have h0 := hmem0 z w hzF hw
        set s : ℂ := q⁻¹
        have hqne : q ≠ 0 := norm_ne_zero_iff.mp (by linarith : ‖q‖ ≠ 0)
        have hsnorm : ‖s‖ = ‖q‖⁻¹ := by simp [s, norm_inv]
        have hJreal : (0 : ℝ) < J := by exact_mod_cast hJpos
        have hsle : ‖s‖ ≤ proportion / (J : ℝ) := by
          rw [hsnorm, le_div_iff₀ hJreal]
          calc ‖q‖⁻¹ * (J : ℝ) = (J : ℝ) * ‖q‖⁻¹ := by ring
            _ ≤ proportion * ‖q‖ * ‖q‖⁻¹ :=
                mul_le_mul_of_nonneg_right hJhi (inv_nonneg.mpr (norm_nonneg q))
            _ = proportion := by field_simp
        have hτ : ‖s‖ * g0 * (J : ℝ) ≤ c0 / 4 := by
          have h1 : ‖s‖ * g0 * (J : ℝ) ≤ (proportion / (J : ℝ)) * g0 * (J : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsle hg0) (Nat.cast_nonneg _)
          have h2 : (proportion / (J : ℝ)) * g0 * (J : ℝ) = proportion * g0 := by field_simp
          have h3 : proportion * g0 ≤ c0 / 4 := by
            have hmul := mul_le_mul_of_nonneg_right hpc0 hg0
            have he : c0 / (4 * g0) * g0 = c0 / 4 := by field_simp
            simpa [he] using hmul
          linarith
        have hτc : ‖s‖ * g0 * (J : ℝ) ≤ c0 := le_trans hτ (by linarith)
        set u : ℂ := H.inner R q z w
        set uJ : ℂ := compHTrunc H J z w s
        have hHu : ‖u - G.center‖ ≤ G.radius / 2 := hmem R q z w hv hw
        have hhalf : u ∈ Metric.closedBall G.center (G.radius / 2) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact hHu
        have hthree : Metric.closedBall G.center (G.radius / 2) ⊆
            Metric.closedBall G.center (3 * G.radius / 4) :=
          Metric.closedBall_subset_closedBall (by linarith [G.radius_pos])
        have hclJ := compHTrunc_closedBall G H hg0 hgH hc0 hc0h h8 hJpos hzH hw h0 hτc
        have huJball : uJ ∈ Metric.ball G.center G.radius := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hclJ
          rw [Metric.mem_ball, dist_eq_norm]
          exact lt_of_le_of_lt hclJ (by linarith [G.radius_pos])
        have hHerr := hHrem R q z w hv.1 hv.2.1 hv.2.2.1 hw hv.2.2.2 J hJlo hJhi
        have hGerr := hGrem R q z w uJ hv hw huJball J hJlo hJhi
        have hLip := param_slice_lip G hv hw (hthree hhalf) hclJ
        set Lip : ℝ := 8 * G.gevrey / G.radius
        have hLipnn : 0 ≤ Lip := by
          unfold Lip
          have := G.radius_pos
          have := G.one_le_gevrey
          positivity
        have hclose : ‖H.inner R q z w - uJ‖ ≤ cH * Real.exp (-(dH * ‖q‖)) := by
          simpa [uJ, s, compHTrunc] using hHerr
        have hstep1 : ‖G.inner R q z w u - G.inner R q z w uJ‖ ≤
            Lip * cH * Real.exp (-(dH * ‖q‖)) := by
          have h1 := hLip.trans (mul_le_mul_of_nonneg_left hclose hLipnn)
          simpa [Lip, mul_assoc] using h1
        have hstep2 : ‖G.inner R q z w uJ - compPoly G H J z w s‖ ≤
            cG * Real.exp (-(dG * ‖q‖)) := by
          simpa [uJ, s, compPoly, compHTrunc] using hGerr
        set σJ : ℝ := c0 / (g0 * (J : ℝ))
        set rad : ℝ := σJ / 2
        have hrad : 0 < rad := by positivity
        have hσJ : σJ * (g0 * (J : ℝ)) = c0 := by
          unfold σJ
          field_simp
        have hdiff : DifferentiableOn ℂ (fun t => compPoly G H J z w t) (Metric.ball 0 (2 * rad)) := by
          intro t ht
          rw [Metric.mem_ball, dist_zero_right] at ht
          have hden : 0 < g0 * (J : ℝ) := by positivity
          have hle : ‖t‖ * g0 * (J : ℝ) ≤ c0 := by
            have hlt : ‖t‖ * (g0 * (J : ℝ)) < (2 * rad) * (g0 * (J : ℝ)) :=
              mul_lt_mul_of_pos_right ht (by positivity)
            have heq : (2 * rad) * (g0 * (J : ℝ)) = c0 := by
              have hrad_eq : 2 * rad = σJ := by unfold rad; ring
              rw [hrad_eq]
              exact hσJ
            have : ‖t‖ * g0 * (J : ℝ) = ‖t‖ * (g0 * (J : ℝ)) := by ring
            linarith
          have hcl := compHTrunc_closedBall G H hg0 hgH hc0 hc0h h8 hJpos hzH hw h0 hle
          have hu : compHTrunc H J z w t ∈ Metric.ball G.center G.radius := by
            rw [Metric.mem_closedBall, dist_eq_norm] at hcl
            rw [Metric.mem_ball, dist_eq_norm]
            exact lt_of_le_of_lt hcl (by linarith [G.radius_pos])
          exact (compPoly_analyticAt_s G H hzG hw hu).differentiableAt.differentiableWithinAt
        have hsph : ∀ t ∈ Metric.sphere (0 : ℂ) rad, ‖compPoly G H J z w t‖ ≤ 2 * g0 := by
          intro t ht
          have htn : ‖t‖ = rad := by
            rw [mem_sphere_zero_iff_norm] at ht
            exact ht
          have hle : ‖t‖ * g0 * (J : ℝ) ≤ c0 := by
            rw [htn]
            have : rad * g0 * (J : ℝ) = c0 / 2 := by
              have hrad_eq : rad = σJ / 2 := rfl
              rw [hrad_eq]
              have : σJ / 2 * g0 * (J : ℝ) = (σJ * (g0 * (J : ℝ))) / 2 := by ring
              rw [this, hσJ]
            linarith
          exact compPoly_norm_le G H hg0 hgG hgH hc0 hc0h h8 hJpos hzG hzH hw h0 hle
        have hs_rad : ‖s‖ ≤ rad / 2 := by
          have htarget : rad / 2 = c0 / (4 * g0 * (J : ℝ)) := by
            unfold rad σJ
            field_simp
            ring
          rw [htarget]
          have hden : 0 < 4 * g0 * (J : ℝ) := by positivity
          rw [le_div_iff₀ hden]
          have hτ' : ‖s‖ * (4 * g0 * (J : ℝ)) ≤ c0 := by
            have h4 : ‖s‖ * g0 * (J : ℝ) * 4 ≤ c0 := by linarith
            have he : ‖s‖ * (4 * g0 * (J : ℝ)) = ‖s‖ * g0 * (J : ℝ) * 4 := by ring
            linarith
          exact hτ'
        have htail := inf_taylor_rem J hrad hdiff hsph hs_rad
        have hratio : ‖s‖ / rad ≤ 1 / 2 := by
          rw [div_le_iff₀ hrad]
          linarith
        have htail' : ‖compPoly G H J z w s -
            ∑ m ∈ Finset.range J, iteratedDeriv m (fun t => compPoly G H J z w t) 0 /
              (m.factorial : ℂ) * s ^ m‖ ≤ 4 * g0 * (1 / 2 : ℝ) ^ J := by
          refine htail.trans ?_
          have hpow : (‖s‖ / rad) ^ J ≤ (1 / 2 : ℝ) ^ J :=
            pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hrad.le) hratio _
          have hnn : 0 ≤ 4 * g0 := by linarith
          calc 2 * (2 * g0) * (‖s‖ / rad) ^ J = 4 * g0 * (‖s‖ / rad) ^ J := by ring
            _ ≤ 4 * g0 * (1 / 2 : ℝ) ^ J := mul_le_mul_of_nonneg_left hpow hnn
        have hsum : ∑ m ∈ Finset.range J, iteratedDeriv m (fun t => compPoly G H J z w t) 0 /
            (m.factorial : ℂ) * s ^ m = ∑ k ∈ Finset.range J, compCoeff G H k z w * s ^ k := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmJ : m + 1 ≤ J := by have := Finset.mem_range.mp hm; omega
          have hder := compPoly_deriv_eq G H hg0 hg1 hgG hgH hc0 hc0h h8 hzG hzH hw h0 hJpos hmJ
          rw [hder]
          rfl
        have hsplit : F R q z w - ∑ k ∈ Finset.range J, compCoeff G H k z w * s ^ k =
            (G.inner R q z w u - G.inner R q z w uJ) +
              (G.inner R q z w uJ - compPoly G H J z w s) +
              (compPoly G H J z w s - ∑ k ∈ Finset.range J, compCoeff G H k z w * s ^ k) := by
          rw [hF]
          simp [u, uJ]
        rw [hsplit]
        have h3 : ‖compPoly G H J z w s - ∑ k ∈ Finset.range J, compCoeff G H k z w * s ^ k‖ ≤
            4 * g0 * (1 / 2 : ℝ) ^ J := by
          rw [← hsum]
          exact htail'
        refine (norm_add_le _ _).trans ?_
        refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
        refine (add_le_add (add_le_add hstep1 hstep2) h3).trans ?_
        have hdecayG : decay ≤ dG := min_le_left _ _
        have hdecayH : decay ≤ dH := le_trans (min_le_right _ _) (min_le_left _ _)
        have hdecayP : decay ≤ proportion / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
        have hexpG : Real.exp (-(dG * ‖q‖)) ≤ Real.exp (-(decay * ‖q‖)) :=
          Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hdecayG (norm_nonneg q)))
        have hexpH : Real.exp (-(dH * ‖q‖)) ≤ Real.exp (-(decay * ‖q‖)) :=
          Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hdecayH (norm_nonneg q)))
        have hhalfp : (1 / 2 : ℝ) ^ J ≤ Real.exp (-(decay * ‖q‖)) := by
          refine (term_half_pow_le J).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
          have h1 : decay * ‖q‖ ≤ (proportion / 4) * ‖q‖ :=
            mul_le_mul_of_nonneg_right hdecayP (norm_nonneg q)
          have h2 : (proportion / 4) * ‖q‖ ≤ (J : ℝ) / 2 := by
            have hmul := mul_le_mul_of_nonneg_left hJlo (by norm_num : (0 : ℝ) ≤ 1 / 4)
            have hleft : (1 / 4) * (proportion * ‖q‖) = proportion * ‖q‖ / 4 := by ring
            have hright : (1 / 4) * (2 * (J : ℝ)) = (J : ℝ) / 2 := by ring
            have hcomm : (proportion / 4) * ‖q‖ = proportion * ‖q‖ / 4 := by ring
            rw [hcomm, ← hleft, ← hright]
            exact hmul
          exact h1.trans h2
        have hbound1 : Lip * cH * Real.exp (-(dH * ‖q‖)) ≤
            Lip * cH * Real.exp (-(decay * ‖q‖)) :=
          mul_le_mul_of_nonneg_left hexpH (mul_nonneg hLipnn hcH.le)
        have hbound2 : cG * Real.exp (-(dG * ‖q‖)) ≤ cG * Real.exp (-(decay * ‖q‖)) :=
          mul_le_mul_of_nonneg_left hexpG hcG.le
        have hbound3 : 4 * g0 * (1 / 2 : ℝ) ^ J ≤ 4 * g0 * Real.exp (-(decay * ‖q‖)) :=
          mul_le_mul_of_nonneg_left hhalfp (mul_nonneg (by norm_num) hg0)
        have hpack : Lip * cH * Real.exp (-(decay * ‖q‖)) + cG * Real.exp (-(decay * ‖q‖)) +
            4 * g0 * Real.exp (-(decay * ‖q‖)) = constant * Real.exp (-(decay * ‖q‖)) := by
          unfold constant Lip
          ring
        exact (add_le_add (add_le_add hbound1 hbound2) hbound3).trans (le_of_eq hpack)

/-- Substituting an inner factor whose values stay in the half disc of the state parameter gives an inner factor, linked to the
substituted actual quantity.
Proof sketch: `exists_slowChargeInner_of_family` with `F R q z w := G.inner R q z w (H.inner R q z w)`. Analytic: composition
(`G.inner_analytic`, `H.inner_analytic`, `hmem`). Bound: `G.inner_bound`. Anchor: `‖G(R, H_R) - G(R', H_{R'})‖ ≤ ‖G(R,H_R) - G(R',H_R)‖ +
Lip · ‖H_R - H_{R'}‖` with `Lip := 4 G.gevrey / G.radius` on the half disc (Cauchy estimate in `u`), `G.inner_anchor`, `H.inner_anchor`
(`H_R, H_{R'}` both in the half disc by `hmem`). Formal: `innerFormal k z w :=` the coefficient of `s^k` of
`∑_{j ≤ k} G.innerFormal j z w (∑_{l ≤ k} H.innerFormal l z w s^l) s^j` (`iteratedDeriv k · 0 / k!`; the inner argument at `s = 0` is
`H.innerFormal 0`, in the half disc by `hmem0`); Gevrey by Cauchy in `s` on `|s| = ρ_G/(8 g² (k+1))` as in
`SlowChargeExpansion.exists_formal_bound` (FormalBound.lean, proved); the window remainder as in
`SlowChargeExpansion.exists_fringe_innerFormal` (InnerExpansion.lean, proved): truncate `H` (`H.inner_formal`) and `G` (`G.inner_formal`),
Lipschitz in `u`, Cauchy tail of the composed polynomial at `s = q⁻¹`. Link: on the wide room `InnerValid θ₀ α₀ upper d r R q ζ₀` holds
(`AdditiveA.chargeArguments_wide` and `hr`: `‖ζ₀‖ < 2 additiveAChargeRadius d ≤ 2r`, the cap at `R ≤ 8 ‖Q‖`); `g(R,q,Q,w,h) - G(R,q,ζ₀,w,H)` by `hG` at `u = h`
(`h` in the disc for `‖Q‖` large: `hH` and `hmem`) plus the Lipschitz bound times `hH`. Source: `06-additive.tex:1162–1196`. -/
theorem SlowChargeInnerParam.exists_comp {a : ℕ} {d : ℕ} (hd : 0 < d) {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} (hr : Hilbert16.AdditiveA.additiveAChargeRadius d ≤ r) (hθ₀ : 2 ≤ θ₀)
    (hroom : IsOpen room) (G : SlowChargeInnerParam d r θ₀ α₀ room upper) (H : SlowChargeInner d r θ₀ α₀ room upper)
    (hmem : ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      ‖H.inner R q z w - G.center‖ ≤ G.radius / 2)
    (hmem0 : ∀ (z : ℂ) (w : ComplexSpace a), ‖z‖ < min G.formalRadius H.formalRadius → w ∈ room →
      ‖H.innerFormal 0 z w - G.center‖ ≤ G.radius / 2)
    {g : ℝ → ℂ → ℂ → ComplexSpace a → ℂ → ℂ} {h : ℝ → ℂ → ℂ → ComplexSpace a → ℂ}
    (hG : SlowChargeInnerParamLink s₀ G g) (hH : SlowChargeInnerLink s₀ H h) :
    ∃ I : SlowChargeInner d r θ₀ α₀ room upper,
      (∀ R q z w, I.inner R q z w = G.inner R q z w (H.inner R q z w)) ∧
      SlowChargeInnerLink s₀ I (fun R q Q w => g R q Q w (h R q Q w)) := by
  have hr0 : 0 < r := lt_of_lt_of_le (Hilbert16.AdditiveA.additiveAChargeRadius_pos d) hr
  have hhalf : Metric.closedBall G.center (G.radius / 2) ⊆
      Metric.closedBall G.center (3 * G.radius / 4) :=
    Metric.closedBall_subset_closedBall (by linarith [G.radius_pos])
  have hhalf_ball : ∀ {u : ℂ}, ‖u - G.center‖ ≤ G.radius / 2 → u ∈ Metric.ball G.center G.radius := by
    intro u hu
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hu (by linarith [G.radius_pos])
  let F : ℝ → ℂ → ℂ → ComplexSpace a → ℂ := fun R q z w => G.inner R q z w (H.inner R q z w)
  have han : ∀ R : ℝ, AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ComplexSpace a => F R p.1 p.2.1 p.2.2)
      {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧ ‖p.2.1‖ < 2 * r ∧
        p.2.2 ∈ room ∧ ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖} := by
    intro R p hp
    have hH : AnalyticAt ℂ (fun x : ℂ × ℂ × ComplexSpace a => H.inner R x.1 x.2.1 x.2.2) p :=
      H.inner_analytic R p hp
    have hφ : AnalyticAt ℂ (fun x : ℂ × ℂ × ComplexSpace a =>
        (x.1, x.2.1, x.2.2, H.inner R x.1 x.2.1 x.2.2)) p :=
      analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
        ((analyticAt_snd.comp analyticAt_snd).prod hH))
    have hv : InnerValid θ₀ α₀ upper d r R p.1 p.2.1 :=
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2⟩
    have hHu : ‖H.inner R p.1 p.2.1 p.2.2 - G.center‖ ≤ G.radius / 2 :=
      hmem R p.1 p.2.1 p.2.2 hv hp.2.2.2.1
    have hdom : (p.1, p.2.1, p.2.2, H.inner R p.1 p.2.1 p.2.2) ∈
        {q : ℂ × ℂ × ComplexSpace a × ℂ | q.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖q.1‖ < 2 * R ∧
          ‖q.2.1‖ < 2 * r ∧ q.2.2.1 ∈ room ∧ ‖q.2.1‖ ^ d * R < 128 * ‖q.1‖ ∧
          q.2.2.2 ∈ Metric.ball G.center G.radius} :=
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, hhalf_ball hHu⟩
    have hcomp := (G.inner_analytic R _ hdom).comp
      (f := fun x : ℂ × ℂ × ComplexSpace a =>
        (x.1, x.2.1, x.2.2, H.inner R x.1 x.2.1 x.2.2)) hφ
    simpa [F, Function.comp, Function.comp_def] using hcomp
  have hbd : ∃ Gb : ℝ, 1 ≤ Gb ∧ ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a),
      InnerValid θ₀ α₀ upper d r R q z → w ∈ room → ‖F R q z w‖ ≤ Gb := by
    refine ⟨G.gevrey, G.one_le_gevrey, ?_⟩
    intro R q z w hv hw
    exact G.inner_bound R q z w (H.inner R q z w) hv hw (hhalf_ball (hmem R q z w hv hw))
  have hanc : ∃ c A P' : ℝ, 0 < c ∧ 0 < A ∧ 0 < P' ∧
      ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a), 1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
        ‖z‖ ^ d * R' < 128 * ‖q‖ →
          ‖F R q z w - F R' q z w‖ ≤ A * (1 + R) ^ P' * Real.exp (-c * R) := by
    obtain ⟨cG, AG, PG, hcG, hAG, hPG, hGanc⟩ := G.inner_anchor
    obtain ⟨cH, AH, PH, hcH, hAH, hPH, hHanc⟩ := H.inner_anchor
    set Lip : ℝ := 8 * G.gevrey / G.radius
    set c0 : ℝ := min cG cH
    set A0 : ℝ := AG + Lip * AH
    set P0 : ℝ := max PG PH
    have hLipnn : 0 ≤ Lip := by
      unfold Lip
      have := G.radius_pos
      have := G.one_le_gevrey
      positivity
    refine ⟨c0, A0, P0, lt_min hcG hcH, ?_, ?_, ?_⟩
    · have : 0 ≤ Lip * AH := mul_nonneg hLipnn hAH.le
      unfold A0
      linarith
    · exact lt_of_lt_of_le hPG (le_max_left _ _)
    · intro R R' q z w hR1 hRle hR2 hq hqR hz hw hcap
      have hcapR : ‖z‖ ^ d * R < 128 * ‖q‖ := by
        have hmul : ‖z‖ ^ d * R ≤ ‖z‖ ^ d * R' :=
          mul_le_mul_of_nonneg_left hRle (pow_nonneg (norm_nonneg z) d)
        exact lt_of_le_of_lt hmul hcap
      have hqR' : ‖q‖ < 2 * R' := by linarith
      have hv : InnerValid θ₀ α₀ upper d r R q z := ⟨hq, hqR, hz, hcapR⟩
      have hv' : InnerValid θ₀ α₀ upper d r R' q z := ⟨hq, hqR', hz, hcap⟩
      set u : ℂ := H.inner R q z w
      set u' : ℂ := H.inner R' q z w
      have hu_half : u ∈ Metric.closedBall G.center (G.radius / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hmem R q z w hv hw
      have hu'_half : u' ∈ Metric.closedBall G.center (G.radius / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hmem R' q z w hv' hw
      have hu : u ∈ Metric.ball G.center G.radius := hhalf_ball (by
        rw [Metric.mem_closedBall, dist_eq_norm] at hu_half
        exact hu_half)
      have hGdiff := hGanc R R' q z w u hR1 hRle hR2 hq hqR hz hw hcap hu
      have hHdiff := hHanc R R' q z w hR1 hRle hR2 hq hqR hz hw hcap
      have hLip := param_slice_lip G hv' hw (hhalf hu_half) (hhalf hu'_half)
      have hsplit : F R q z w - F R' q z w =
          (G.inner R q z w u - G.inner R' q z w u) +
            (G.inner R' q z w u - G.inner R' q z w u') := by
        simp [F, u, u']
      rw [hsplit]
      have hsum := (norm_add_le _ _).trans (add_le_add hGdiff
        (hLip.trans (mul_le_mul_of_nonneg_left hHdiff hLipnn)))
      have hbase : (1 : ℝ) ≤ 1 + R := by linarith
      have hPG : PG ≤ P0 := le_max_left _ _
      have hPH : PH ≤ P0 := le_max_right _ _
      have hcG' : c0 ≤ cG := min_le_left _ _
      have hcH' : c0 ≤ cH := min_le_right _ _
      have hexpG : Real.exp (-cG * R) ≤ Real.exp (-c0 * R) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hexpH : Real.exp (-cH * R) ≤ Real.exp (-c0 * R) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hpowG : (1 + R) ^ PG ≤ (1 + R) ^ P0 :=
        Real.rpow_le_rpow_of_exponent_le hbase hPG
      have hpowH : (1 + R) ^ PH ≤ (1 + R) ^ P0 :=
        Real.rpow_le_rpow_of_exponent_le hbase hPH
      have hnn1 : 0 ≤ (1 + R) ^ P0 := Real.rpow_nonneg (by linarith) _
      have hnnE : 0 ≤ Real.exp (-c0 * R) := (Real.exp_pos _).le
      have hAG0 : 0 ≤ AG := hAG.le
      have htermG : AG * (1 + R) ^ PG * Real.exp (-cG * R) ≤
          AG * (1 + R) ^ P0 * Real.exp (-c0 * R) := by
        have h1 : (1 + R) ^ PG * Real.exp (-cG * R) ≤ (1 + R) ^ P0 * Real.exp (-c0 * R) :=
          mul_le_mul hpowG hexpG (Real.exp_pos _).le hnn1
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left h1 hAG0
      have htermH : Lip * AH * (1 + R) ^ PH * Real.exp (-cH * R) ≤
          Lip * AH * (1 + R) ^ P0 * Real.exp (-c0 * R) := by
        have h1 : (1 + R) ^ PH * Real.exp (-cH * R) ≤ (1 + R) ^ P0 * Real.exp (-c0 * R) :=
          mul_le_mul hpowH hexpH (Real.exp_pos _).le hnn1
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left h1 (mul_nonneg hLipnn hAH.le)
      have hpack : AG * (1 + R) ^ P0 * Real.exp (-c0 * R) +
          Lip * AH * (1 + R) ^ P0 * Real.exp (-c0 * R) =
          A0 * (1 + R) ^ P0 * Real.exp (-c0 * R) := by
        unfold A0; ring
      have hbound_sum : AG * (1 + R) ^ PG * Real.exp (-cG * R) +
          Lip * (AH * (1 + R) ^ PH * Real.exp (-cH * R)) ≤
          A0 * (1 + R) ^ P0 * Real.exp (-c0 * R) := by
        have hrewrite : Lip * AH * (1 + R) ^ PH * Real.exp (-cH * R) =
            Lip * (AH * (1 + R) ^ PH * Real.exp (-cH * R)) := by ring
        linarith [htermG, htermH, hpack, hrewrite]
      exact hsum.trans hbound_sum
  have hformal : ∃ (innerFormal : ℕ → ℂ → ComplexSpace a → ℂ) (formalRadius g : ℝ),
      4 * r < formalRadius ∧ 1 ≤ g ∧
      (∀ k, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => innerFormal k p.1 p.2)
        (Metric.ball 0 formalRadius ×ˢ room)) ∧
      (∀ (k : ℕ) (z : ℂ) (w : ComplexSpace a), ‖z‖ < formalRadius → w ∈ room →
        ‖innerFormal k z w‖ ≤ g ^ (k + 1) * (k.factorial : ℝ)) ∧
      ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
        ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
        ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
        ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
        ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖F R q z w - ∑ k ∈ Finset.range J, innerFormal k z w * q⁻¹ ^ k‖ ≤
            constant * Real.exp (-(decay * ‖q‖)) := by
    exact comp_formal_exists hr0 hθ₀ G H hmem hmem0 F (fun _ _ _ _ => rfl)
  obtain ⟨I, hIeq⟩ := exists_slowChargeInner_of_family hd hr0 hθ₀ hroom F han hbd hanc hformal
  refine ⟨I, hIeq, ?_⟩
  obtain ⟨TG, dG, CG, hdG, hCG, hGlink⟩ := hG
  obtain ⟨TH, dH, CH, hdH, hCH, hHlink⟩ := hH
  set Lip : ℝ := 8 * G.gevrey / G.radius
  set Tbig : ℝ := CH * 4 / (G.radius * dH) + 1
  set T0 : ℝ := max TG (max TH Tbig)
  have hLipnn : 0 ≤ Lip := by
    unfold Lip
    have := G.radius_pos
    have := G.one_le_gevrey
    positivity
  have hTbig : 0 < Tbig := by
    unfold Tbig
    have := G.radius_pos
    positivity
  refine ⟨T0, min dG dH, CG + Lip * CH, lt_min hdG hdH, ?_, ?_⟩
  · have : 0 ≤ Lip * CH := mul_nonneg hLipnn hCH.le
    linarith
  · intro q Q hqQ hQT w hw R hQR hRQ hqR
    have hθ1 : (1 : ℝ) ≤ θ₀ := by linarith
    have hwide := Hilbert16.AdditiveA.chargeArguments_wide hd hθ1 upper hqQ hRQ
    have hζn : ‖chargeArguments d q Q‖ < 2 * Hilbert16.AdditiveA.additiveAChargeRadius d := by
      rw [Metric.mem_ball, dist_zero_right] at hwide
      exact hwide.1
    have hζ0 : ‖chargeArguments d q Q 0‖ < 2 * r := by
      have h0 : ‖chargeArguments d q Q 0‖ ≤ ‖chargeArguments d q Q‖ := norm_le_pi_norm _ 0
      linarith [hr]
    have hqin : q ∈ additiveInnerRoom θ₀ α₀ upper := ⟨hqQ.1, hqQ.2.2.2.1⟩
    have hv : InnerValid θ₀ α₀ upper d r R q (chargeArguments d q Q 0) :=
      ⟨hqin, hqR, hζ0, hwide.2⟩
    set ζ0 : ℂ := chargeArguments d q Q 0
    set uH : ℂ := H.inner R q ζ0 w
    set uh : ℂ := h R q Q w
    have hHu : ‖uH - G.center‖ ≤ G.radius / 2 := hmem R q ζ0 w hv hw
    have hHu_ball : uH ∈ Metric.ball G.center G.radius := hhalf_ball hHu
    have hHu_closed : uH ∈ Metric.closedBall G.center (G.radius / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hHu
    have hTG : TG < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hQT
    have hTH : TH < ‖Q‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right TG _)) hQT
    have hTbig_le : Tbig ≤ ‖Q‖ := le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _)
      (le_max_right TG _)) hQT)
    have hHerr := hHlink q Q hqQ hTH w hw R hQR hRQ hqR
    have hden : 0 < dH * Tbig := by positivity
    have hexp_ge : dH * Tbig ≤ Real.exp (dH * Tbig) := by
      linarith [Real.add_one_le_exp (dH * Tbig)]
    have hexp_le : Real.exp (-(dH * Tbig)) ≤ (dH * Tbig)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hden hexp_ge
    have hQexp : Real.exp (-(dH * ‖Q‖)) ≤ Real.exp (-(dH * Tbig)) :=
      Real.exp_le_exp.mpr (by nlinarith [hTbig_le])
    have hCH_le : CH * Real.exp (-(dH * ‖Q‖)) ≤ G.radius / 4 := by
      have hstep : CH * Real.exp (-(dH * ‖Q‖)) ≤ CH * (dH * Tbig)⁻¹ := by
        exact mul_le_mul_of_nonneg_left (hQexp.trans hexp_le) hCH.le
      have heq : dH * Tbig = 4 * CH / G.radius + dH := by
        unfold Tbig
        field_simp
      have hbase : 0 < 4 * CH / G.radius := by
        have := G.radius_pos
        positivity
      have hdenLt : 4 * CH / G.radius < dH * Tbig := by
        rw [heq]
        linarith [hdH]
      have hfrac : CH / (dH * Tbig) ≤ G.radius / 4 := by
        calc CH / (dH * Tbig) ≤ CH / (4 * CH / G.radius) :=
              div_le_div_of_nonneg_left hCH.le hbase hdenLt.le
          _ = G.radius / 4 := by field_simp
      have hstep' : CH * (dH * Tbig)⁻¹ = CH / (dH * Tbig) := by ring
      linarith
    have huh_closed : uh ∈ Metric.closedBall G.center (3 * G.radius / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖uh - G.center‖ ≤ ‖uh - uH‖ + ‖uH - G.center‖ := by
            have : uh - G.center = (uh - uH) + (uH - G.center) := by abel
            rw [this]
            exact norm_add_le _ _
        _ ≤ CH * Real.exp (-(dH * ‖Q‖)) + G.radius / 2 := add_le_add hHerr hHu
        _ ≤ G.radius / 4 + G.radius / 2 := by linarith
        _ = 3 * G.radius / 4 := by ring
    have huh_ball : uh ∈ Metric.ball G.center G.radius := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdist : ‖uh - G.center‖ ≤ 3 * G.radius / 4 := by
        rw [Metric.mem_closedBall, dist_eq_norm] at huh_closed
        exact huh_closed
      exact lt_of_le_of_lt hdist (by linarith [G.radius_pos])
    have hGerr := hGlink q Q hqQ hTG w hw R hQR hRQ hqR uh huh_ball
    have hLip := param_slice_lip G hv hw huh_closed (hhalf hHu_closed)
    have hsplit : g R q Q w uh - G.inner R q ζ0 w uH =
        (g R q Q w uh - G.inner R q ζ0 w uh) +
          (G.inner R q ζ0 w uh - G.inner R q ζ0 w uH) := by ring
    have hI : I.inner R q ζ0 w = G.inner R q ζ0 w uH := by simp [hIeq, F, ζ0, uH]
    rw [hI, hsplit]
    have hsum := (norm_add_le _ _).trans (add_le_add hGerr
      (hLip.trans (mul_le_mul_of_nonneg_left hHerr hLipnn)))
    have hexpG : Real.exp (-(dG * ‖Q‖)) ≤ Real.exp (-(min dG dH * ‖Q‖)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left dG dH, norm_nonneg Q])
    have hexpH : Real.exp (-(dH * ‖Q‖)) ≤ Real.exp (-(min dG dH * ‖Q‖)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right dG dH, norm_nonneg Q])
    have hE : 0 ≤ Real.exp (-(min dG dH * ‖Q‖)) := (Real.exp_pos _).le
    refine hsum.trans ?_
    calc CG * Real.exp (-(dG * ‖Q‖)) + Lip * (CH * Real.exp (-(dH * ‖Q‖)))
        ≤ CG * Real.exp (-(min dG dH * ‖Q‖)) + Lip * (CH * Real.exp (-(min dG dH * ‖Q‖))) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hexpG hCG.le
          · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexpH hCH.le) hLipnn
      _ = (CG + Lip * CH) * Real.exp (-(min dG dH * ‖Q‖)) := by ring

end Hilbert16.AdditiveB
