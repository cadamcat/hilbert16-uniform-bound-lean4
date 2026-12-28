import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Arguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerParam
import Hilbert16.Blueprint.Controls
/-! # State derivatives of a parametric inner family -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner SlowChargeInnerLink InnerValid chargeArguments)
open scoped BigOperators

/-- The inner room is open. -/
private lemma isOpen_additiveInnerRoom (threshold angle : ℝ) (upper : Bool) :
    IsOpen (additiveInnerRoom threshold angle upper) := by
  have h1 : IsOpen {q : ℂ | threshold < q.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {q : ℂ | -(angle * q.re) < (if upper then q.im else -q.im)} := by
    cases upper
    · exact isOpen_lt (continuous_const.mul Complex.continuous_re).neg Complex.continuous_im.neg
    · exact isOpen_lt (continuous_const.mul Complex.continuous_re).neg Complex.continuous_im
  exact h1.inter h2

/-- The state domain of a parametric inner family, at state radius `ρ`. -/
private abbrev stateDom {a : ℕ} (θ₀ α₀ : ℝ) (upper : Bool) (d : ℕ) (r R ρ : ℝ)
    (room : Set (ComplexSpace a)) (c : ℂ) : Set (ℂ × ℂ × ComplexSpace a × ℂ) :=
  {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧ ‖p.2.1‖ < 2 * r ∧
    p.2.2.1 ∈ room ∧ ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖ ∧ p.2.2.2 ∈ Metric.ball c ρ}

private lemma isOpen_stateDom {a : ℕ} (θ₀ α₀ : ℝ) (upper : Bool) (d : ℕ) (r R ρ : ℝ)
    (room : Set (ComplexSpace a)) (hroom : IsOpen room) (c : ℂ) :
    IsOpen (stateDom θ₀ α₀ upper d r R ρ room c) := by
  have h1 : IsOpen {p : ℂ × ℂ × ComplexSpace a × ℂ | p.1 ∈ additiveInnerRoom θ₀ α₀ upper} :=
    (isOpen_additiveInnerRoom θ₀ α₀ upper).preimage continuous_fst
  have h2 : IsOpen {p : ℂ × ℂ × ComplexSpace a × ℂ | ‖p.1‖ < 2 * R} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have h3 : IsOpen {p : ℂ × ℂ × ComplexSpace a × ℂ | ‖p.2.1‖ < 2 * r} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
  have h4 : IsOpen {p : ℂ × ℂ × ComplexSpace a × ℂ | p.2.2.1 ∈ room} :=
    hroom.preimage (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have h5 : IsOpen {p : ℂ × ℂ × ComplexSpace a × ℂ | ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖} :=
    isOpen_lt
      (((continuous_norm.comp (continuous_fst.comp continuous_snd)).pow d).mul continuous_const)
      (continuous_const.mul (continuous_norm.comp continuous_fst))
  have h6 : IsOpen {p : ℂ × ℂ × ComplexSpace a × ℂ | p.2.2.2 ∈ Metric.ball c ρ} :=
    Metric.isOpen_ball.preimage (continuous_snd.comp (continuous_snd.comp continuous_snd))
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

private lemma stateDom_mono {a : ℕ} {θ₀ α₀ : ℝ} {upper : Bool} {d : ℕ} {r R ρ ρ' : ℝ}
    {room : Set (ComplexSpace a)} {c : ℂ} (hρ : ρ' ≤ ρ) :
    stateDom θ₀ α₀ upper d r R ρ' room c ⊆ stateDom θ₀ α₀ upper d r R ρ room c := by
  intro p hp
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
    Metric.ball_subset_ball hρ hp.2.2.2.2.2⟩

/-- The domain of one formal coefficient, at state radius `ρ`. -/
private abbrev formalDom {a : ℕ} (ρF ρ : ℝ) (room : Set (ComplexSpace a)) (c : ℂ) :
    Set (ℂ × ComplexSpace a × ℂ) :=
  Metric.ball (0 : ℂ) ρF ×ˢ room ×ˢ Metric.ball c ρ

private lemma isOpen_formalDom {a : ℕ} (ρF ρ : ℝ) (room : Set (ComplexSpace a))
    (hroom : IsOpen room) (c : ℂ) : IsOpen (formalDom ρF ρ room c) :=
  (Metric.isOpen_ball).prod (hroom.prod Metric.isOpen_ball)

private lemma formalDom_mono {a : ℕ} {ρF ρ ρ' : ℝ} {room : Set (ComplexSpace a)} {c : ℂ}
    (hρ : ρ' ≤ ρ) : formalDom ρF ρ' room c ⊆ formalDom ρF ρ room c := by
  intro p hp
  exact ⟨hp.1, hp.2.1, Metric.ball_subset_ball hρ hp.2.2⟩

/-- Translation by the last basis vector of a quadruple. -/
private lemma add_smul_last4 {a : ℕ} (x : ℂ × ℂ × ComplexSpace a × ℂ) (t : ℂ) :
    x + t • ((0, 0, 0, 1) : ℂ × ℂ × ComplexSpace a × ℂ) =
      (x.1, x.2.1, x.2.2.1, x.2.2.2 + t) := by
  have hsmul : t • ((0, 0, 0, 1) : ℂ × ℂ × ComplexSpace a × ℂ) = (0, 0, 0, t) := by
    simp [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  rw [hsmul]
  rcases x with ⟨x1, x21, x221, x222⟩
  simp [Prod.mk_add_mk, add_zero]

/-- Translation by the last basis vector of a triple. -/
private lemma add_smul_last3 {a : ℕ} (x : ℂ × ComplexSpace a × ℂ) (t : ℂ) :
    x + t • ((0, 0, 1) : ℂ × ComplexSpace a × ℂ) =
      (x.1, x.2.1, x.2.2 + t) := by
  have hsmul : t • ((0, 0, 1) : ℂ × ComplexSpace a × ℂ) = (0, 0, t) := by
    simp [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  rw [hsmul]
  rcases x with ⟨x1, x21, x22⟩
  simp [Prod.mk_add_mk, add_zero]

/-- The derivative of order `n` along the line `x + t • v` is the iterated Fréchet derivative. -/
private lemma iteratedDeriv_line_eq_iteratedFDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {O : Set E} (hO : IsOpen O) (hf : AnalyticOnNhd ℂ f O)
    {x : E} (hx : x ∈ O) (v : E) (n : ℕ) :
    iteratedDeriv n (fun t : ℂ => f (x + t • v)) 0 =
      iteratedFDeriv ℂ n f x (fun _ => v) := by
  let g : ℂ →L[ℂ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
  let s : Set E := (fun y => x + y) ⁻¹' O
  have hs : IsOpen s := hO.preimage (continuous_const.add continuous_id)
  have hgs : IsOpen (g ⁻¹' s) := hs.preimage g.continuous
  have hx0 : (0 : E) ∈ s := by
    show x + 0 ∈ O
    rw [add_zero]
    exact hx
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = v := by simp [g]
  have hgmem0 : (0 : ℂ) ∈ g ⁻¹' s := by
    show g 0 ∈ s
    rw [hg0]
    exact hx0
  have hfc : ContDiffOn ℂ ⊤ f O := hf.contDiffOn_of_completeSpace
  have hfs : ContDiffOn ℂ ⊤ (fun y => f (x + y)) s :=
    hfc.comp ((contDiff_const.add contDiff_id).contDiffOn) (fun y hy => hy)
  have hfun : (fun t : ℂ => f (x + t • v)) = (fun y => f (x + y)) ∘ g := by
    funext t
    rfl
  have hcomp1 : iteratedFDerivWithin ℂ n ((fun y => f (x + y)) ∘ g) (g ⁻¹' s) 0 =
      (iteratedFDerivWithin ℂ n (fun y => f (x + y)) s (g 0)).compContinuousLinearMap
        (fun _ => g) :=
    ContinuousLinearMap.iteratedFDerivWithin_comp_right g hfs hs.uniqueDiffOn
      hgs.uniqueDiffOn (x := 0) (by rw [hg0]; exact hx0) le_top
  have hval1 : iteratedFDerivWithin ℂ n ((fun y => f (x + y)) ∘ g) (g ⁻¹' s) 0 =
      iteratedFDeriv ℂ n ((fun y => f (x + y)) ∘ g) 0 :=
    iteratedFDerivWithin_of_isOpen n hgs hgmem0
  have hval2 : iteratedFDerivWithin ℂ n (fun y => f (x + y)) s (g 0) =
      iteratedFDeriv ℂ n (fun y => f (x + y)) (g 0) :=
    iteratedFDerivWithin_of_isOpen n hs (by rw [hg0]; exact hx0)
  have hval3 : iteratedFDeriv ℂ n (fun y => f (x + y)) 0 = iteratedFDeriv ℂ n f x := by
    have h := iteratedFDeriv_comp_add_left (𝕜 := ℂ) (f := f) n x (0 : E)
    rw [add_zero] at h
    exact h
  calc iteratedDeriv n (fun t : ℂ => f (x + t • v)) 0
      = iteratedFDeriv ℂ n ((fun y => f (x + y)) ∘ g) 0 (fun _ => 1) := by
        rw [iteratedDeriv_eq_iteratedFDeriv, hfun]
    _ = iteratedFDerivWithin ℂ n ((fun y => f (x + y)) ∘ g) (g ⁻¹' s) 0 (fun _ => 1) := by
        rw [hval1]
    _ = (iteratedFDerivWithin ℂ n (fun y => f (x + y)) s (g 0)).compContinuousLinearMap
          (fun _ => g) (fun _ => 1) := by
        rw [hcomp1]
    _ = iteratedFDeriv ℂ n (fun y => f (x + y)) 0 (fun _ => g 1) := by
        rw [hval2, hg0]
        rfl
    _ = iteratedFDeriv ℂ n f x (fun _ => v) := by
        rw [hg1, hval3]

/-- The line derivative of order `n` is analytic on the domain of a jointly analytic function. -/
private lemma analyticOnNhd_iteratedDeriv_translate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {O : Set E} (hO : IsOpen O) (hf : AnalyticOnNhd ℂ f O) (v : E) (n : ℕ) :
    AnalyticOnNhd ℂ (fun x => iteratedDeriv n (fun t : ℂ => f (x + t • v)) 0) O := by
  have hAn : AnalyticOnNhd ℂ
      ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) ℂ (fun _ => v)) ∘
        iteratedFDeriv ℂ n f) O :=
    (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) ℂ (fun _ => v)).comp_analyticOnNhd
      (hf.iteratedFDeriv n)
  refine hAn.congr hO ?_
  intro x hx
  simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply]
  exact (iteratedDeriv_line_eq_iteratedFDeriv hO hf hx v n).symm

/-- Differentiating in the last coordinate preserves joint analyticity. -/
private lemma analyticOnNhd_iteratedDeriv_last4 {a : ℕ}
    {f : ℂ × ℂ × ComplexSpace a × ℂ → ℂ} {O : Set (ℂ × ℂ × ComplexSpace a × ℂ)}
    (hO : IsOpen O) (hf : AnalyticOnNhd ℂ f O) (n : ℕ) :
    AnalyticOnNhd ℂ
      (fun x => iteratedDeriv n (fun u => f (x.1, x.2.1, x.2.2.1, u)) x.2.2.2) O := by
  let v : ℂ × ℂ × ComplexSpace a × ℂ := (0, 0, 0, 1)
  refine (analyticOnNhd_iteratedDeriv_translate hO hf v n).congr hO ?_
  intro x _hx
  have hshift := congr_fun
    (iteratedDeriv_comp_const_add n (fun u => f (x.1, x.2.1, x.2.2.1, u)) x.2.2.2) 0
  simp only [add_zero] at hshift
  have hfun : (fun t : ℂ => f (x + t • v)) =
      (fun t : ℂ => f (x.1, x.2.1, x.2.2.1, x.2.2.2 + t)) := by
    funext t
    exact congr_arg f (add_smul_last4 x t)
  exact (congr_arg (fun φ : ℂ → ℂ => iteratedDeriv n φ 0) hfun).trans hshift

/-- Differentiating in the last coordinate preserves joint analyticity. -/
private lemma analyticOnNhd_iteratedDeriv_last3 {a : ℕ}
    {f : ℂ × ComplexSpace a × ℂ → ℂ} {O : Set (ℂ × ComplexSpace a × ℂ)}
    (hO : IsOpen O) (hf : AnalyticOnNhd ℂ f O) (n : ℕ) :
    AnalyticOnNhd ℂ (fun x => iteratedDeriv n (fun u => f (x.1, x.2.1, u)) x.2.2) O := by
  let v : ℂ × ComplexSpace a × ℂ := (0, 0, 1)
  refine (analyticOnNhd_iteratedDeriv_translate hO hf v n).congr hO ?_
  intro x _hx
  have hshift := congr_fun
    (iteratedDeriv_comp_const_add n (fun u => f (x.1, x.2.1, u)) x.2.2) 0
  simp only [add_zero] at hshift
  have hfun : (fun t : ℂ => f (x + t • v)) =
      (fun t : ℂ => f (x.1, x.2.1, x.2.2 + t)) := by
    funext t
    exact congr_arg f (add_smul_last3 x t)
  exact (congr_arg (fun φ : ℂ → ℂ => iteratedDeriv n φ 0) hfun).trans hshift

/-- A slice of a jointly analytic function, with every variable but the state held fixed, is analytic. -/
private lemma slice_analytic4 {a : ℕ} {f : ℂ × ℂ × ComplexSpace a × ℂ → ℂ}
    {O : Set (ℂ × ℂ × ComplexSpace a × ℂ)} (hf : AnalyticOnNhd ℂ f O)
    {q z : ℂ} {w : ComplexSpace a} {c : ℂ} {ρ : ℝ}
    (hmem : ∀ u ∈ Metric.ball c ρ, (q, z, w, u) ∈ O) :
    AnalyticOnNhd ℂ (fun u => f (q, z, w, u)) (Metric.ball c ρ) := by
  intro u hu
  have hwu : AnalyticAt ℂ (fun v : ℂ => ((w, v) : ComplexSpace a × ℂ)) u :=
    analyticAt_const.prod analyticAt_id
  have hzwu : AnalyticAt ℂ (fun v : ℂ => (z, (w, v))) u :=
    analyticAt_const.prod hwu
  have hembed : AnalyticAt ℂ (fun v : ℂ => (q, (z, (w, v)))) u :=
    analyticAt_const.prod hzwu
  exact AnalyticAt.comp (f := fun v : ℂ => (q, z, w, v)) (x := u) (hf _ (hmem u hu)) hembed

/-- A slice of a jointly analytic formal coefficient is analytic in the state. -/
private lemma slice_analytic3 {a : ℕ} {f : ℂ × ComplexSpace a × ℂ → ℂ}
    {O : Set (ℂ × ComplexSpace a × ℂ)} (hf : AnalyticOnNhd ℂ f O)
    {z : ℂ} {w : ComplexSpace a} {c : ℂ} {ρ : ℝ}
    (hmem : ∀ u ∈ Metric.ball c ρ, (z, w, u) ∈ O) :
    AnalyticOnNhd ℂ (fun u => f (z, w, u)) (Metric.ball c ρ) := by
  intro u hu
  have hwu : AnalyticAt ℂ (fun v : ℂ => ((w, v) : ComplexSpace a × ℂ)) u :=
    analyticAt_const.prod analyticAt_id
  have hembed : AnalyticAt ℂ (fun v : ℂ => (z, (w, v))) u :=
    analyticAt_const.prod hwu
  exact AnalyticAt.comp (f := fun v : ℂ => (z, w, v)) (x := u) (hf _ (hmem u hu)) hembed

/-- Cauchy's estimate at a point of the half disc, from a bound on the full disc. -/
private lemma cauchy_half {f : ℂ → ℂ} {c : ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball c ρ))
    (hM : ∀ z ∈ Metric.ball c ρ, ‖f z‖ ≤ M) {u : ℂ}
    (hu : u ∈ Metric.ball c (ρ / 2)) (n : ℕ) :
    ‖iteratedDeriv n f u‖ ≤ (n.factorial : ℝ) * M * (2 / ρ) ^ n := by
  have hhalf : 0 < ρ / 2 := half_pos hρ
  have hsub : Metric.closedBall u (ρ / 2) ⊆ Metric.ball c ρ := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball] at hu ⊢
    have htri : dist z c ≤ dist z u + dist u c := dist_triangle z u c
    have hsum : dist z u + dist u c < ρ / 2 + ρ / 2 := by linarith
    have hρeq : ρ / 2 + ρ / 2 = ρ := by ring
    linarith
  have hdc : DiffContOnCl ℂ f (Metric.ball u (ρ / 2)) :=
    hf.differentiableOn.diffContOnCl_ball hsub
  have hsph : ∀ z ∈ Metric.sphere u (ρ / 2), ‖f z‖ ≤ M := by
    intro z hz
    exact hM z (hsub (Metric.sphere_subset_closedBall hz))
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hhalf hdc hsph
  have hinv : ((ρ / 2) ^ n)⁻¹ = (2 / ρ) ^ n := by rw [← inv_pow, inv_div]
  calc ‖iteratedDeriv n f u‖ ≤ n.factorial * M / (ρ / 2) ^ n := hC
    _ = (n.factorial : ℝ) * M * ((ρ / 2) ^ n)⁻¹ := by rw [div_eq_mul_inv]
    _ = (n.factorial : ℝ) * M * (2 / ρ) ^ n := by rw [hinv]

/-- `(2 / ρ) ^ n` is at most `(4 / ρ) ^ n`. -/
private lemma cauchy_two_le_four {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    (n.factorial : ℝ) * (2 / ρ) ^ n ≤ (n.factorial : ℝ) * (4 / ρ) ^ n := by
  have h24 : (2 : ℝ) / ρ ≤ 4 / ρ := by
    rw [div_le_div_iff_of_pos_right hρ]
    norm_num
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h24 n) (by positivity)

/-- The Cauchy bound on the half disc is at most `M` times the enlarged factor. -/
private lemma mul_cauchy_le {ρ M factor : ℝ} {n : ℕ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hfactor : (n.factorial : ℝ) * (4 / ρ) ^ n ≤ factor) :
    (n.factorial : ℝ) * M * (2 / ρ) ^ n ≤ M * factor := by
  calc (n.factorial : ℝ) * M * (2 / ρ) ^ n
      = M * ((n.factorial : ℝ) * (2 / ρ) ^ n) := by ring
    _ ≤ M * ((n.factorial : ℝ) * (4 / ρ) ^ n) :=
        mul_le_mul_of_nonneg_left (cauchy_two_le_four hρ n) hM
    _ ≤ M * factor := mul_le_mul_of_nonneg_left hfactor hM

/-- The iterated derivative passes through a difference. -/
private lemma norm_iteratedDeriv_sub_le {f g : ℂ → ℂ} {u : ℂ} {n : ℕ} {B : ℝ}
    (hf : ContDiffAt ℂ n f u) (hg : ContDiffAt ℂ n g u)
    (hB : ‖iteratedDeriv n (fun z => f z - g z) u‖ ≤ B) :
    ‖iteratedDeriv n f u - iteratedDeriv n g u‖ ≤ B := by
  rwa [iteratedDeriv_fun_sub hf hg] at hB

/-- On the wide clock room the inner entry is analytic in the state at the charge arguments. -/
private lemma inner_slice_at_charge {a d : ℕ} (hd : 0 < d) {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (hr : Hilbert16.AdditiveA.additiveAChargeRadius d ≤ r) (hθ₀ : 1 ≤ θ₀)
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) {q Q : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper) {R : ℝ}
    (hR : R ≤ 4 * 2 * ‖Q‖) (hqn : ‖q‖ < 2 * R) {w : ComplexSpace a} (hw : w ∈ room) :
    AnalyticOnNhd ℂ (fun u => G.inner R q (chargeArguments d q Q 0) w u)
      (Metric.ball G.center G.radius) := by
  refine slice_analytic4 (G.inner_analytic R) ?_
  intro u hu
  have hwide := Hilbert16.AdditiveA.chargeArguments_wide hd hθ₀ upper hqQ hR
  have hqroom : q ∈ additiveInnerRoom θ₀ α₀ upper := ⟨hqQ.1, hqQ.2.2.2.1⟩
  have hζ : ‖chargeArguments d q Q 0‖ < 2 * r := by
    have hle : ‖chargeArguments d q Q 0‖ ≤ ‖chargeArguments d q Q‖ :=
      norm_le_pi_norm (chargeArguments d q Q) (0 : Fin 5)
    have hball : ‖chargeArguments d q Q‖ <
        2 * Hilbert16.AdditiveA.additiveAChargeRadius d := by
      simpa [Metric.mem_ball, dist_zero_right] using hwide.1
    have hrad : 2 * Hilbert16.AdditiveA.additiveAChargeRadius d ≤ 2 * r :=
      mul_le_mul_of_nonneg_left hr (by norm_num)
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hball hrad)
  exact ⟨hqroom, hqn, hζ, hw, hwide.2, hu⟩

/-- The state derivative of order `l` of a parametric inner family is a parametric inner family on the half disc, linked to the state
derivative of a linked actual quantity that is analytic in the state.
Proof sketch. `G'.inner R q z w u := iteratedDeriv l (G.inner R q z w ·) u`, `G'.innerFormal k z w u := iteratedDeriv l
(G.innerFormal k z w ·) u`, centre `G.center`, radius `G.radius / 2`, same formal radius, `gevrey := G.gevrey · l! · (4 / G.radius)^l + 1`
(enlarged so that `1 ≤ gevrey` and `(k+1)`-th powers dominate). Every estimate is the Cauchy estimate for the `l`-th derivative on the disc
`ball u (G.radius / 2) ⊆ ball G.center G.radius` (`Complex.norm_iteratedDeriv_le`-type, or `iteratedDeriv` via the Cauchy integral
`circleIntegral`): bound (`G.inner_bound`), anchor (applied to the difference `G_R - G_{R'}`, `G.inner_anchor`), formal bound and the formal
remainder (applied to `G.inner - ∑_{k<J} G.innerFormal k · q⁻¹^k`, `G.inner_formal`), and the link (applied to `g - G`, `hG`; both analytic in
the state: `hg`, and `G.inner_analytic` at the charge arguments, which satisfy `InnerValid` on the wide room by `AdditiveA.chargeArguments_wide`
and `hr`). Analyticity: the state derivative of a jointly analytic function is jointly analytic (Cauchy integral in
the state with the other variables as parameters, or `AnalyticOnNhd` of `iteratedFDeriv` composed with the evaluation at the unit vector).
Source: `06-additive.tex:1162–1176`. -/
theorem SlowChargeInnerParam.exists_deriv {a : ℕ} {d : ℕ} (hd : 0 < d) {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} (hr : Hilbert16.AdditiveA.additiveAChargeRadius d ≤ r) (hθ₀ : 1 ≤ θ₀)
    (hroom : IsOpen room) (G : SlowChargeInnerParam d r θ₀ α₀ room upper) (l : ℕ)
    {g : ℝ → ℂ → ℂ → ComplexSpace a → ℂ → ℂ} (hG : SlowChargeInnerParamLink s₀ G g)
    (hg : ∀ R q Q w, AnalyticOnNhd ℂ (g R q Q w) (Metric.ball G.center G.radius)) :
    ∃ G' : SlowChargeInnerParam d r θ₀ α₀ room upper, G'.center = G.center ∧ G'.radius = G.radius / 2 ∧
      (∀ R q z w u, G'.inner R q z w u = iteratedDeriv l (fun v => G.inner R q z w v) u) ∧
      (∀ k z w u, G'.innerFormal k z w u = iteratedDeriv l (fun v => G.innerFormal k z w v) u) ∧
      SlowChargeInnerParamLink s₀ G' (fun R q Q w u => iteratedDeriv l (fun v => g R q Q w v) u) := by
  let factor : ℝ := (l.factorial : ℝ) * (4 / G.radius) ^ l
  have hfactor : 0 < factor := by
    exact mul_pos (by exact_mod_cast Nat.factorial_pos l)
      (pow_pos (div_pos (by norm_num) G.radius_pos) l)
  let gevrey' : ℝ := G.gevrey * (factor + 1)
  have hgev : 1 ≤ gevrey' := by
    have h1 : (1 : ℝ) ≤ factor + 1 := by linarith [hfactor.le]
    calc (1 : ℝ) ≤ G.gevrey := G.one_le_gevrey
      _ = G.gevrey * 1 := by ring
      _ ≤ G.gevrey * (factor + 1) :=
          mul_le_mul_of_nonneg_left h1 (by linarith [G.one_le_gevrey])
  have hhalf : Metric.ball G.center (G.radius / 2) ⊆ Metric.ball G.center G.radius :=
    Metric.ball_subset_ball (half_le_self G.radius_pos.le)
  have hrpos : 0 < r := by
    have hrad : 0 < Hilbert16.AdditiveA.additiveAChargeRadius d := by
      unfold Hilbert16.AdditiveA.additiveAChargeRadius
      positivity
    exact lt_of_lt_of_le hrad hr
  let G' : SlowChargeInnerParam d r θ₀ α₀ room upper := {
    center := G.center
    radius := G.radius / 2
    radius_pos := half_pos G.radius_pos
    inner := fun R q z w u => iteratedDeriv l (fun v => G.inner R q z w v) u
    innerFormal := fun k z w u => iteratedDeriv l (fun v => G.innerFormal k z w v) u
    formalRadius := G.formalRadius
    formalRadius_gt := G.formalRadius_gt
    gevrey := gevrey'
    one_le_gevrey := hgev
    inner_analytic := fun R =>
      analyticOnNhd_iteratedDeriv_last4
        (isOpen_stateDom θ₀ α₀ upper d r R (G.radius / 2) room hroom G.center)
        ((G.inner_analytic R).mono (stateDom_mono (half_le_self G.radius_pos.le))) l
    inner_bound := by
      intro R q z w u hV hw hu
      rcases hV with ⟨hq, hqn, hz, hcap⟩
      have hslice : AnalyticOnNhd ℂ (fun v => G.inner R q z w v)
          (Metric.ball G.center G.radius) :=
        slice_analytic4 (G.inner_analytic R) (fun v hv => ⟨hq, hqn, hz, hw, hcap, hv⟩)
      have hbd : ∀ v ∈ Metric.ball G.center G.radius, ‖G.inner R q z w v‖ ≤ G.gevrey :=
        fun v hv => G.inner_bound R q z w v ⟨hq, hqn, hz, hcap⟩ hw hv
      have hM0 : 0 ≤ G.gevrey := by linarith [G.one_le_gevrey]
      have hC := cauchy_half G.radius_pos hslice hbd hu l
      have hle := hC.trans (mul_cauchy_le G.radius_pos hM0 le_rfl)
      have hfac : G.gevrey * factor ≤ gevrey' := by
        exact mul_le_mul_of_nonneg_left (by linarith : factor ≤ factor + 1) hM0
      exact hle.trans hfac
    inner_anchor := by
      obtain ⟨c₀, A₀, P₀, hc₀, hA₀, hP₀, hanchor⟩ := G.inner_anchor
      refine ⟨c₀, A₀ * factor, P₀, hc₀, mul_pos hA₀ hfactor, hP₀, ?_⟩
      intro R R' q z w u hR1 hRR hR2 hq hqn hz hw hcap hu
      have hqn' : ‖q‖ < 2 * R' := by
        have hmul : 2 * R ≤ 2 * R' := mul_le_mul_of_nonneg_left hRR (by norm_num)
        linarith
      have hcapR : ‖z‖ ^ d * R < 128 * ‖q‖ :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hRR (pow_nonneg (norm_nonneg z) d)) hcap
      have hslice : AnalyticOnNhd ℂ (fun v => G.inner R q z w v)
          (Metric.ball G.center G.radius) :=
        slice_analytic4 (G.inner_analytic R) (fun v hv => ⟨hq, hqn, hz, hw, hcapR, hv⟩)
      have hslice' : AnalyticOnNhd ℂ (fun v => G.inner R' q z w v)
          (Metric.ball G.center G.radius) :=
        slice_analytic4 (G.inner_analytic R') (fun v hv => ⟨hq, hqn', hz, hw, hcap, hv⟩)
      have hdiff : AnalyticOnNhd ℂ (fun v => G.inner R q z w v - G.inner R' q z w v)
          (Metric.ball G.center G.radius) := hslice.sub hslice'
      set M : ℝ := A₀ * (1 + R) ^ P₀ * Real.exp (-c₀ * R)
      have hbase : 0 < (1 + R) ^ P₀ := Real.rpow_pos_of_pos (by linarith) P₀
      have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg hA₀.le hbase.le) (Real.exp_pos _).le
      have hbd : ∀ v ∈ Metric.ball G.center G.radius,
          ‖G.inner R q z w v - G.inner R' q z w v‖ ≤ M := by
        intro v hv
        simpa [M] using hanchor R R' q z w v hR1 hRR hR2 hq hqn hz hw hcap hv
      have hC := cauchy_half G.radius_pos hdiff hbd hu l
      have hle : ‖iteratedDeriv l (fun v => G.inner R q z w v - G.inner R' q z w v) u‖ ≤
          M * factor := hC.trans (mul_cauchy_le G.radius_pos hM0 le_rfl)
      have huF : u ∈ Metric.ball G.center G.radius := hhalf hu
      have hsub := norm_iteratedDeriv_sub_le ((hslice u huF).contDiffAt)
        ((hslice' u huF).contDiffAt) hle
      refine hsub.trans ?_
      simp only [M]
      ring_nf
      exact le_rfl
    innerFormal_analytic := fun k =>
      analyticOnNhd_iteratedDeriv_last3
        (isOpen_formalDom G.formalRadius (G.radius / 2) room hroom G.center)
        ((G.innerFormal_analytic k).mono (formalDom_mono (half_le_self G.radius_pos.le))) l
    innerFormal_bound := by
      intro k z w u hz hw hu
      have hzmem : z ∈ Metric.ball (0 : ℂ) G.formalRadius := by
        simpa [Metric.mem_ball, dist_zero_right] using hz
      have hslice : AnalyticOnNhd ℂ (fun v => G.innerFormal k z w v)
          (Metric.ball G.center G.radius) :=
        slice_analytic3 (G.innerFormal_analytic k) (fun v hv => ⟨hzmem, hw, hv⟩)
      set M : ℝ := G.gevrey ^ (k + 1) * (k.factorial : ℝ)
      have hbd : ∀ v ∈ Metric.ball G.center G.radius, ‖G.innerFormal k z w v‖ ≤ M :=
        fun v hv => by simpa [M] using G.innerFormal_bound k z w v hz hw hv
      have hM0 : 0 ≤ M :=
        mul_nonneg (pow_nonneg (by linarith [G.one_le_gevrey]) _) (Nat.cast_nonneg _)
      have hC := cauchy_half G.radius_pos hslice hbd hu l
      have hle : ‖iteratedDeriv l (fun v => G.innerFormal k z w v) u‖ ≤ M * factor :=
        hC.trans (mul_cauchy_le G.radius_pos hM0 le_rfl)
      have hA : (1 : ℝ) ≤ factor + 1 := by linarith [hfactor.le]
      have hpow : factor + 1 ≤ (factor + 1) ^ (k + 1) :=
        le_self_pow₀ hA (Nat.succ_ne_zero k)
      have hfac : factor ≤ (factor + 1) ^ (k + 1) :=
        le_trans (by linarith : factor ≤ factor + 1) hpow
      have hdom : G.gevrey ^ (k + 1) * factor ≤ gevrey' ^ (k + 1) := by
        calc G.gevrey ^ (k + 1) * factor
            ≤ G.gevrey ^ (k + 1) * (factor + 1) ^ (k + 1) :=
              mul_le_mul_of_nonneg_left hfac (pow_nonneg (by linarith [G.one_le_gevrey]) _)
          _ = (G.gevrey * (factor + 1)) ^ (k + 1) := by rw [← mul_pow]
      calc ‖iteratedDeriv l (fun v => G.innerFormal k z w v) u‖ ≤ M * factor := hle
        _ = (G.gevrey ^ (k + 1) * factor) * (k.factorial : ℝ) := by simp only [M]; ring
        _ ≤ gevrey' ^ (k + 1) * (k.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right hdom (by positivity)
    inner_formal := by
      obtain ⟨proportion₀, hprop₀, hprop⟩ := G.inner_formal
      refine ⟨proportion₀, hprop₀, ?_⟩
      intro proportion hp hple
      obtain ⟨decay, C₀, hdecay, hC₀, htail⟩ := hprop proportion hp hple
      refine ⟨decay, C₀ * factor, hdecay, mul_pos hC₀ hfactor, ?_⟩
      intro R q z w u hV hw hu J hJ1 hJ2
      rcases hV with ⟨hq, hqn, hz, hcap⟩
      have hzF : ‖z‖ < G.formalRadius := by
        have h2r : ‖z‖ < 2 * r := hz
        have h4 : 2 * r < 4 * r := by linarith
        linarith [G.formalRadius_gt]
      have hzmem : z ∈ Metric.ball (0 : ℂ) G.formalRadius := by
        simpa [Metric.mem_ball, dist_zero_right] using hzF
      have huF : u ∈ Metric.ball G.center G.radius := hhalf hu
      have hIn : AnalyticOnNhd ℂ (fun v => G.inner R q z w v)
          (Metric.ball G.center G.radius) :=
        slice_analytic4 (G.inner_analytic R) (fun v hv => ⟨hq, hqn, hz, hw, hcap, hv⟩)
      have hFormal (k : ℕ) : AnalyticOnNhd ℂ (fun v => G.innerFormal k z w v)
          (Metric.ball G.center G.radius) :=
        slice_analytic3 (G.innerFormal_analytic k) (fun v hv => ⟨hzmem, hw, hv⟩)
      have hTerm : ∀ k ∈ Finset.range J, AnalyticOnNhd ℂ
          (fun v => G.innerFormal k z w v * q⁻¹ ^ k) (Metric.ball G.center G.radius) :=
        fun k _ => (hFormal k).mul analyticOnNhd_const
      have hSum : AnalyticOnNhd ℂ
          (fun v => ∑ k ∈ Finset.range J, G.innerFormal k z w v * q⁻¹ ^ k)
          (Metric.ball G.center G.radius) :=
        Finset.analyticOnNhd_fun_sum (Finset.range J) hTerm
      have hdiff : AnalyticOnNhd ℂ (fun v => G.inner R q z w v -
          ∑ k ∈ Finset.range J, G.innerFormal k z w v * q⁻¹ ^ k)
          (Metric.ball G.center G.radius) := hIn.sub hSum
      set M : ℝ := C₀ * Real.exp (-(decay * ‖q‖))
      have hM0 : 0 ≤ M := mul_nonneg hC₀.le (Real.exp_pos _).le
      have hbd : ∀ v ∈ Metric.ball G.center G.radius, ‖G.inner R q z w v -
          ∑ k ∈ Finset.range J, G.innerFormal k z w v * q⁻¹ ^ k‖ ≤ M := by
        intro v hv
        simpa [M] using htail R q z w v ⟨hq, hqn, hz, hcap⟩ hw hv J hJ1 hJ2
      have hC := cauchy_half G.radius_pos hdiff hbd hu l
      have hle : ‖iteratedDeriv l (fun v => G.inner R q z w v -
          ∑ k ∈ Finset.range J, G.innerFormal k z w v * q⁻¹ ^ k) u‖ ≤ M * factor :=
        hC.trans (mul_cauchy_le G.radius_pos hM0 le_rfl)
      have hFc : ContDiffAt ℂ l (fun v => G.inner R q z w v) u := (hIn u huF).contDiffAt
      have hTk : ∀ k ∈ Finset.range J,
          ContDiffAt ℂ l (fun v => G.innerFormal k z w v * q⁻¹ ^ k) u :=
        fun k hk => (hTerm k hk u huF).contDiffAt
      have hSc : ContDiffAt ℂ l
          (fun v => ∑ k ∈ Finset.range J, G.innerFormal k z w v * q⁻¹ ^ k) u :=
        ContDiffAt.sum hTk
      have hlin : iteratedDeriv l (fun v => G.inner R q z w v -
          ∑ k ∈ Finset.range J, G.innerFormal k z w v * q⁻¹ ^ k) u =
          iteratedDeriv l (fun v => G.inner R q z w v) u -
            ∑ k ∈ Finset.range J, iteratedDeriv l (fun v => G.innerFormal k z w v) u *
              q⁻¹ ^ k := by
        rw [iteratedDeriv_fun_sub hFc hSc, iteratedDeriv_fun_sum hTk]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        exact iteratedDeriv_mul_const_field _ _
      rw [hlin] at hle
      refine hle.trans ?_
      simp only [M]
      ring_nf
      exact le_rfl
  }
  refine ⟨G', rfl, rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, ?_⟩
  obtain ⟨T, decay, C₀, hdecay, hC₀, hlink⟩ := hG
  refine ⟨T, decay, C₀ * factor, hdecay, mul_pos hC₀ hfactor, ?_⟩
  intro q Q hqQ hT w hw R hQle hRle hqn u hu
  have huF : u ∈ Metric.ball G.center G.radius := hhalf hu
  have hIn := inner_slice_at_charge hd hr hθ₀ G hqQ hRle hqn hw
  have hgA : AnalyticOnNhd ℂ (g R q Q w) (Metric.ball G.center G.radius) := hg R q Q w
  have hdiff : AnalyticOnNhd ℂ
      (fun v => g R q Q w v - G.inner R q (chargeArguments d q Q 0) w v)
      (Metric.ball G.center G.radius) := hgA.sub hIn
  set M : ℝ := C₀ * Real.exp (-(decay * ‖Q‖))
  have hM0 : 0 ≤ M := mul_nonneg hC₀.le (Real.exp_pos _).le
  have hbd : ∀ v ∈ Metric.ball G.center G.radius,
      ‖g R q Q w v - G.inner R q (chargeArguments d q Q 0) w v‖ ≤ M := by
    intro v hv
    simpa [M] using hlink q Q hqQ hT w hw R hQle hRle hqn v hv
  have hC := cauchy_half G.radius_pos hdiff hbd hu l
  have hle : ‖iteratedDeriv l (fun v => g R q Q w v -
      G.inner R q (chargeArguments d q Q 0) w v) u‖ ≤ M * factor :=
    hC.trans (mul_cauchy_le G.radius_pos hM0 le_rfl)
  have hsub := norm_iteratedDeriv_sub_le ((hgA u huF).contDiffAt) ((hIn u huF).contDiffAt) hle
  refine hsub.trans ?_
  simp only [M]
  ring_nf
  exact le_rfl

end Hilbert16.AdditiveB
