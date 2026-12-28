import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.Blueprint.Controls
/-! # Neighbouring anchors of the fringe coefficients of a slow expansion -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner chargeArguments chargeSeries
  chargeProfileSum)
open Hilbert16.OneRateLayers (smallTaylorCoeff)
open scoped BigOperators

namespace SlowChargeExpansion

variable {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}

/-- A function holomorphic on a ball is Lipschitz on the closed half ball, with constant `4 M / ρ`, where
`M` bounds it on the ball. The difference is estimated along the complex line through the two points: the
Cauchy estimate on discs of radius `ρ / (4 ‖u - u'‖)` bounds the derivative along the real segment, and the
mean value inequality integrates it. -/
private theorem lipschitz_on_half_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (c : E) {ρ M : ℝ} (hρ : 0 < ρ) (hd : DifferentiableOn ℂ f (Metric.ball c ρ))
    (hM : ∀ x ∈ Metric.ball c ρ, ‖f x‖ ≤ M) {u u' : E}
    (hu : u ∈ Metric.closedBall c (ρ / 2)) (hu' : u' ∈ Metric.closedBall c (ρ / 2)) :
    ‖f u - f u'‖ ≤ 4 * M / ρ * ‖u - u'‖ := by
  by_cases hv : u - u' = 0
  · have huu : u = u' := sub_eq_zero.mp hv
    simp [huu]
  set v : E := u - u' with hv_def
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hρne : ρ ≠ 0 := hρ.ne'
  have hvne : ‖v‖ ≠ 0 := hvpos.ne'
  have hδpos : 0 < ρ / (4 * ‖v‖) := by positivity
  have hδv : ρ / (4 * ‖v‖) * ‖v‖ = ρ / 4 := by
    field_simp
  have hsv : ∀ s : ℝ, (s : ℂ) • v = s • v := fun s =>
    (RCLike.real_smul_eq_coe_smul (K := ℂ) s v).symm
  -- the real segment from `u'` to `u` stays in the closed half ball
  have hseg : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → u' + (s : ℂ) • v ∈ Metric.closedBall c (ρ / 2) := by
    intro s hs0 hs1
    have hconv := (convex_closedBall c (ρ / 2)).add_smul_sub_mem hu' hu
      (⟨hs0, hs1⟩ : s ∈ Set.Icc (0 : ℝ) 1)
    rw [hsv s]
    exact hconv
  -- holomorphy of the restriction to the complex line
  have hline : ∀ t : ℂ, u' + t • v ∈ Metric.ball c ρ →
      DifferentiableAt ℂ (fun t : ℂ => f (u' + t • v)) t := by
    intro t ht
    have hlin : HasDerivAt (fun t : ℂ => u' + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add u'
    exact (hd.differentiableAt (Metric.isOpen_ball.mem_nhds ht)).comp t hlin.differentiableAt
  -- points of the disc of radius `ρ / (4 ‖v‖)` around a segment point stay in the ball
  have hnear : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ t : ℂ, ‖t - s‖ ≤ ρ / (4 * ‖v‖) →
      u' + t • v ∈ Metric.ball c ρ := by
    intro s hs0 hs1 t ht
    rw [Metric.mem_ball, dist_eq_norm]
    have hs := hseg s hs0 hs1
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    have key : u' + t • v - c = (u' + (s : ℂ) • v - c) + (t - s) • v := by
      rw [sub_smul]
      abel
    rw [key]
    calc ‖(u' + (s : ℂ) • v - c) + (t - s) • v‖
        ≤ ‖u' + (s : ℂ) • v - c‖ + ‖(t - s) • v‖ := norm_add_le _ _
      _ ≤ ρ / 2 + ρ / (4 * ‖v‖) * ‖v‖ := by
          rw [norm_smul]
          exact add_le_add hs (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
      _ < ρ := by
          rw [hδv]
          linarith
  -- Cauchy estimate for the derivative along the line at segment points
  have hcauchy : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ‖deriv (fun t : ℂ => f (u' + t • v)) (s : ℂ)‖ ≤ M / (ρ / (4 * ‖v‖)) := by
    intro s hs0 hs1
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδpos
    · apply DifferentiableOn.diffContOnCl
      intro t ht
      apply DifferentiableAt.differentiableWithinAt
      apply hline
      apply hnear s hs0 hs1 t
      have ht' := Metric.closure_ball_subset_closedBall ht
      rw [Metric.mem_closedBall, dist_eq_norm] at ht'
      exact ht'
    · intro z hz
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      exact hM _ (hnear s hs0 hs1 z hz.le)
  -- the restriction to the real segment is differentiable
  have hreal : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      HasDerivAt (fun y : ℝ => f (u' + (y : ℂ) • v)) (deriv (fun t : ℂ => f (u' + t • v)) (s : ℂ)) s := by
    intro s hs0 hs1
    have hmem : u' + (s : ℂ) • v ∈ Metric.ball c ρ :=
      hnear s hs0 hs1 (s : ℂ) (by rw [sub_self, norm_zero]; exact hδpos.le)
    exact (hline (s : ℂ) hmem).hasDerivAt.comp_ofReal
  -- mean value inequality on `[0, 1]`
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := fun y : ℝ => f (u' + (y : ℂ) • v)) (s := Set.Icc (0 : ℝ) 1)
    (C := M / (ρ / (4 * ‖v‖)))
    (fun x hx => (hreal x hx.1 hx.2).differentiableAt)
    (fun x hx => by
      rw [(hreal x hx.1 hx.2).deriv]
      exact hcauchy x hx.1 hx.2)
    (convex_Icc 0 1) (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have e1 : u' + ((1 : ℝ) : ℂ) • v = u := by simp [hv_def]
  have e0 : u' + ((0 : ℝ) : ℂ) • v = u' := by simp
  simp only [e1, e0, sub_zero, norm_one, mul_one] at hmv
  calc ‖f u - f u'‖ ≤ M / (ρ / (4 * ‖v‖)) := hmv
    _ = 4 * M / ρ * ‖v‖ := by field_simp

/-- Uniform constants for finitely many positive constants: a common lower bound for the decay rates,
a common upper bound for the amplitudes and for the polynomial exponents. -/
private theorem exists_uniform_pos {ι : Type*} [Finite ι] (c A P : ι → ℝ)
    (hc : ∀ i, 0 < c i) (hA : ∀ i, 0 < A i) (hP : ∀ i, 0 < P i) :
    ∃ c₀ A₀ P₀ : ℝ, 0 < c₀ ∧ 0 < A₀ ∧ 0 < P₀ ∧ ∀ i, c₀ ≤ c i ∧ A i ≤ A₀ ∧ P i ≤ P₀ := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, 1, 1, one_pos, one_pos, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₁, hi₁⟩ := Finite.exists_min c
    obtain ⟨i₂, hi₂⟩ := Finite.exists_max A
    obtain ⟨i₃, hi₃⟩ := Finite.exists_max P
    exact ⟨c i₁, A i₂, P i₃, hc i₁, hA i₂, hP i₃, fun i => ⟨hi₁ i, hi₂ i, hi₃ i⟩⟩

/-- Uniform neighbouring-anchor bound for a finite family of inner factors. -/
private theorem exists_uniform_inner {ι : Type*} [Finite ι]
    (I : ι → SlowChargeInner d r θ₀ α₀ room upper) :
    ∃ c A P : ℝ, 0 < c ∧ 0 < A ∧ 0 < P ∧ ∀ i : ι, ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a),
      1 ≤ R → R ≤ R' → R' ≤ 2 * R → q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r →
        w ∈ room → ‖z‖ ^ d * R' < 128 * ‖q‖ →
          ‖(I i).inner R q z w - (I i).inner R' q z w‖ ≤ A * (1 + R) ^ P * Real.exp (-c * R) := by
  have hex : ∀ i : ι, ∃ c A P : ℝ, 0 < c ∧ 0 < A ∧ 0 < P ∧ ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a),
      1 ≤ R → R ≤ R' → R' ≤ 2 * R → q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r →
        w ∈ room → ‖z‖ ^ d * R' < 128 * ‖q‖ →
          ‖(I i).inner R q z w - (I i).inner R' q z w‖ ≤ A * (1 + R) ^ P * Real.exp (-c * R) :=
    fun i => (I i).inner_anchor
  choose c A P hc hA hP hb using hex
  obtain ⟨c₀, A₀, P₀, hc₀, hA₀, hP₀, hle⟩ := exists_uniform_pos c A P hc hA hP
  refine ⟨c₀, A₀, P₀, hc₀, hA₀, hP₀, fun i R R' q z w h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
  obtain ⟨hcle, hAle, hPle⟩ := hle i
  have hR0 : 0 ≤ R := by linarith
  have e1 : (1 + R) ^ P i ≤ (1 + R) ^ P₀ := Real.rpow_le_rpow_of_exponent_le (by linarith) hPle
  have e2 : Real.exp (-c i * R) ≤ Real.exp (-c₀ * R) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hcle hR0])
  have hpow : 0 ≤ (1 + R) ^ P i := Real.rpow_nonneg (by linarith) _
  have hpow₀ : 0 ≤ (1 + R) ^ P₀ := Real.rpow_nonneg (by linarith) _
  refine (hb i R R' q z w h1 h2 h3 h4 h5 h6 h7 h8).trans ?_
  exact mul_le_mul (mul_le_mul hAle e1 hpow hA₀.le) e2 (Real.exp_pos _).le
    (mul_nonneg hA₀.le hpow₀)

/-- The fringe coefficient of one term at two anchors differs by the Lipschitz bound of the outer series
times the inner differences. -/
private theorem term_fringe_anchor (T : SlowChargeTerm d r θ₀ α₀ room upper) (G c A P : ℝ)
    (hG : T.outer.gevrey ≤ G) (hA : 0 ≤ A)
    (hinner : ∀ i : Fin T.slots, ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a),
      1 ≤ R → R ≤ R' → R' ≤ 2 * R → q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r →
        w ∈ room → ‖z‖ ^ d * R' < 128 * ‖q‖ →
          ‖(T.inner i).inner R q z w - (T.inner i).inner R' q z w‖ ≤ A * (1 + R) ^ P * Real.exp (-c * R))
    (j : ℕ) (R R' : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a)
    (hR1 : 1 ≤ R) (hRR' : R ≤ R') (hR'R : R' ≤ 2 * R) (hq : q ∈ additiveInnerRoom θ₀ α₀ upper)
    (hqR : ‖q‖ < 2 * R) (hζ : ζ ∈ Metric.ball 0 (2 * r)) (hw : w ∈ room)
    (hR' : ‖ζ 0‖ ^ d * R' < 128 * ‖q‖) :
    ‖T.fringeCoeff j R q ζ w - T.fringeCoeff j R' q ζ w‖ ≤
      4 / T.outer.radius * (G ^ (j + 1) * (j.factorial : ℝ) * (A * (1 + R) ^ P * Real.exp (-c * R))) := by
  have hζ0 : ‖ζ 0‖ < 2 * r := lt_of_le_of_lt (norm_le_pi_norm ζ 0) (mem_ball_zero_iff.mp hζ)
  have hR0 : 0 ≤ R := by linarith
  have hρ : 0 < T.outer.radius := T.outer.radius_pos
  have hMx : 0 ≤ T.outer.gevrey := le_trans zero_le_one T.outer.one_le_gevrey
  have hZ0 : 0 ≤ A * (1 + R) ^ P * Real.exp (-c * R) :=
    mul_nonneg (mul_nonneg hA (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le
  have hRb : ‖ζ 0‖ ^ d * R < 128 * ‖q‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hRR' (pow_nonneg (norm_nonneg _) d)) hR'
  -- the inner kernels at both anchors lie in the closed half ball of the outer series
  have hcl : ∀ R0 : ℝ, ‖q‖ < 2 * R0 → ‖ζ 0‖ ^ d * R0 < 128 * ‖q‖ →
      T.args R0 q (ζ 0) w ∈ Metric.closedBall T.outer.center (T.outer.radius / 2) := by
    intro R0 h1 h2
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by linarith)]
    intro i
    exact T.inner_mem i R0 q (ζ 0) w hq h1 hζ0 hw h2
  have hdiff : DifferentiableOn ℂ (fun u => T.outer.outer j q ζ w u)
      (Metric.ball T.outer.center T.outer.radius) := by
    intro u hu
    have hA' := T.outer.outer_analytic j (q, ζ, w, u) ⟨hq, hζ, hw, hu⟩
    have hG' : DifferentiableAt ℂ
        (fun u : ComplexSpace T.slots => ((q, ζ, w, u) : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace T.slots))
        u :=
      (differentiableAt_const q).prodMk
        ((differentiableAt_const ζ).prodMk ((differentiableAt_const w).prodMk differentiableAt_id))
    exact ((hA'.differentiableAt).comp u hG').differentiableWithinAt
  have hbound : ∀ x ∈ Metric.ball T.outer.center T.outer.radius,
      ‖T.outer.outer j q ζ w x‖ ≤ T.outer.gevrey ^ (j + 1) * (j.factorial : ℝ) :=
    fun x hx => T.outer.outer_bound j q ζ w x hq hζ hw hx
  have hL := lipschitz_on_half_ball (fun x => T.outer.outer j q ζ w x) T.outer.center hρ hdiff hbound
    (hcl R hqR hRb) (hcl R' (lt_of_lt_of_le hqR (by linarith)) hR')
  have hdist : ‖T.args R q (ζ 0) w - T.args R' q (ζ 0) w‖ ≤ A * (1 + R) ^ P * Real.exp (-c * R) := by
    rw [pi_norm_le_iff_of_nonneg hZ0]
    intro i
    exact hinner i R R' q (ζ 0) w hR1 hRR' hR'R hq hqR hζ0 hw hR'
  have hXle : T.outer.gevrey ^ (j + 1) * (j.factorial : ℝ) ≤ G ^ (j + 1) * (j.factorial : ℝ) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hMx hG (j + 1)) (Nat.cast_nonneg _)
  have hK : 0 ≤ 4 / T.outer.radius := div_nonneg (by norm_num) hρ.le
  unfold SlowChargeTerm.fringeCoeff
  calc ‖T.outer.outer j q ζ w (T.args R q (ζ 0) w) - T.outer.outer j q ζ w (T.args R' q (ζ 0) w)‖
      ≤ 4 * (T.outer.gevrey ^ (j + 1) * (j.factorial : ℝ)) / T.outer.radius *
          ‖T.args R q (ζ 0) w - T.args R' q (ζ 0) w‖ := hL
    _ ≤ 4 * (T.outer.gevrey ^ (j + 1) * (j.factorial : ℝ)) / T.outer.radius *
          (A * (1 + R) ^ P * Real.exp (-c * R)) :=
        mul_le_mul_of_nonneg_left hdist
          (div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hMx _) (Nat.cast_nonneg _))) hρ.le)
    _ = 4 / T.outer.radius * ((T.outer.gevrey ^ (j + 1) * (j.factorial : ℝ)) *
          (A * (1 + R) ^ P * Real.exp (-c * R))) := by ring
    _ ≤ 4 / T.outer.radius * (G ^ (j + 1) * (j.factorial : ℝ) *
          (A * (1 + R) ^ P * Real.exp (-c * R))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hXle hZ0) hK

/-- Neighbouring anchors change the fringe coefficients of an expansion by `e^{-c R}` with a fixed polynomial loss.
Proof sketch: per term, `outer j q ζ w u - outer j q ζ w u'` with `u = args R`, `u' = args R'`, both in the closed half
polydisc (`inner_mem`; at `R'`: `‖q‖ < 2 R ≤ 2 R'`, cap at `R'`). On `ball center radius` the map `u ↦ outer j q ζ w u` is
analytic and bounded by `g ^ (j + 1) j!`, so on the half polydisc it is Lipschitz with constant
`slots · 2 g ^ (j + 1) j! / radius` in the sup norm (Cauchy estimate for each partial derivative on a polydisc of
radius `radius / 2`, and the mean value inequality along the segment, which stays in the half polydisc by convexity).
`‖u - u'‖ ≤ max_i ‖inner_i R - inner_i R'‖ ≤ max_i A_i (1 + R) ^ P_i e^{-c_i R}` (`inner_anchor` of each inner factor; take
`c := min c_i`, `P := max P_i`, using `1 ≤ 1 + R`). Sum over the terms of `π`; `G := max_t gevrey_t`,
`A := ∑_t (slots_t + 1) · 2 / radius_t · max_i A_{t,i}` (plus `1`). Source: `06-additive.tex:780–781,970–976`. -/
theorem exists_fringe_anchor (E : SlowChargeExpansion d r θ₀ α₀ room upper) (π : ℤ × ℤ × ℕ × ℕ) :
    ∃ G c A P : ℝ, 0 < G ∧ 0 < c ∧ 0 < A ∧ 0 < P ∧
      ∀ (j : ℕ) (R R' : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
        1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball 0 (2 * r) →
        w ∈ room → ‖ζ 0‖ ^ d * R' < 128 * ‖q‖ →
          ‖E.fringe π j R q ζ w - E.fringe π j R' q ζ w‖ ≤
            A * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P * Real.exp (-c * R) := by
  -- uniform neighbouring-anchor constants over all inner slots of all terms
  obtain ⟨c, A₁, P, hc, hA₁, hP, hinner⟩ := exists_uniform_inner
    (fun p : (Σ t : Fin E.count, Fin (E.term t).slots) => (E.term p.1).inner p.2)
  -- a common Gevrey bound over the terms
  obtain ⟨_c₀, G, _P₀, _hc₀, hG, _hP₀, hGle⟩ := exists_uniform_pos (fun _ : Fin E.count => (1 : ℝ))
    (fun t => (E.term t).outer.gevrey) (fun _ => (1 : ℝ)) (fun _ => one_pos)
    (fun t => lt_of_lt_of_le one_pos (E.term t).outer.one_le_gevrey) (fun _ => one_pos)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ t : Fin E.count, 4 / (E.term t).outer.radius := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg (fun t _ => div_nonneg (by norm_num) (E.term t).outer.radius_pos.le)
  refine ⟨G, c, (S + 1) * A₁, P, hG, hc, mul_pos (by linarith) hA₁, hP, ?_⟩
  intro j R R' q ζ w hR1 hRR' hR'R hq hqR hζ hw hR'b
  have hZ0 : 0 ≤ A₁ * (1 + R) ^ P * Real.exp (-c * R) :=
    mul_nonneg (mul_nonneg hA₁.le (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le
  have hY0 : 0 ≤ G ^ (j + 1) * (j.factorial : ℝ) * (A₁ * (1 + R) ^ P * Real.exp (-c * R)) :=
    mul_nonneg (mul_nonneg (pow_nonneg hG.le _) (Nat.cast_nonneg _)) hZ0
  have hterm : ∀ t : Fin E.count,
      ‖(E.term t).fringeCoeff j R q ζ w - (E.term t).fringeCoeff j R' q ζ w‖ ≤
        4 / (E.term t).outer.radius *
          (G ^ (j + 1) * (j.factorial : ℝ) * (A₁ * (1 + R) ^ P * Real.exp (-c * R))) :=
    fun t => term_fringe_anchor (E.term t) G c A₁ P (hGle t).2.1 hA₁.le
      (fun i R0 R0' q0 z w0 h1 h2 h3 h4 h5 h6 h7 h8 => hinner ⟨t, i⟩ R0 R0' q0 z w0 h1 h2 h3 h4 h5 h6 h7 h8)
      j R R' q ζ w hR1 hRR' hR'R hq hqR hζ hw hR'b
  unfold SlowChargeExpansion.fringe
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ t ∈ E.termsOf π, ‖(E.term t).fringeCoeff j R q ζ w - (E.term t).fringeCoeff j R' q ζ w‖
      ≤ ∑ t ∈ E.termsOf π, 4 / (E.term t).outer.radius *
          (G ^ (j + 1) * (j.factorial : ℝ) * (A₁ * (1 + R) ^ P * Real.exp (-c * R))) :=
        Finset.sum_le_sum (fun t _ => hterm t)
    _ ≤ ∑ t : Fin E.count, 4 / (E.term t).outer.radius *
          (G ^ (j + 1) * (j.factorial : ℝ) * (A₁ * (1 + R) ^ P * Real.exp (-c * R))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun t _ _ => mul_nonneg (div_nonneg (by norm_num) (E.term t).outer.radius_pos.le) hY0)
    _ = S * (G ^ (j + 1) * (j.factorial : ℝ) * (A₁ * (1 + R) ^ P * Real.exp (-c * R))) := by
        rw [hS, Finset.sum_mul]
    _ ≤ (S + 1) * (G ^ (j + 1) * (j.factorial : ℝ) * (A₁ * (1 + R) ^ P * Real.exp (-c * R))) := by
        rw [add_mul, one_mul]
        linarith
    _ = (S + 1) * A₁ * G ^ (j + 1) * (j.factorial : ℝ) * (1 + R) ^ P * Real.exp (-c * R) := by
        ring

end SlowChargeExpansion

end Hilbert16.AdditiveB
