import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Path
/-! # The lifted ordinary test along a passive path -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter Asymptotics
open scoped Topology Asymptotics
open Hilbert16.Blueprint

private theorem isOpen_re_gt (c : ℝ) : IsOpen {z : ℂ | c < z.re} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hpos : 0 < z.re - c := sub_pos.mpr hz
  refine mem_of_superset (Metric.ball_mem_nhds z hpos) ?_
  intro w hw
  have hnorm : ‖w - z‖ < z.re - c := by simpa [dist_eq_norm] using hw
  have hre : |(w - z).re| ≤ ‖w - z‖ := RCLike.abs_re_le_norm (w - z)
  have hsub : (w - z).re = w.re - z.re := by
    simpa [RCLike.reCLM_apply] using map_sub (RCLike.reCLM (K := ℂ)) w z
  have hlt : |w.re - z.re| < z.re - c := lt_of_le_of_lt (by rwa [hsub] at hre) hnorm
  have hleft : -(z.re - c) < w.re - z.re := (abs_lt.mp hlt).1
  have : c - z.re < w.re - z.re := by simpa [neg_sub] using hleft
  simpa [sub_add_cancel] using add_lt_add_right this z.re

private theorem re_gt_sub_ne {c : ℝ} {z : ℂ} (hz : c < z.re) : z - (c : ℂ) ≠ 0 := by
  intro h
  have hz' : z = (c : ℂ) := sub_eq_zero.mp h
  exact lt_irrefl c (by simpa [hz', RCLike.ofReal_re] using hz)

private theorem star_ofReal (r : ℝ) : star (r : ℂ) = (r : ℂ) :=
  RCLike.conj_ofReal (K := ℂ) r

private theorem star_finset_sum {α : Type*} (s : Finset α) (f : α → ℂ) :
    star (∑ i ∈ s, f i) = ∑ i ∈ s, star (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, star_add, ih]

private theorem prod_remainder (fy gx gy fx f' g' dx : ℂ) :
    fy * gy - fx * gx - dx * (f' * gx + fx * g') =
      fy * (gy - gx - dx * g') + (fy - fx - dx * f') * gx + dx * (fy - fx) * g' := by
  have hswap : fy * (dx * g') = dx * (fy * g') := mul_left_comm fy dx g'
  apply eq_of_sub_eq_zero
  noncomm_ring [hswap]

private theorem hasDerivAt_mul {f g : ℂ → ℂ} {f' g' x : ℂ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y * g y) (f' * g x + f x * g') x := by
  have hBf : (fun y => f y - f x) =O[𝓝 x] (fun y => y - x) := hf.isBigO_sub
  have hcont : ContinuousAt f x := hf.continuousAt
  rw [hasDerivAt_iff_isLittleO] at hf hg ⊢
  simp only [smul_eq_mul] at hf hg ⊢
  have h1 : (fun y => f y * (g y - g x - (y - x) * g')) =o[𝓝 x] (fun y => y - x) := by
    have hfO : f =O[𝓝 x] (fun _ => (1 : ℂ)) := hcont.tendsto.isBigO_one ℂ
    exact (hfO.mul_isLittleO hg).congr_right (fun y => by simp [one_mul])
  have h2 : (fun y => (f y - f x - (y - x) * f') * g x) =o[𝓝 x] (fun y => y - x) := by
    exact (hf.const_mul_left (g x)).congr_left (fun y => by rw [mul_comm])
  have h3 : (fun y => (y - x) * (f y - f x) * g') =o[𝓝 x] (fun y => y - x) := by
    have h0 : (fun t : ℂ => t) =o[𝓝 (0 : ℂ)] (fun _ => (1 : ℂ)) :=
      isLittleO_id_one (E'' := ℂ) (F'' := ℂ)
    have hsub : Tendsto (fun y : ℂ => y - x) (𝓝 x) (𝓝 0) := by
      simpa [sub_eq_add_neg, add_neg_cancel] using
        (tendsto_id.add (tendsto_const_nhds : Tendsto (fun _ : ℂ => -x) (𝓝 x) _))
    have hid : (fun y : ℂ => y - x) =o[𝓝 x] (fun _ => (1 : ℂ)) := h0.comp_tendsto hsub
    have hmul : (fun y => (y - x) * (f y - f x)) =o[𝓝 x] (fun y => y - x) :=
      (hid.mul_isBigO hBf).congr_right (fun y => by simp [one_mul])
    exact (hmul.const_mul_left g').congr_left (fun y => by rw [mul_comm])
  exact ((h1.add h2).add h3).congr_left fun y => (prod_remainder (f y) (g x) (g y) (f x) f' g' (y - x)).symm

private theorem hasDerivAt_comp {g f : ℂ → ℂ} {g' f' x : ℂ}
    (hg : HasDerivAt g g' (f x)) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => g (f y)) (g' * f') x := by
  have hcontf : ContinuousAt f x := hf.continuousAt
  have hBf : (fun y => f y - f x) =O[𝓝 x] (fun y => y - x) := hf.isBigO_sub
  rw [hasDerivAt_iff_isLittleO] at hg hf ⊢
  simp only [smul_eq_mul] at hg hf ⊢
  have h1 := (hg.comp_tendsto hcontf).trans_isBigO hBf
  have h2 := (hf.const_mul_left g').congr_left (fun y => mul_comm _ _)
  have hsplit (y : ℂ) :
      g (f y) - g (f x) - (y - x) * (g' * f') =
        (g (f y) - g (f x) - (f y - f x) * g') +
          (f y - f x - (y - x) * f') * g' := by
    have hswap : (y - x) * (g' * f') = ((y - x) * f') * g' := by
      rw [mul_comm g' f', ← mul_assoc]
    conv_lhs =>
      rw [hswap, ← sub_add_cancel (g (f y) - g (f x)) ((f y - f x) * g'), add_sub_assoc,
        ← sub_mul]
  exact (h1.add h2).congr_left fun y => (hsplit y).symm

private theorem hasDerivAt_const_mul {f : ℂ → ℂ} {f' c x : ℂ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => c * f y) (c * f') x := by
  have h := hasDerivAt_mul (hasDerivAt_const x c) hf
  exact h.congr_deriv (by simp [zero_mul, zero_add])

private theorem hasDerivAt_id_sub_const (c z : ℂ) : HasDerivAt (fun w => w - c) 1 z := by
  rw [hasDerivAt_iff_isLittleO]
  simp only [smul_eq_mul]
  have h0 : (fun w : ℂ => (w - c) - (z - c) - (w - z) * 1) = fun _ => (0 : ℂ) := by
    ext w
    apply eq_of_sub_eq_zero
    noncomm_ring
  rw [h0]
  exact isLittleO_zero (fun w : ℂ => w - z) (𝓝 z)

private theorem inv_mul_sq_cancel (t c : ℝ) : t⁻¹ * (t ^ 2 * c) = t * c := by
  by_cases ht : t = 0
  · simp [ht, pow_two, inv_zero]
  · rw [pow_two, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]

private theorem inv_deriv_identity {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    y⁻¹ - x⁻¹ - (y - x) * (-(x ^ 2)⁻¹) = (y - x) ^ 2 * (x ^ 2 * y)⁻¹ := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hyx : y * x ≠ 0 := mul_ne_zero hy hx
  have hsub : y⁻¹ - x⁻¹ = (x - y) * (y * x)⁻¹ := by
    rw [inv_sub_inv hy hx, div_eq_mul_inv]
  have step1 : y⁻¹ - x⁻¹ - (y - x) * (-(x ^ 2)⁻¹) =
      (x - y) * (y * x)⁻¹ + (y - x) * (x ^ 2)⁻¹ := by
    rw [hsub, mul_neg, sub_neg_eq_add]
  have step2 : (x - y) * (y * x)⁻¹ = -((y - x) * (y * x)⁻¹) := by
    rw [← neg_sub y x, neg_mul]
  have step3 : -((y - x) * (y * x)⁻¹) = (y - x) * (-(y * x)⁻¹) := by
    rw [← mul_neg]
  have step4 : (y - x) * (-(y * x)⁻¹) + (y - x) * (x ^ 2)⁻¹ =
      (y - x) * ((x ^ 2)⁻¹ - (y * x)⁻¹) := by
    rw [← mul_add, add_comm, ← sub_eq_add_neg]
  have step5 : (x ^ 2)⁻¹ - (y * x)⁻¹ = (y * x - x ^ 2) * (x ^ 2 * (y * x))⁻¹ := by
    rw [inv_sub_inv hx2 hyx, div_eq_mul_inv]
  have hdiff : y * x - x ^ 2 = (y - x) * x := by
    rw [sub_mul, pow_two]
  have step6 : (y - x) * ((y * x - x ^ 2) * (x ^ 2 * (y * x))⁻¹) =
      (y - x) * ((y - x) * x) * (x ^ 2 * (y * x))⁻¹ := by
    rw [hdiff, ← mul_assoc]
  have step7 : (y - x) * ((y - x) * x) * (x ^ 2 * (y * x))⁻¹ =
      (y - x) ^ 2 * (x * (x ^ 2 * (y * x))⁻¹) := by
    rw [pow_two]
    noncomm_ring
  have hinv : (x ^ 2 * (y * x))⁻¹ = x⁻¹ * (x ^ 2 * y)⁻¹ := by
    rw [show x ^ 2 * (y * x) = x ^ 2 * y * x by rw [mul_assoc], mul_inv, mul_comm]
  have hcancel : x * (x⁻¹ * (x ^ 2 * y)⁻¹) = (x ^ 2 * y)⁻¹ := by
    rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  have step8 : (y - x) ^ 2 * (x * (x ^ 2 * (y * x))⁻¹) =
      (y - x) ^ 2 * (x ^ 2 * y)⁻¹ := by
    rw [hinv, hcancel]
  calc
    y⁻¹ - x⁻¹ - (y - x) * (-(x ^ 2)⁻¹)
        = (x - y) * (y * x)⁻¹ + (y - x) * (x ^ 2)⁻¹ := step1
    _ = -((y - x) * (y * x)⁻¹) + (y - x) * (x ^ 2)⁻¹ := by rw [step2]
    _ = (y - x) * (-(y * x)⁻¹) + (y - x) * (x ^ 2)⁻¹ := by rw [step3]
    _ = (y - x) * ((x ^ 2)⁻¹ - (y * x)⁻¹) := step4
    _ = (y - x) * ((y * x - x ^ 2) * (x ^ 2 * (y * x))⁻¹) := by rw [step5]
    _ = (y - x) * ((y - x) * x) * (x ^ 2 * (y * x))⁻¹ := step6
    _ = (y - x) ^ 2 * (x * (x ^ 2 * (y * x))⁻¹) := step7
    _ = (y - x) ^ 2 * (x ^ 2 * y)⁻¹ := step8

private theorem hasDerivAt_inv {x : ℂ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℂ => y⁻¹) (-(x ^ 2)⁻¹) x := by
  rw [hasDerivAt_iff_tendsto]
  simp only [smul_eq_mul]
  have hx3 : x ^ 2 * x ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx) hx
  have hquot : (fun y => ‖y - x‖⁻¹ * ‖y⁻¹ - x⁻¹ - (y - x) * (-(x ^ 2)⁻¹)‖) =ᶠ[𝓝 x]
      (fun y => ‖y - x‖ * ‖(x ^ 2 * y)⁻¹‖) := by
    filter_upwards [compl_singleton_mem_nhds hx] with y hy
    have hy' : y ≠ 0 := by simpa using hy
    rw [inv_deriv_identity hx hy', norm_mul, norm_pow]
    exact inv_mul_sq_cancel ‖y - x‖ ‖(x ^ 2 * y)⁻¹‖
  have hdiff : Tendsto (fun y : ℂ => y - x) (𝓝 x) (𝓝 0) := by
    simpa [sub_eq_add_neg, add_neg_cancel] using
      (tendsto_id.add (tendsto_const_nhds : Tendsto (fun _ : ℂ => -x) (𝓝 x) _))
  have hnorm0 : Tendsto (fun y => ‖y - x‖) (𝓝 x) (𝓝 0) := by
    simpa [norm_zero] using hdiff.norm
  have hcont : ContinuousAt (fun y : ℂ => x ^ 2 * y) x :=
    continuousAt_const.mul continuousAt_id
  have hinvc : ContinuousAt (fun y => (x ^ 2 * y)⁻¹) x := hcont.inv₀ hx3
  have hprod := hnorm0.mul hinvc.tendsto.norm
  rw [zero_mul] at hprod
  exact hprod.congr' hquot.symm

private theorem hasDerivAt_inv_shift {c z : ℂ} (hz : z ≠ c) :
    HasDerivAt (fun w => (w - c)⁻¹) (-((z - c)⁻¹ ^ 2)) z := by
  have houter := hasDerivAt_inv (x := z - c) (sub_ne_zero.mpr hz)
  have hinner := hasDerivAt_id_sub_const c z
  have hcomp := hasDerivAt_comp (g := fun w => w⁻¹) (f := fun w => w - c)
    (g' := -((z - c) ^ 2)⁻¹) (f' := 1) (x := z) houter hinner
  refine hcomp.congr_deriv ?_
  rw [mul_one, inv_pow]

private theorem hasDerivAt_inv_pow {c z : ℂ} (hz : z ≠ c) (k : ℕ) :
    HasDerivAt (fun w => (w - c)⁻¹ ^ k) (-(k : ℂ) * (z - c)⁻¹ ^ (k + 1)) z := by
  induction k with
  | zero =>
      have hfun : (fun w : ℂ => (w - c)⁻¹ ^ 0) = fun _ => (1 : ℂ) := by
        ext w
        simp
      rw [hfun]
      refine (hasDerivAt_const z (1 : ℂ)).congr_deriv ?_
      simp [Nat.cast_zero, zero_mul, neg_zero]
  | succ k ih =>
      have hmul := hasDerivAt_mul ih (hasDerivAt_inv_shift hz)
      have hfun : (fun w => (w - c)⁻¹ ^ (k + 1)) =
          fun w => (w - c)⁻¹ ^ k * (w - c)⁻¹ := by
        ext w
        rw [pow_succ]
      rw [hfun]
      apply hmul.congr_deriv
      have hpow : (z - c)⁻¹ ^ (k + 1) * (z - c)⁻¹ = (z - c)⁻¹ ^ (k + 2) := by
        rw [← pow_succ]
      have hpow2 : (z - c)⁻¹ ^ k * (z - c)⁻¹ ^ 2 = (z - c)⁻¹ ^ (k + 2) := by
        rw [← pow_add]
      calc
        (-(k : ℂ) * (z - c)⁻¹ ^ (k + 1)) * (z - c)⁻¹ +
            (z - c)⁻¹ ^ k * (-((z - c)⁻¹ ^ 2))
            = -(k : ℂ) * ((z - c)⁻¹ ^ (k + 1) * (z - c)⁻¹) +
                -((z - c)⁻¹ ^ k * (z - c)⁻¹ ^ 2) := by
              rw [mul_assoc, mul_neg]
        _ = -(k : ℂ) * (z - c)⁻¹ ^ (k + 2) + -((z - c)⁻¹ ^ (k + 2)) := by
              rw [hpow, hpow2]
        _ = (-(k : ℂ) + -1) * (z - c)⁻¹ ^ (k + 2) := by
              rw [neg_eq_neg_one_mul ((z - c)⁻¹ ^ (k + 2)), ← add_mul]
        _ = -((k : ℂ) + 1) * (z - c)⁻¹ ^ (k + 2) := by
              rw [← neg_add]
        _ = -((k + 1 : ℕ) : ℂ) * (z - c)⁻¹ ^ (k + 2) := by
              rw [Nat.cast_add, Nat.cast_one]

private theorem deriv_iterate_succ (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    deriv^[n + 1] f z = deriv (deriv^[n] f) z := by
  simp [Function.iterate_succ_apply']

private theorem inv_shift_coeff (n : ℕ) :
    (-1 : ℂ) ^ n * (n.factorial : ℂ) * (-((n + 1 : ℕ) : ℂ)) =
      (-1 : ℂ) ^ (n + 1) * ((n + 1).factorial : ℂ) := by
  calc
    (-1 : ℂ) ^ n * (n.factorial : ℂ) * (-((n + 1 : ℕ) : ℂ))
        = (-1) ^ n * (-((n + 1 : ℕ) : ℂ)) * (n.factorial : ℂ) := by
          rw [mul_right_comm]
    _ = (-1) ^ n * ((-1) * ((n + 1 : ℕ) : ℂ)) * (n.factorial : ℂ) := by
          rw [← neg_one_mul ((n + 1 : ℕ) : ℂ)]
    _ = (-1) ^ n * (-1) * (((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ)) := by
          noncomm_ring
    _ = (-1) ^ (n + 1) * (((n + 1) * n.factorial : ℕ) : ℂ) := by
          rw [← pow_succ, ← Nat.cast_mul]
    _ = (-1) ^ (n + 1) * ((n + 1).factorial : ℂ) := by
          rw [← Nat.factorial_succ]

private theorem deriv_inv_shift_formula (c : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ c) :
    deriv (fun w => (-1 : ℂ) ^ n * (n.factorial : ℂ) * (w - c)⁻¹ ^ (n + 1)) z =
      (-1 : ℂ) ^ (n + 1) * ((n + 1).factorial : ℂ) * (z - c)⁻¹ ^ (n + 2) := by
  set coeff : ℂ := (-1 : ℂ) ^ n * (n.factorial : ℂ)
  have hmul := hasDerivAt_const_mul (c := coeff) (hasDerivAt_inv_pow hz (n + 1))
  have hfun : (fun w => (-1 : ℂ) ^ n * (n.factorial : ℂ) * (w - c)⁻¹ ^ (n + 1)) =
      fun w => coeff * (w - c)⁻¹ ^ (n + 1) := by
    ext w
    simp [coeff, mul_assoc]
  rw [hfun, hmul.deriv]
  have hcoeff : coeff * -((n + 1 : ℕ) : ℂ) =
      (-1 : ℂ) ^ (n + 1) * ((n + 1).factorial : ℂ) := by
    simpa [coeff, mul_assoc] using inv_shift_coeff n
  rw [← mul_assoc, hcoeff]

private theorem iteratedDeriv_inv_shift (c : ℂ) (n : ℕ) :
    {z : ℂ | z ≠ c}.EqOn (deriv^[n] (fun w => (w - c)⁻¹))
      (fun z => (-1 : ℂ) ^ n * (n.factorial : ℂ) * (z - c)⁻¹ ^ (n + 1)) := by
  induction n with
  | zero =>
      intro z _
      simp [Function.iterate_zero_apply, Nat.factorial_zero, pow_zero, pow_one, one_mul]
  | succ n ih =>
      intro z hz
      have hdz : deriv (deriv^[n] (fun w => (w - c)⁻¹)) z =
          deriv (fun w => (-1 : ℂ) ^ n * (n.factorial : ℂ) * (w - c)⁻¹ ^ (n + 1)) z :=
        Set.EqOn.deriv ih isOpen_ne hz
      rw [deriv_iterate_succ, hdz]
      exact deriv_inv_shift_formula c n hz

private theorem deriv_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    deriv (fun w => c * f w) z = c * deriv f z := by
  by_cases hd : DifferentiableAt ℂ f z
  · exact (hasDerivAt_const_mul hd.hasDerivAt).deriv
  · have hf0 : deriv f z = 0 := deriv_zero_of_not_differentiableAt hd
    by_cases hc : c = 0
    · have hfun : (fun w => (0 : ℂ) * f w) = fun _ => 0 := by
        ext w
        simp
      rw [hc, hfun, hf0, mul_zero]
      exact (hasDerivAt_const z (0 : ℂ)).deriv
    · have hnd : ¬ DifferentiableAt ℂ (fun w => c * f w) z := by
        intro hdiff
        have hback := (hasDerivAt_const_mul (c := c⁻¹) hdiff.hasDerivAt).differentiableAt
        have heq : (fun w => c⁻¹ * (c * f w)) = f := by
          ext w
          rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        rw [heq] at hback
        exact hd hback
      rw [deriv_zero_of_not_differentiableAt hnd, hf0, mul_zero]

private theorem iteratedDeriv_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    deriv^[n] (fun w => c * f w) = fun z => c * deriv^[n] f z := by
  induction n with
  | zero =>
      ext z
      simp [Function.iterate_zero_apply]
  | succ n ih =>
      ext z
      rw [deriv_iterate_succ, deriv_iterate_succ, ih, deriv_const_mul]

private theorem deriv_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    deriv (fun w => f w + g w) z = deriv f z + deriv g z := by
  simp only [deriv]
  rw [fderiv_fun_add hf hg, _root_.add_apply]

private theorem iteratedDeriv_add_of_analytic {f g : ℂ → ℂ} {s : Set ℂ}
    (hs : IsOpen s) (hf : AnalyticOnNhd ℂ f s) (hg : AnalyticOnNhd ℂ g s) (n : ℕ) :
    s.EqOn (deriv^[n] (fun z => f z + g z)) (fun z => deriv^[n] f z + deriv^[n] g z) := by
  induction n with
  | zero =>
      intro z _
      simp [Function.iterate_zero_apply]
  | succ n ih =>
      intro z hz
      change deriv^[n + 1] (fun z => f z + g z) z =
        deriv^[n + 1] f z + deriv^[n + 1] g z
      have hfg : deriv (deriv^[n] (fun z => f z + g z)) z =
          deriv (fun z => deriv^[n] f z + deriv^[n] g z) z :=
        Set.EqOn.deriv ih hs hz
      rw [deriv_iterate_succ, hfg, deriv_add
        ((hf.iterated_deriv n z hz).differentiableAt)
        ((hg.iterated_deriv n z hz).differentiableAt),
        ← deriv_iterate_succ, ← deriv_iterate_succ]

private theorem iteratedDeriv_const_succ (c : ℂ) (n : ℕ) :
    deriv^[n + 1] (fun _ : ℂ => c) = fun _ => 0 := by
  induction n with
  | zero =>
      ext z
      rw [deriv_iterate_succ, Function.iterate_zero_apply]
      exact (hasDerivAt_const z c).deriv
  | succ n ih =>
      ext z
      rw [deriv_iterate_succ, ih]
      exact (hasDerivAt_const z (0 : ℂ)).deriv

private theorem deriv_sub_const (f : ℂ → ℂ) (c z : ℂ) :
    deriv (fun w => f w - c) z = deriv f z := by
  simp only [deriv]
  rw [fderiv_sub_const (𝕜 := ℂ) (f := f) (x := z) c]

private theorem iteratedDeriv_sub_const (f : ℂ → ℂ) (c : ℂ) (n : ℕ) :
    deriv^[n + 1] (fun w => f w - c) = deriv^[n + 1] f := by
  induction n with
  | zero =>
      ext z
      rw [deriv_iterate_succ, deriv_iterate_succ, Function.iterate_zero_apply,
        Function.iterate_zero_apply, deriv_sub_const]
  | succ n ih =>
      ext z
      rw [deriv_iterate_succ, deriv_iterate_succ, ih]

private theorem iteratedDeriv_finset_sum {α : Type*} {s : Set ℂ} (hs : IsOpen s)
    (f : α → ℂ → ℂ) (n : ℕ) (N : Finset α) (hf : ∀ i ∈ N, AnalyticOnNhd ℂ (f i) s) :
    s.EqOn (deriv^[n] (fun z => ∑ i ∈ N, f i z))
      (fun z => ∑ i ∈ N, deriv^[n] (f i) z) := by
  classical
  suffices ∀ M : Finset α, (∀ i ∈ M, AnalyticOnNhd ℂ (f i) s) →
      s.EqOn (deriv^[n] (fun z => ∑ i ∈ M, f i z))
        (fun z => ∑ i ∈ M, deriv^[n] (f i) z) by
    exact this N hf
  intro M
  induction M using Finset.induction with
  | empty =>
      intro _ z _
      cases n with
      | zero => simp [Function.iterate_zero_apply]
      | succ k =>
          have h0 : (fun z => ∑ i ∈ (∅ : Finset α), f i z) = fun _ => (0 : ℂ) := by
            ext z
            simp
          rw [h0, show deriv^[k + 1] (fun _ : ℂ => (0 : ℂ)) z = 0 from
            congrFun (iteratedDeriv_const_succ (0 : ℂ) k) z]
          simp
  | insert a t ha ih =>
      intro hf z hz
      have hfa : AnalyticOnNhd ℂ (f a) s := hf a (Finset.mem_insert_self a t)
      have ht : ∀ i ∈ t, AnalyticOnNhd ℂ (f i) s :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hsumA : AnalyticOnNhd ℂ (fun z => ∑ i ∈ t, f i z) s := by
        simpa [Finset.sum_fn] using t.analyticOnNhd_sum ht
      have hfun : (fun z => ∑ i ∈ insert a t, f i z) = fun z => f a z + ∑ i ∈ t, f i z := by
        ext w
        simp [Finset.sum_insert ha]
      have hstep : deriv^[n] (fun z => f a z + ∑ i ∈ t, f i z) z =
          deriv^[n] (f a) z + deriv^[n] (fun z => ∑ i ∈ t, f i z) z :=
        iteratedDeriv_add_of_analytic hs hfa hsumA n hz
      have hih : deriv^[n] (fun z => ∑ i ∈ t, f i z) z = ∑ i ∈ t, deriv^[n] (f i) z :=
        ih ht hz
      rw [hfun, hstep, hih]
      dsimp
      rw [Finset.sum_insert ha]

private theorem hasDerivAt_comp_ofReal {F : ℂ → ℂ} {f' : ℂ} {u : ℝ}
    (hF : HasDerivAt F f' (u : ℂ)) :
    HasDerivAt (fun v : ℝ => F (v : ℂ)) f' u := by
  rw [hasDerivAt_iff_isLittleO] at hF ⊢
  simp only [smul_eq_mul] at hF
  have hcomp := hF.comp_tendsto (RCLike.continuous_ofReal.tendsto u)
  rw [isLittleO_iff] at hcomp ⊢
  intro c hc
  filter_upwards [hcomp hc] with v hv
  dsimp at hv
  have hsub : ((v : ℂ) - (u : ℂ)) = RCLike.ofReal (v - u) := (RCLike.ofReal_sub v u).symm
  have hsmul : ((v : ℂ) - (u : ℂ)) * f' = (v - u) • f' := by
    rw [hsub]
    exact (RCLike.real_smul_eq_coe_mul (v - u) f').symm
  have hnorm : ‖(v : ℂ) - (u : ℂ)‖ = ‖v - u‖ := by
    rw [hsub]
    exact (RCLike.norm_ofReal (v - u)).trans (Real.norm_eq_abs _).symm
  rw [hsmul, hnorm] at hv
  exact hv

private theorem realJet_succ (n : ℕ) (f : ℝ → ℂ) :
    realJet (n + 1) f = deriv (realJet n f) := by
  simp [realJet, Function.iterate_succ_apply']

private theorem realJet_eqOn_of_eqOn {f g : ℝ → ℂ} {t : Set ℝ} (ht : IsOpen t)
    (hfg : t.EqOn f g) (n : ℕ) : t.EqOn (realJet n f) (realJet n g) := by
  induction n with
  | zero => simpa [realJet] using hfg
  | succ n ih =>
      intro u hu
      have hdz : deriv (realJet n f) u = deriv (realJet n g) u :=
        Set.EqOn.deriv ih ht hu
      rw [realJet_succ, realJet_succ, hdz]

private theorem realJet_comp_ofReal_eqOn {F : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hF : AnalyticOnNhd ℂ F s) {t : Set ℝ} (ht : IsOpen t)
    (hmem : ∀ u, u ∈ t → (u : ℂ) ∈ s) (n : ℕ) :
    t.EqOn (realJet n (fun u : ℝ => F (u : ℂ))) (fun u : ℝ => deriv^[n] F (u : ℂ)) := by
  induction n with
  | zero =>
      intro u _
      simp [realJet, Function.iterate_zero_apply]
  | succ n ih =>
      intro u hu
      have hdiff : DifferentiableAt ℂ (deriv^[n] F) (u : ℂ) :=
        ((hF.iterated_deriv n) (u : ℂ) (hmem u hu)).differentiableAt
      have hcomp := hasDerivAt_comp_ofReal hdiff.hasDerivAt
      have hdj : deriv (realJet n (fun v : ℝ => F (v : ℂ))) u =
          deriv (fun v : ℝ => deriv^[n] F (v : ℂ)) u :=
        Set.EqOn.deriv ih ht hu
      rw [realJet_succ, hdj, hcomp.deriv, ← deriv_iterate_succ]

private theorem tendsto_explicit_inv_jet (c : ℝ) (n : ℕ) :
    Tendsto (fun u : ℝ =>
      (-1 : ℂ) ^ n * (n.factorial : ℂ) * ((u : ℂ) - (c : ℂ))⁻¹ ^ (n + 1)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun u : ℝ => (n.factorial : ℝ) * (u - c)⁻¹) ?_ ?_
  · filter_upwards [Ioi_mem_atTop (c + 1)] with u hu
    have hcu : c < u := lt_trans (lt_add_of_pos_right c zero_lt_one) hu
    have hpos : 0 < u - c := sub_pos.mpr hcu
    have hgt : (1 : ℝ) < u - c := by
      simpa [add_sub_cancel_left] using sub_lt_sub_right hu c
    have hinv : (u - c)⁻¹ ≤ 1 := by
      simpa [inv_one] using inv_anti₀ zero_lt_one (le_of_lt hgt)
    have hpow : (u - c)⁻¹ ^ (n + 1) ≤ (u - c)⁻¹ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hpos.le)
        (pow_le_one₀ (inv_nonneg.mpr hpos.le) hinv)
    have hnorm : ‖(-1 : ℂ) ^ n * (n.factorial : ℂ) * (((u : ℂ) - (c : ℂ))⁻¹ ^ (n + 1))‖ =
        (n.factorial : ℝ) * ((u - c)⁻¹ ^ (n + 1)) := by
      have hsign : ‖(-1 : ℂ) ^ n‖ = 1 := by
        rw [norm_pow, norm_neg, norm_one, one_pow]
      have hfact : ‖(n.factorial : ℂ)‖ = (n.factorial : ℝ) := by
        rw [(RCLike.ofReal_natCast (K := ℂ) n.factorial).symm]
        exact (RCLike.norm_ofReal (n.factorial : ℝ)).trans (abs_of_nonneg (Nat.cast_nonneg _))
      have hsub : ((u : ℂ) - (c : ℂ)) = RCLike.ofReal (u - c) :=
        (RCLike.ofReal_sub u c).symm
      have hinvc : ((u : ℂ) - (c : ℂ))⁻¹ = RCLike.ofReal ((u - c)⁻¹) := by
        rw [hsub]
        exact (RCLike.ofReal_inv (u - c)).symm
      have hinvp : ‖(((u : ℂ) - (c : ℂ))⁻¹ ^ (n + 1))‖ = (u - c)⁻¹ ^ (n + 1) := by
        rw [hinvc, norm_pow]
        exact congrArg (· ^ (n + 1))
          ((RCLike.norm_ofReal ((u - c)⁻¹)).trans (abs_of_pos (inv_pos.mpr hpos)))
      rw [norm_mul, norm_mul, hsign, hfact, hinvp, one_mul]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  · have hsub : Tendsto (fun u : ℝ => u - c) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-c) tendsto_id
    simpa [mul_zero] using
      (tendsto_inv_atTop_zero.comp hsub).const_mul (n.factorial : ℝ)

private theorem ofReal_mem_passiveLift {n q N : ℕ} {b : Space n}
    (O : OrdinaryTest n b N) (d : PassiveDatum n q) {u : ℝ}
    (hu : max O.start d.pole < u) : (u : ℂ) ∈ passiveLiftDomain O d := by
  refine ⟨O.forward_domain (u : ℂ) ?_ ?_, ?_⟩
  · simpa [RCLike.ofReal_re] using lt_of_le_of_lt (le_max_left O.start d.pole) hu
  · simpa [RCLike.ofReal_im, abs_zero] using O.halfWidth_positive
  · simpa [RCLike.ofReal_re] using lt_of_le_of_lt (le_max_right O.start d.pole) hu

private theorem passivePathReal_ofReal {n q : ℕ} (b : Space n) (r : Space q)
    (d : PassiveDatum n q) (v : ℝ → Space n) (u : ℝ) (j : Fin q) :
    ((passivePathReal b r d v u j : ℝ) : ℂ) =
      (r j : ℂ) + ∑ i, (d.linear j i : ℂ) * ((v u i : ℂ) - (b i : ℂ)) +
        (d.offset j : ℂ) *
          (((d.anchor - d.pole : ℝ) : ℂ) / ((u : ℂ) - (d.pole : ℂ))) := by
  simp [passivePathReal, RCLike.ofReal_add, RCLike.ofReal_mul, RCLike.ofReal_sub,
    RCLike.ofReal_div, RCLike.ofReal_sum]

private theorem passivePath_star {n q : ℕ} (b : Space n) (r : Space q) (d : PassiveDatum n q)
    (v : ℂ → ComplexSpace n) {z : ℂ} (hv : v (star z) = fun i => star (v z i)) (j : Fin q) :
    passivePath b r d v (star z) j = star (passivePath b r d v z j) := by
  simp only [passivePath, star_add, star_mul', star_sub, star_div₀, star_finset_sum, star_ofReal,
    hv]

private theorem passivePath_coord_analytic {n q N : ℕ} {b : Space n}
    (O : OrdinaryTest n b N) (r : Space q) (d : PassiveDatum n q) (j : Fin q) :
    AnalyticOnNhd ℂ (fun z => passivePath b r d O.value z j) (passiveLiftDomain O d) := by
  have hdom : passiveLiftDomain O d ⊆ O.domain := inter_subset_left
  have hcoord (i : Fin n) :
      AnalyticOnNhd ℂ (fun z => O.value z i) (passiveLiftDomain O d) :=
    (analyticOnNhd_pi_iff.mp O.holomorphic i).mono hdom
  have hsub : AnalyticOnNhd ℂ (fun z : ℂ => z - (d.pole : ℂ)) (passiveLiftDomain O d) :=
    analyticOnNhd_id.sub analyticOnNhd_const
  have hne : ∀ z ∈ passiveLiftDomain O d, z - (d.pole : ℂ) ≠ 0 :=
    fun z hz => re_gt_sub_ne hz.2
  have hquot : AnalyticOnNhd ℂ
      (fun z => (((d.anchor - d.pole : ℝ) : ℂ) / (z - (d.pole : ℂ))))
      (passiveLiftDomain O d) :=
    analyticOnNhd_const.div hsub hne
  have hterm (i : Fin n) : AnalyticOnNhd ℂ
      (fun z => (d.linear j i : ℂ) * (O.value z i - (b i : ℂ)))
      (passiveLiftDomain O d) :=
    analyticOnNhd_const.mul ((hcoord i).sub analyticOnNhd_const)
  have hsum : AnalyticOnNhd ℂ
      (fun z => ∑ i, (d.linear j i : ℂ) * (O.value z i - (b i : ℂ)))
      (passiveLiftDomain O d) := by
    simpa [Finset.sum_fn] using Finset.univ.analyticOnNhd_sum (fun i _ => hterm i)
  have hbody : AnalyticOnNhd ℂ
      (fun z => (r j : ℂ) + ∑ i, (d.linear j i : ℂ) * (O.value z i - (b i : ℂ)) +
        (d.offset j : ℂ) * (((d.anchor - d.pole : ℝ) : ℂ) / (z - (d.pole : ℂ))))
      (passiveLiftDomain O d) :=
    (analyticOnNhd_const.add hsum).add (analyticOnNhd_const.mul hquot)
  simpa [passivePath] using hbody

private theorem tendsto_passiveCoord_jet {n q N : ℕ} {b : Space n} (r : Space q)
    (O : OrdinaryTest n b N) (d : PassiveDatum n q) (j : Fin q) (a : ℕ)
    (ha : 0 < a) (hN : a ≤ N) :
    Tendsto (realJet a (fun u => ((passivePathReal b r d O.real_reference u j : ℝ) : ℂ)))
      atTop (𝓝 0) := by
  let dom : Set ℂ := passiveLiftDomain O d
  have hdom : IsOpen dom := O.domain_open.inter (isOpen_re_gt d.pole)
  let t : Set ℝ := Ioi (max O.start d.pole)
  have ht : IsOpen t := isOpen_Ioi' _
  let G : ℂ → ℂ := fun z => passivePath b r d O.value z j
  have hG : AnalyticOnNhd ℂ G dom := passivePath_coord_analytic O r d j
  have hmem : ∀ u, u ∈ t → (u : ℂ) ∈ dom := fun u hu => ofReal_mem_passiveLift O d hu
  have hagree : t.EqOn (fun u : ℝ => G (u : ℂ))
      (fun u : ℝ => ((passivePathReal b r d O.real_reference u j : ℝ) : ℂ)) := by
    intro u hu
    have hu' := hmem u hu
    have hval := O.real_agreement u hu'.1
    simp only [G, passivePath]
    rw [hval]
    exact (passivePathReal_ofReal b r d O.real_reference u j).symm
  have hjet := realJet_eqOn_of_eqOn ht hagree a
  have hcomp := realJet_comp_ofReal_eqOn hdom hG ht hmem a
  suffices hsuff : Tendsto (fun u : ℝ => deriv^[a] G (u : ℂ)) atTop (𝓝 0) by
    refine hsuff.congr' ?_
    filter_upwards [Ioi_mem_atTop (max O.start d.pole)] with u hu
    exact hcomp.symm hu |>.trans (hjet hu)
  let Δ : ℂ := ((d.anchor - d.pole : ℝ) : ℂ)
  let Cfun : ℂ → ℂ := fun _ => (r j : ℂ)
  let Sfun : ℂ → ℂ := fun z => ∑ i, (d.linear j i : ℂ) * (O.value z i - (b i : ℂ))
  let Qfun : ℂ → ℂ := fun z => (d.offset j : ℂ) * (Δ / (z - (d.pole : ℂ)))
  have hGeq : G = fun z => Cfun z + Sfun z + Qfun z := by
    ext z
    simp [G, Cfun, Sfun, Qfun, Δ, passivePath]
  have hC : AnalyticOnNhd ℂ Cfun dom := analyticOnNhd_const
  have hcoord (i : Fin n) : AnalyticOnNhd ℂ (fun z => O.value z i) dom :=
    (analyticOnNhd_pi_iff.mp O.holomorphic i).mono inter_subset_left
  have hterm (i : Fin n) : AnalyticOnNhd ℂ
      (fun z => (d.linear j i : ℂ) * (O.value z i - (b i : ℂ))) dom :=
    analyticOnNhd_const.mul ((hcoord i).sub analyticOnNhd_const)
  have hS : AnalyticOnNhd ℂ Sfun dom := by
    simpa [Finset.sum_fn] using Finset.univ.analyticOnNhd_sum (fun i _ => hterm i)
  have hsub : AnalyticOnNhd ℂ (fun z : ℂ => z - (d.pole : ℂ)) dom :=
    analyticOnNhd_id.sub analyticOnNhd_const
  have hQ : AnalyticOnNhd ℂ Qfun dom :=
    analyticOnNhd_const.mul
      (analyticOnNhd_const.div hsub (fun z hz => re_gt_sub_ne hz.2))
  have hCS : AnalyticOnNhd ℂ (fun z => Cfun z + Sfun z) dom := hC.add hS
  have hsplit : dom.EqOn (deriv^[a] (fun z => Cfun z + Sfun z + Qfun z))
      (fun z => deriv^[a] (fun w => Cfun w + Sfun w) z + deriv^[a] Qfun z) :=
    iteratedDeriv_add_of_analytic hdom hCS hQ a
  have hsplitS : dom.EqOn (deriv^[a] (fun z => Cfun z + Sfun z))
      (fun z => deriv^[a] Cfun z + deriv^[a] Sfun z) :=
    iteratedDeriv_add_of_analytic hdom hC hS a
  have hC0 : deriv^[a] Cfun = fun _ => 0 := by
    have ha' : a = (a - 1) + 1 := (Nat.sub_add_cancel ha).symm
    rw [ha']
    exact iteratedDeriv_const_succ (r j : ℂ) (a - 1)
  have hSold : ∀ i : Fin n,
      Tendsto (fun u : ℝ => deriv^[a] (fun z => O.value z i) (u : ℂ)) atTop (𝓝 0) := by
    intro i
    refine (O.slow_jets i a ha hN).congr' ?_
    filter_upwards [Ioi_mem_atTop (max O.start d.pole)] with u hu
    have hval : t.EqOn (fun v : ℝ => O.value (v : ℂ) i) (fun v : ℝ => (O.real_reference v i : ℂ)) := by
      intro v hv
      exact congrFun (O.real_agreement v (ofReal_mem_passiveLift O d hv).1) i
    exact (realJet_eqOn_of_eqOn ht hval a hu).symm.trans
      (realJet_comp_ofReal_eqOn hdom (hcoord i) ht hmem a hu)
  have hterm0 : ∀ i : Fin n, Tendsto
      (fun u : ℝ => deriv^[a] (fun z => (d.linear j i : ℂ) * (O.value z i - (b i : ℂ))) (u : ℂ))
      atTop (𝓝 0) := by
    intro i
    have hsubc : deriv^[a] (fun z => O.value z i - (b i : ℂ)) =
        deriv^[a] (fun z => O.value z i) := by
      rw [← Nat.sub_add_cancel ha]
      exact iteratedDeriv_sub_const (fun z => O.value z i) (b i : ℂ) (a - 1)
    have hmul := iteratedDeriv_const_mul (d.linear j i : ℂ)
      (fun z => O.value z i - (b i : ℂ)) a
    have htend : Tendsto (fun u : ℝ => (d.linear j i : ℂ) *
        deriv^[a] (fun z => O.value z i) (u : ℂ)) atTop (𝓝 0) := by
      simpa [mul_zero] using
        Filter.Tendsto.const_mul (d.linear j i : ℂ) (hSold i)
    refine htend.congr ?_
    intro u
    rw [congrFun hmul (u : ℂ), congrFun hsubc (u : ℂ)]
  have hSiter : dom.EqOn (deriv^[a] Sfun)
      (fun z => ∑ i ∈ Finset.univ,
        deriv^[a] (fun w => (d.linear j i : ℂ) * (O.value w i - (b i : ℂ))) z) := by
    have hSfun : Sfun = fun z => ∑ i ∈ Finset.univ,
        (d.linear j i : ℂ) * (O.value z i - (b i : ℂ)) := by
      ext z
      rfl
    rw [hSfun]
    exact iteratedDeriv_finset_sum hdom
      (fun i w => (d.linear j i : ℂ) * (O.value w i - (b i : ℂ))) a Finset.univ
      (fun i _ => hterm i)
  have hS0 : Tendsto (fun u : ℝ => deriv^[a] Sfun (u : ℂ)) atTop (𝓝 0) := by
    have hsum := tendsto_finsetSum Finset.univ (fun i _ => hterm0 i)
    have hzero : Tendsto (fun u : ℝ => ∑ i ∈ Finset.univ,
        deriv^[a] (fun z => (d.linear j i : ℂ) * (O.value z i - (b i : ℂ))) (u : ℂ))
        atTop (𝓝 0) := by
      simpa [Finset.sum_const_zero] using hsum
    refine hzero.congr' ?_
    filter_upwards [Ioi_mem_atTop (max O.start d.pole)] with u hu
    exact (hSiter (hmem u hu)).symm
  have hQfun : Qfun = fun z => ((d.offset j : ℂ) * Δ) * (z - (d.pole : ℂ))⁻¹ := by
    ext z
    change (d.offset j : ℂ) * (Δ / (z - (d.pole : ℂ))) = _
    rw [div_eq_mul_inv, mul_assoc]
  have hQmul := iteratedDeriv_const_mul ((d.offset j : ℂ) * Δ)
    (fun w => (w - (d.pole : ℂ))⁻¹) a
  have hQ0 : Tendsto (fun u : ℝ => deriv^[a] Qfun (u : ℂ)) atTop (𝓝 0) := by
    have hscaled := Filter.Tendsto.const_mul ((d.offset j : ℂ) * Δ)
      (tendsto_explicit_inv_jet d.pole a)
    have hscaled0 : Tendsto (fun u : ℝ => ((d.offset j : ℂ) * Δ) *
        ((-1 : ℂ) ^ a * (a.factorial : ℂ) * (((u : ℂ) - (d.pole : ℂ))⁻¹ ^ (a + 1))))
        atTop (𝓝 0) := by
      simpa [mul_zero] using hscaled
    refine hscaled0.congr' ?_
    filter_upwards [Ioi_mem_atTop (max O.start d.pole)] with u hu
    have hre : d.pole < (u : ℂ).re := by
      simpa [RCLike.ofReal_re] using lt_of_le_of_lt (le_max_right O.start d.pole) hu
    have hzne : (u : ℂ) ≠ (d.pole : ℂ) := by
      intro h
      exact re_gt_sub_ne hre (by rw [h, sub_self])
    rw [show deriv^[a] Qfun (u : ℂ) =
        deriv^[a] (fun z => ((d.offset j : ℂ) * Δ) * (z - (d.pole : ℂ))⁻¹) (u : ℂ) from
      congrFun (congrArg (deriv^[a]) hQfun) (u : ℂ), congrFun hQmul (u : ℂ),
      iteratedDeriv_inv_shift (d.pole : ℂ) a hzne]
  have hSQ : Tendsto (fun u : ℝ => deriv^[a] Sfun (u : ℂ) + deriv^[a] Qfun (u : ℂ))
      atTop (𝓝 0) := by
    simpa [add_zero] using hS0.add hQ0
  have hGfun : deriv^[a] G = deriv^[a] (fun z => Cfun z + Sfun z + Qfun z) :=
    congrArg (deriv^[a]) hGeq
  refine hSQ.congr' ?_
  filter_upwards [Ioi_mem_atTop (max O.start d.pole)] with u hu
  have huz : (u : ℂ) ∈ dom := hmem u hu
  have hCzero : deriv^[a] Cfun (u : ℂ) = 0 := congrFun hC0 (u : ℂ)
  calc
    deriv^[a] Sfun (u : ℂ) + deriv^[a] Qfun (u : ℂ)
        = (deriv^[a] Cfun (u : ℂ) + deriv^[a] Sfun (u : ℂ)) + deriv^[a] Qfun (u : ℂ) := by
          rw [hCzero, zero_add]
    _ = deriv^[a] (fun z => Cfun z + Sfun z) (u : ℂ) + deriv^[a] Qfun (u : ℂ) := by
          have hS' := (hsplitS huz).symm
          dsimp at hS'
          rw [hS']
    _ = deriv^[a] (fun z => Cfun z + Sfun z + Qfun z) (u : ℂ) := by
          have hQ' := (hsplit huz).symm
          dsimp at hQ'
          rw [hQ']
    _ = deriv^[a] G (u : ℂ) := by
          rw [← congrFun hGfun (u : ℂ)]

/-- An old ordinary test with a passive path appended is an ordinary test of
the extended germ on the old domain right of the pole: open domain, holomorphic
(the pole is left of the domain), real-symmetric (real coefficients, real pole),
forward strip from `max O.start d.pole`, real agreement, return to
`Fin.append b r` (the old value returns to `b`, `1/(u − c) → 0`), and slow
positive-order jets (old coordinates: the old slow jets; passive coordinates:
`Λ` applied to the old slow jets plus `κ (a − c) (−1)^a a! / (u − c)^(a+1) → 0`).
Source: 04-calculus.tex:40–42,46–77,1089–1144. -/
theorem passivePathFacts (n q : ℕ) : PassivePathFacts n q := by
  intro b r N O d
  have hopen : IsOpen (passiveLiftDomain O d) :=
    O.domain_open.inter (isOpen_re_gt d.pole)
  refine ⟨hopen, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine analyticOnNhd_pi_iff.mpr ?_
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simpa [Fin.append_left, passiveLiftDomain] using
        (analyticOnNhd_pi_iff.mp O.holomorphic i).mono
          (inter_subset_left : passiveLiftDomain O d ⊆ O.domain)
    · intro i
      simpa [Fin.append_right] using passivePath_coord_analytic O r d i
  · intro z hz hz'
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simpa [Fin.append_left] using congrFun (O.real_symmetric z hz.1 hz'.1) i
    · intro i
      simpa [Fin.append_right] using
        passivePath_star b r d O.value (O.real_symmetric z hz.1 hz'.1) i
  · intro z hz him
    rw [max_lt_iff] at hz
    exact ⟨O.forward_domain z hz.1 him, hz.2⟩
  · intro u hu
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simpa [Fin.append_left] using congrFun (O.real_agreement u hu.1) i
    · intro i
      simp only [Fin.append_right, passivePath]
      rw [O.real_agreement u hu.1]
      exact (passivePathReal_ofReal b r d O.real_reference u i).symm
  · rw [tendsto_pi_nhds]
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simpa [Fin.append_left] using (tendsto_pi_nhds.mp O.return_to_germ) i
    · intro i
      simp only [Fin.append_right]
      have hcoord (k : Fin n) :
          Tendsto (fun u : ℝ => O.value u k - (b k : ℂ)) atTop (𝓝 0) := by
        have hv := (tendsto_pi_nhds.mp O.return_to_germ) k
        simpa [sub_eq_add_neg, add_neg_cancel] using
          hv.add (tendsto_const_nhds (x := -(b k : ℂ)))
      have hlin (k : Fin n) :
          Tendsto (fun u : ℝ => (d.linear i k : ℂ) * (O.value u k - (b k : ℂ))) atTop (𝓝 0) := by
        simpa [mul_zero] using Filter.Tendsto.const_mul (d.linear i k : ℂ) (hcoord k)
      have hsum : Tendsto (fun u : ℝ => ∑ k,
          (d.linear i k : ℂ) * (O.value u k - (b k : ℂ))) atTop (𝓝 0) := by
        simpa [Finset.sum_const_zero] using
          tendsto_finsetSum Finset.univ (fun k _ => hlin k)
      have hshift : Tendsto (fun u : ℝ => u - d.pole) atTop atTop := by
        simpa [sub_eq_add_neg] using
          tendsto_atTop_add_const_right atTop (-d.pole) tendsto_id
      have hinv : Tendsto (fun u : ℝ => (u - d.pole)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hshift
      have hquotR : Tendsto (fun u : ℝ => ((u : ℂ) - (d.pole : ℂ))⁻¹) atTop (𝓝 0) := by
        refine ((RCLike.continuous_ofReal.tendsto (0 : ℝ)).comp hinv).congr ?_
        intro u
        simp
      have hdiv : Tendsto (fun u : ℝ =>
          (((d.anchor - d.pole : ℝ) : ℂ) * ((u : ℂ) - (d.pole : ℂ))⁻¹)) atTop (𝓝 0) := by
        simpa [mul_zero] using
          Filter.Tendsto.const_mul (((d.anchor - d.pole : ℝ) : ℂ)) hquotR
      have hquot : Tendsto (fun u : ℝ => (d.offset i : ℂ) *
          ((((d.anchor - d.pole : ℝ) : ℂ) / ((u : ℂ) - (d.pole : ℂ))))) atTop (𝓝 0) := by
        have hscaled : Tendsto (fun u : ℝ => (d.offset i : ℂ) *
            (((d.anchor - d.pole : ℝ) : ℂ) * ((u : ℂ) - (d.pole : ℂ))⁻¹)) atTop (𝓝 0) := by
          simpa [mul_zero] using Filter.Tendsto.const_mul (d.offset i : ℂ) hdiv
        refine hscaled.congr ?_
        intro u
        rw [div_eq_mul_inv]
      have hr : Tendsto (fun _ : ℝ => (r i : ℂ)) atTop (𝓝 (r i : ℂ)) := tendsto_const_nhds
      simpa [passivePath, add_zero] using (hr.add hsum).add hquot
  · intro j a ha hN
    refine Fin.addCases ?_ ?_ j
    · intro i
      have hfun : (fun u => ((Fin.append (O.real_reference u)
          (passivePathReal b r d O.real_reference u) : Space (n + q)) (Fin.castAdd q i) : ℂ)) =
          fun u => (O.real_reference u i : ℂ) := by
        ext u
        rw [Fin.append_left]
      rw [congrArg (realJet a) hfun]
      exact O.slow_jets i a ha hN
    · intro i
      have hfun : (fun u => ((Fin.append (O.real_reference u)
          (passivePathReal b r d O.real_reference u) : Space (n + q)) (Fin.natAdd n i) : ℂ)) =
          fun u => ((passivePathReal b r d O.real_reference u i : ℝ) : ℂ) := by
        ext u
        rw [Fin.append_right]
      rw [congrArg (realJet a) hfun]
      exact tendsto_passiveCoord_jet r O d i a ha hN

end Hilbert16.OrdinaryPacketPackages
