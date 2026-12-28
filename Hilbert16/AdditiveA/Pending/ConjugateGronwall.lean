import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
/-! # Growth of a complex function relative to an exponential factor -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open scoped ComplexConjugate

private def complexDot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

private lemma hasDerivAt_re_part {g : ℝ → ℂ} {g' : ℂ} {x : ℝ}
    (h : HasDerivAt g g' x) : HasDerivAt (fun y => (g y).re) g'.re x := by
  simpa [Complex.reCLM_apply] using
    (hasDerivAt_const x Complex.reCLM).clm_apply h

private lemma hasDerivAt_im_part {g : ℝ → ℂ} {g' : ℂ} {x : ℝ}
    (h : HasDerivAt g g' x) : HasDerivAt (fun y => (g y).im) g'.im x := by
  simpa [Complex.imCLM_apply] using
    (hasDerivAt_const x Complex.imCLM).clm_apply h

private lemma hasDerivAt_complex_norm_sq {g : ℝ → ℂ} {g' : ℂ} {x : ℝ}
    (h : HasDerivAt g g' x) :
    HasDerivAt (fun y => ‖g y‖ ^ 2) (2 * complexDot (g x) g') x := by
  have hr := (hasDerivAt_re_part h).mul (hasDerivAt_re_part h)
  have hi := (hasDerivAt_im_part h).mul (hasDerivAt_im_part h)
  convert hr.add hi using 1
  · funext y
    change ‖g y‖ ^ 2 = (g y).re * (g y).re + (g y).im * (g y).im
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  · dsimp [complexDot]
    ring

private lemma complexDot_conj_mul (z w : ℂ) :
    complexDot z w = (conj z * w).re := by
  simp [complexDot, Complex.mul_re]

private lemma complexDot_mul_left (z c : ℂ) :
    complexDot z (c * z) = c.re * ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [complexDot, Complex.mul_re, Complex.mul_im]
  ring

private lemma complexDot_add_right (z u v : ℂ) :
    complexDot z (u + v) = complexDot z u + complexDot z v := by
  simp [complexDot, Complex.add_re, Complex.add_im]
  ring

private lemma complexDot_mul_residual (z c w : ℂ) :
    complexDot z w = c.re * ‖z‖ ^ 2 + complexDot z (w - c * z) := by
  calc
    complexDot z w = complexDot z (c * z + (w - c * z)) := by
      congr 1
      ring
    _ = complexDot z (c * z) + complexDot z (w - c * z) := complexDot_add_right _ _ _
    _ = c.re * ‖z‖ ^ 2 + complexDot z (w - c * z) := by rw [complexDot_mul_left]

private lemma abs_complexDot_le (z w : ℂ) :
    |complexDot z w| ≤ ‖z‖ * ‖w‖ := by
  rw [complexDot_conj_mul]
  calc
    |(conj z * w).re| ≤ ‖conj z * w‖ := by
      simpa only [RCLike.re_eq_complex_re] using
        (RCLike.abs_re_le_norm (K := ℂ) (conj z * w))
    _ = ‖z‖ * ‖w‖ := by simp

/- Proof sketch. Put `n s = ‖f s‖ ^ 2 = (f s).re ^ 2 + (f s).im ^ 2`; it has derivative
`2 * (starRingEnd ℂ (f s) * F s).re` (derivatives of `re`, `im`). Write
`(conj f * F).re = (m s).re * ‖f s‖ ^ 2 + (conj f * (F - m f)).re` and bound the last term by
`‖f‖ * ‖F - m f‖ ≤ K ‖f‖ ^ 2`. Then `φ s = n s * exp (-2 ((M s).re + K s))` has derivative
`≤ 0` and `ψ s = n s * exp (2 (K s - (M s).re))` has derivative `≥ 0` on `[a, b]`
(`HasDerivAt.re` of `M`), so `φ b ≤ φ a` and `ψ a ≤ ψ b`
(`antitoneOn_of_deriv_nonpos` / `monotoneOn_of_deriv_nonneg` on `Icc a b`, or
`image_le_of_deriv_right_le_deriv_boundary`). Take square roots (`Real.sqrt_le_sqrt`,
`Real.exp` halves). -/
/-- If `f' - m f` is at most `K |f|`, then `|f|` grows at most like
`exp (Re M + K s)` forwards and backwards, where `M' = m`. -/
theorem norm_le_of_deriv_sub_mul_le {f F M m : ℝ → ℂ} {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (F s) s) (hM : ∀ s ∈ Icc a b, HasDerivAt M (m s) s)
    (hle : ∀ s ∈ Icc a b, ‖F s - m s * f s‖ ≤ K * ‖f s‖) :
    ‖f b‖ ≤ ‖f a‖ * Real.exp ((M b - M a).re + K * (b - a)) ∧
      ‖f a‖ ≤ ‖f b‖ * Real.exp (-(M b - M a).re + K * (b - a)) := by
  let n : ℝ → ℝ := fun s => ‖f s‖ ^ 2
  let A : ℝ → ℝ := fun s => (M s).re + K * s
  let B : ℝ → ℝ := fun s => K * s - (M s).re
  let φ : ℝ → ℝ := fun s => n s * Real.exp (-2 * A s)
  let ψ : ℝ → ℝ := fun s => n s * Real.exp (2 * B s)
  let Dφ : ℝ → ℝ := fun s =>
    2 * Real.exp (-2 * A s) *
      (complexDot (f s) (F s - m s * f s) - K * n s)
  let Dψ : ℝ → ℝ := fun s =>
    2 * Real.exp (2 * B s) *
      (complexDot (f s) (F s - m s * f s) + K * n s)
  have hdot_abs : ∀ s ∈ Icc a b,
      |complexDot (f s) (F s - m s * f s)| ≤ K * n s := by
    intro s hs
    calc
      |complexDot (f s) (F s - m s * f s)|
          ≤ ‖f s‖ * ‖F s - m s * f s‖ := abs_complexDot_le _ _
      _ ≤ ‖f s‖ * (K * ‖f s‖) :=
        mul_le_mul_of_nonneg_left (hle s hs) (norm_nonneg _)
      _ = K * n s := by dsimp [n]; ring
  have hφ_at : ∀ s ∈ Icc a b, HasDerivAt φ (Dφ s) s := by
    intro s hs
    have hN := hasDerivAt_complex_norm_sq (hf s hs)
    have hKId : HasDerivAt (fun t => K * t) K s := by
      simpa using (hasDerivAt_id s).const_mul K
    have hA : HasDerivAt A ((m s).re + K) s := by
      change HasDerivAt ((fun t => (M t).re) + (fun t => K * t)) _ s
      exact (hasDerivAt_re_part (hM s hs)).add hKId
    have hArg : HasDerivAt (fun t => -2 * A t) (-2 * ((m s).re + K)) s := by
      simpa using hA.const_mul (-2)
    have hE := hArg.exp
    have hφprod : HasDerivAt φ
        ((2 * complexDot (f s) (F s)) * Real.exp (-2 * A s) +
          n s * (Real.exp (-2 * A s) * (-2 * ((m s).re + K)))) s := by
      change HasDerivAt
        ((fun t => ‖f t‖ ^ 2) * (fun t => Real.exp (-2 * A t))) _ s
      exact hN.mul hE
    apply hφprod.congr_deriv
    dsimp [Dφ, n]
    rw [complexDot_mul_residual]
    ring
  have hψ_at : ∀ s ∈ Icc a b, HasDerivAt ψ (Dψ s) s := by
    intro s hs
    have hN := hasDerivAt_complex_norm_sq (hf s hs)
    have hKId : HasDerivAt (fun t => K * t) K s := by
      simpa using (hasDerivAt_id s).const_mul K
    have hB : HasDerivAt B (K - (m s).re) s := by
      change HasDerivAt ((fun t => K * t) - (fun t => (M t).re)) _ s
      exact hKId.sub (hasDerivAt_re_part (hM s hs))
    have hArg : HasDerivAt (fun t => 2 * B t) (2 * (K - (m s).re)) s := by
      simpa using hB.const_mul 2
    have hE := hArg.exp
    have hψprod : HasDerivAt ψ
        ((2 * complexDot (f s) (F s)) * Real.exp (2 * B s) +
          n s * (Real.exp (2 * B s) * (2 * (K - (m s).re)))) s := by
      change HasDerivAt
        ((fun t => ‖f t‖ ^ 2) * (fun t => Real.exp (2 * B t))) _ s
      exact hN.mul hE
    apply hψprod.congr_deriv
    dsimp [Dψ, n]
    rw [complexDot_mul_residual]
    ring
  have hDφ_nonpos : ∀ s ∈ Icc a b, Dφ s ≤ 0 := by
    intro s hs
    dsimp [Dφ]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr ((abs_le.mp (hdot_abs s hs)).2))
  have hDψ_nonneg : ∀ s ∈ Icc a b, 0 ≤ Dψ s := by
    intro s hs
    dsimp [Dψ]
    apply mul_nonneg (by positivity)
    have hlow := (abs_le.mp (hdot_abs s hs)).1
    linarith
  have hφ_cont : ContinuousOn φ (Icc a b) := by
    intro s hs
    exact (hφ_at s hs).continuousAt.continuousWithinAt
  have hψ_cont : ContinuousOn ψ (Icc a b) := by
    intro s hs
    exact (hψ_at s hs).continuousAt.continuousWithinAt
  have hφba : φ b ≤ φ a := by
    have hfence := image_le_of_deriv_right_le_deriv_boundary
      (f := φ) (f' := Dφ) (B := fun _ => φ a) (B' := fun _ => 0) hφ_cont
      (fun s hs => (hφ_at s ⟨hs.1, le_of_lt hs.2⟩).hasDerivWithinAt)
      (show φ a ≤ (fun _ => φ a) a by rfl) continuousOn_const
      (fun s hs => (hasDerivAt_const s (φ a)).hasDerivWithinAt)
      (fun s hs => hDφ_nonpos s ⟨hs.1, le_of_lt hs.2⟩)
    exact hfence (right_mem_Icc.mpr hab)
  have hψab : ψ a ≤ ψ b := by
    have hneg_cont : ContinuousOn (fun s => -ψ s) (Icc a b) := hψ_cont.neg
    have hneg_deriv : ∀ s ∈ Icc a b, -Dψ s ≤ 0 := by
      intro s hs
      exact neg_nonpos.mpr (hDψ_nonneg s hs)
    have hfence := image_le_of_deriv_right_le_deriv_boundary
      (f := fun s => -ψ s) (f' := fun s => -Dψ s)
      (B := fun _ => -ψ a) (B' := fun _ => 0) hneg_cont
      (fun s hs => (hψ_at s ⟨hs.1, le_of_lt hs.2⟩).neg.hasDerivWithinAt)
      (show -ψ a ≤ (fun _ => -ψ a) a by rfl) continuousOn_const
      (fun s hs => (hasDerivAt_const s (-ψ a)).hasDerivWithinAt)
      (fun s hs => hneg_deriv s ⟨hs.1, le_of_lt hs.2⟩)
    have hneg : -ψ b ≤ -ψ a := hfence (right_mem_Icc.mpr hab)
    exact (neg_le_neg_iff.mp hneg)
  have hA_diff : A b - A a = (M b - M a).re + K * (b - a) := by
    simp [A, Complex.sub_re]
    ring
  have hB_diff : B b - B a = -(M b - M a).re + K * (b - a) := by
    simp [B, Complex.sub_re]
    ring
  have hφ_scale := mul_le_mul_of_nonneg_right hφba (Real.exp_nonneg (2 * A b))
  have hφ_left : φ b * Real.exp (2 * A b) = n b := by
    dsimp [φ, n]
    rw [mul_assoc, ← Real.exp_add]
    rw [show -2 * A b + 2 * A b = 0 by ring, Real.exp_zero]
    ring
  have hφ_right : φ a * Real.exp (2 * A b) =
      n a * Real.exp (2 * (A b - A a)) := by
    dsimp [φ, n]
    rw [mul_assoc, ← Real.exp_add]
    rw [show -2 * A a + 2 * A b = 2 * (A b - A a) by ring]
  have hnorm_sq_forward : n b ≤ n a * Real.exp (2 * (A b - A a)) := by
    calc
      n b = φ b * Real.exp (2 * A b) := hφ_left.symm
      _ ≤ φ a * Real.exp (2 * A b) := hφ_scale
      _ = n a * Real.exp (2 * (A b - A a)) := hφ_right
  have hforward_sq : ‖f b‖ ^ 2 ≤
      (‖f a‖ * Real.exp ((M b - M a).re + K * (b - a))) ^ 2 := by
    have h := hnorm_sq_forward
    rw [hA_diff] at h
    calc
      ‖f b‖ ^ 2 ≤ ‖f a‖ ^ 2 * Real.exp
          (2 * ((M b - M a).re + K * (b - a))) := by simpa [n] using h
      _ = (‖f a‖ * Real.exp ((M b - M a).re + K * (b - a))) ^ 2 := by
        rw [show 2 * ((M b - M a).re + K * (b - a)) =
          ((M b - M a).re + K * (b - a)) + ((M b - M a).re + K * (b - a)) by ring,
          Real.exp_add]
        ring
  have hforward : ‖f b‖ ≤
      ‖f a‖ * Real.exp ((M b - M a).re + K * (b - a)) :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))).mp
      hforward_sq
  have hψ_scale := mul_le_mul_of_nonneg_right hψab (Real.exp_nonneg (-2 * B a))
  have hψ_left : ψ a * Real.exp (-2 * B a) = n a := by
    dsimp [ψ, n]
    rw [mul_assoc, ← Real.exp_add]
    rw [show 2 * B a + -2 * B a = 0 by ring, Real.exp_zero]
    ring
  have hψ_right : ψ b * Real.exp (-2 * B a) =
      n b * Real.exp (2 * (B b - B a)) := by
    dsimp [ψ, n]
    rw [mul_assoc, ← Real.exp_add]
    rw [show 2 * B b + -2 * B a = 2 * (B b - B a) by ring]
  have hnorm_sq_backward : n a ≤ n b * Real.exp (2 * (B b - B a)) := by
    calc
      n a = ψ a * Real.exp (-2 * B a) := hψ_left.symm
      _ ≤ ψ b * Real.exp (-2 * B a) := hψ_scale
      _ = n b * Real.exp (2 * (B b - B a)) := hψ_right
  have hbackward_sq : ‖f a‖ ^ 2 ≤
      (‖f b‖ * Real.exp (-(M b - M a).re + K * (b - a))) ^ 2 := by
    have h := hnorm_sq_backward
    rw [hB_diff] at h
    calc
      ‖f a‖ ^ 2 ≤ ‖f b‖ ^ 2 * Real.exp
          (2 * (-(M b - M a).re + K * (b - a))) := by simpa [n] using h
      _ = (‖f b‖ * Real.exp (-(M b - M a).re + K * (b - a))) ^ 2 := by
        rw [show 2 * (-(M b - M a).re + K * (b - a)) =
          (-(M b - M a).re + K * (b - a)) + (-(M b - M a).re + K * (b - a)) by ring,
          Real.exp_add]
        ring
  have hbackward : ‖f a‖ ≤
      ‖f b‖ * Real.exp (-(M b - M a).re + K * (b - a)) :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))).mp
      hbackward_sq
  exact ⟨hforward, hbackward⟩

end Hilbert16.AdditiveA
