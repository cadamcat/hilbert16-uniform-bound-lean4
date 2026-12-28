import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Bounded backgrounds on the band rooms of a controlled family

On a band room of a member of a controlled family, within unit angular height, every band
background is bounded by a fixed multiple of the common bound (Taylor comparison of order zero and
the bounded reference jets), and the real reference background is bounded by the common bound.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–77`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Hilbert16.Blueprint

/-- The zeroth real jet of a function is the function itself. -/
private theorem band_realJet_zero (f : ℝ → ℂ) : realJet 0 f = f := rfl

/-- The factor `(I v)^h / h!` of a Taylor term has norm at most one when `|v| ≤ 1`. -/
private theorem band_taylor_factor_norm {h : ℕ} {v : ℝ} (hv : |v| ≤ 1) :
    ‖(Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ)‖ ≤ 1 := by
  rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_natCast, div_le_one]
  · exact (pow_le_one₀ (abs_nonneg v) hv).trans (Nat.one_le_cast.mpr (Nat.factorial_pos h))
  · exact_mod_cast Nat.factorial_pos h

/-- The real Taylor continuation of reference jets bounded by `C` has norm at most `(N + 1) C`
when `|v| ≤ 1`. -/
private theorem band_realTaylor_norm {N : ℕ} {ref : ℝ → ℂ} {C : ℝ} {u v : ℝ} (hv : |v| ≤ 1)
    (hC : ∀ a : ℕ, a ≤ N + 1 → ‖realJet a ref u‖ ≤ C) :
    ‖realTaylor N ref u v‖ ≤ ((N : ℝ) + 1) * C := by
  unfold realTaylor
  calc ‖∑ h ∈ Finset.range (N + 1),
        (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h ref u‖
      ≤ ∑ h ∈ Finset.range (N + 1),
          ‖(Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h ref u‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _h ∈ Finset.range (N + 1), C := by
        apply Finset.sum_le_sum
        intro h hh
        have hh' : h ≤ N + 1 := by
          have := Finset.mem_range.mp hh
          omega
        rw [norm_mul]
        calc ‖(Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ)‖ * ‖realJet h ref u‖
            ≤ 1 * C := mul_le_mul (band_taylor_factor_norm hv) (hC h hh') (norm_nonneg _) zero_le_one
          _ = C := one_mul C
    _ = ((N : ℝ) + 1) * C := by
        simp [Finset.sum_const, Finset.card_range]

/-- Band backgrounds and real reference backgrounds are bounded on the band rooms.

Proof sketch. Put `Bc := T.backgroundControl i sign j l`, `N := R.taylorOrder`, `u := w.re`,
`v := w.im`, so `w = (u : ℂ) + Complex.I * v` (`Complex.re_add_im`, `mul_comm`). `w ∈ Bc.domain`
(`T.background_domain`) and `Bc.value w = det.background w l` (`T.background_value`).
`Bc.comparison 0 (Nat.zero_le _) u v` with `realJet 0 f = f` (`realJet`, `Function.iterate_zero`)
gives `‖Bc.value w - realTaylor N Bc.reference u v‖ ≤ Bc.constant * |v| ^ (N + 1) ≤ Bc.constant`
(`|v| ≤ 1`, `pow_le_one₀`). In `realTaylor N Bc.reference u v = ∑ h < N + 1, (I v)^h / h! * realJet h
Bc.reference u` each term has norm `≤ |v|^h / h! * ‖realJet h Bc.reference u‖ ≤ Bc.constant`
(`Bc.real_jet_bound h (h ≤ N + 1) u ⟨v, _⟩`, `Nat.one_le_cast` of `Nat.factorial_pos`), so the sum
has norm `≤ (N + 1) Bc.constant` (`norm_sum_le`, `Finset.sum_le_card_nsmul`). Triangle inequality and
`T.background_bound` give the first bound. Second: `Bc.real_jet_bound 0` with
`T.background_reference` (`‖(x : ℂ)‖ = |x|`, `Complex.norm_real`). -/
theorem band_background_bounds {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι) (i : ι)
    (sign : Bool) (j l : Fin m) {w : ℂ} (hw : w ∈ ((T.test i).geometry.room sign j).domain)
    (hf : (T.test i).workingAnchor - R.backstep ≤ w.re)
    (hv : |w.im| ≤ 1) :
    ‖((T.test i).geometry.determination sign j).background w l‖ ≤
        ((R.taylorOrder : ℝ) + 2) * T.commonBound ∧
      |(T.test i).path.referenceBackground w.re l| ≤ T.commonBound := by
  have hw' : (w.re : ℂ) + Complex.I * (w.im : ℂ) = w := by
    rw [mul_comm]
    exact Complex.re_add_im w
  have hdom : (w.re : ℂ) + Complex.I * (w.im : ℂ) ∈
      (T.backgroundControl i sign j l).domain := by
    rw [hw']
    exact T.background_domain i sign j l ⟨hw, hf⟩
  have hval : (T.backgroundControl i sign j l).value w =
      ((T.test i).geometry.determination sign j).background w l :=
    T.background_value i sign j l hw
  have hC : (T.backgroundControl i sign j l).constant ≤ T.commonBound :=
    T.background_bound i sign j l
  have hCpos : 0 < (T.backgroundControl i sign j l).constant :=
    (T.backgroundControl i sign j l).constant_positive
  have hjet : ∀ a : ℕ, a ≤ R.taylorOrder + 1 →
      ‖realJet a (T.backgroundControl i sign j l).reference w.re‖ ≤
        (T.backgroundControl i sign j l).constant := fun a ha =>
    (T.backgroundControl i sign j l).real_jet_bound a ha w.re ⟨w.im, hdom⟩
  constructor
  · have hcmp := (T.backgroundControl i sign j l).comparison 0 (Nat.zero_le _) w.re w.im hdom
    have hpow : |w.im| ^ (R.taylorOrder + 1 - 0) ≤ 1 := pow_le_one₀ (abs_nonneg _) hv
    simp only [band_realJet_zero, Nat.sub_zero, hw'] at hcmp
    have hsmall : ‖(T.backgroundControl i sign j l).value w -
        realTaylor R.taylorOrder (T.backgroundControl i sign j l).reference w.re w.im‖ ≤
        (T.backgroundControl i sign j l).constant :=
      hcmp.trans (mul_le_of_le_one_right hCpos.le hpow)
    have hT := band_realTaylor_norm hv (fun a ha => hjet a ha)
    have htri : ‖(T.backgroundControl i sign j l).value w‖ ≤
        ‖(T.backgroundControl i sign j l).value w -
          realTaylor R.taylorOrder (T.backgroundControl i sign j l).reference w.re w.im‖ +
        ‖realTaylor R.taylorOrder (T.backgroundControl i sign j l).reference w.re w.im‖ := by
      calc ‖(T.backgroundControl i sign j l).value w‖
          = ‖((T.backgroundControl i sign j l).value w -
              realTaylor R.taylorOrder (T.backgroundControl i sign j l).reference w.re w.im) +
            realTaylor R.taylorOrder (T.backgroundControl i sign j l).reference w.re w.im‖ := by
            rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have hsplit : ((R.taylorOrder : ℝ) + 2) * (T.backgroundControl i sign j l).constant =
        (T.backgroundControl i sign j l).constant +
          ((R.taylorOrder : ℝ) + 1) * (T.backgroundControl i sign j l).constant := by
      ring
    have hnorm : ‖(T.backgroundControl i sign j l).value w‖ ≤
        ((R.taylorOrder : ℝ) + 2) * (T.backgroundControl i sign j l).constant := by
      rw [hsplit]
      linarith
    rw [← hval]
    exact hnorm.trans (mul_le_mul_of_nonneg_left hC (by positivity))
  · have h0 := hjet 0 (Nat.zero_le _)
    rw [band_realJet_zero, T.background_reference i sign j l w.re, Complex.norm_real,
      Real.norm_eq_abs] at h0
    exact h0.trans hC

end Hilbert16.AdditiveA
