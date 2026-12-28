import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # Vertical jets of Taylor polynomials of two orders

The vertical jets of two Taylor polynomials of one real reference differ by the terms between the two orders; with
bounded real jets they are of the size of the first omitted power of the height.
Source: `04-calculus.tex:46–57,795–811`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Finset Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply

/-- The vertical jets of the Taylor polynomials of orders `lo ≤ hi` differ by at most the number of the omitted
orders times the bound of their real jets times the first omitted power of the height. -/
theorem realJet_realTaylor_gap (f : ℝ → ℂ) (u : ℝ) {v C : ℝ} {lo hi a : ℕ} (ha : a ≤ lo) (ordered : lo ≤ hi)
    (unit : |v| ≤ 1) (C0 : 0 ≤ C) (bound : ∀ e, lo < e → e ≤ hi → ‖realJet e f u‖ ≤ C) :
    ‖realJet a (realTaylor hi f u) v - realJet a (realTaylor lo f u) v‖ ≤ ((hi - lo : ℕ) : ℝ) * C * |v| ^ (lo + 1 - a) := by
  rw [realJet_realTaylor, realJet_realTaylor, sum_range_sub_sum_range (by omega : lo + 1 - a ≤ hi + 1 - a)]
  have interval : (range (hi + 1 - a)).filter (lo + 1 - a ≤ ·) = Ico (lo + 1 - a) (hi + 1 - a) := by
    ext h
    simp [and_comm]
  rw [interval]
  refine (norm_sum_le _ _).trans ?_
  have term : ∀ h ∈ Ico (lo + 1 - a) (hi + 1 - a),
      ‖Complex.I ^ (h + a) * (v : ℂ) ^ h / (h.factorial : ℂ) * realJet (h + a) f u‖ ≤ C * |v| ^ (lo + 1 - a) := by
    intro h hh
    obtain ⟨low, high⟩ := mem_Ico.mp hh
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast]
    have f1 : (1 : ℝ) ≤ h.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h.factorial_ne_zero
    have p : |v| ^ h ≤ |v| ^ (lo + 1 - a) := pow_le_pow_of_le_one (abs_nonneg v) unit low
    have j := bound (h + a) (by omega) (by omega)
    have q : |v| ^ h / (h.factorial : ℝ) ≤ |v| ^ h := div_le_self (by positivity) f1
    calc |v| ^ h / (h.factorial : ℝ) * ‖realJet (h + a) f u‖ ≤ |v| ^ (lo + 1 - a) * C := by
          gcongr
          exact q.trans p
      _ = C * |v| ^ (lo + 1 - a) := by ring
  refine (sum_le_sum term).trans ?_
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
  have : hi + 1 - a - (lo + 1 - a) = hi - lo := by omega
  rw [this]
  ring_nf
  exact le_rfl

#print axioms realJet_realTaylor_gap

end Hilbert16.CleanRoom
