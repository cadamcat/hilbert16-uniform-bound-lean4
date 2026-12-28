import Hilbert16.Blueprint.Controls
import Hilbert16.CleanRoom.Calculus.TaylorJetGap
/-! # Taylor polynomials with equal low jets on one column

Two functions whose real jets agree at a column up to an order, and whose higher jets are bounded, have Taylor
polynomials which differ by the next power of the height. A controlled background on the column is that close to
the Taylor polynomial of any function with the jets of its reference up to that order.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–77,663–694`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Finset Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply

/-- Taylor polynomials of two functions with the same real jets up to an order at a column differ by the next power
of the height. -/
theorem realTaylor_sub_of_jets {f g : ℝ → ℂ} {u v C : ℝ} {N M order : ℕ} (hN : order ≤ N) (hM : order ≤ M)
    (unit : |v| ≤ 1) (C0 : 0 ≤ C) (same : ∀ e ≤ order, realJet e f u = realJet e g u)
    (boundf : ∀ e, order < e → e ≤ N → ‖realJet e f u‖ ≤ C) (boundg : ∀ e, order < e → e ≤ M → ‖realJet e g u‖ ≤ C) :
    ‖realTaylor N f u v - realTaylor M g u v‖ ≤
      (((N - order : ℕ) : ℝ) + ((M - order : ℕ) : ℝ)) * C * |v| ^ (order + 1) := by
  have tf := realJet_realTaylor_gap f u (v := v) (a := 0) (Nat.zero_le order) hN unit C0 boundf
  have tg := realJet_realTaylor_gap g u (v := v) (a := 0) (Nat.zero_le order) hM unit C0 boundg
  have eqLow : realTaylor order f u = realTaylor order g u := by
    funext w
    unfold realTaylor
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [same h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh))]
  simp only [show ∀ F : ℝ → ℂ, realJet 0 F = F from fun _ => rfl, Nat.sub_zero] at tf tg
  rw [eqLow] at tf
  have split : realTaylor N f u v - realTaylor M g u v =
      (realTaylor N f u v - realTaylor order g u v) - (realTaylor M g u v - realTaylor order g u v) := by ring
  rw [split]
  calc _ ≤ ‖realTaylor N f u v - realTaylor order g u v‖ + ‖realTaylor M g u v - realTaylor order g u v‖ :=
        norm_sub_le _ _
    _ ≤ ((N - order : ℕ) : ℝ) * C * |v| ^ (order + 1) + ((M - order : ℕ) : ℝ) * C * |v| ^ (order + 1) :=
        add_le_add tf tg
    _ = _ := by ring

/-- A controlled background is close, on a column, to the Taylor polynomial of a function with the jets of its
reference up to an order and bounded higher jets. -/
theorem ControlledBackground.close_of_jets {K : ℕ} (B : ControlledBackground K) {g : ℝ → ℂ} {u v M : ℝ}
    {N order : ℕ} (hN : order ≤ N) (hK : order ≤ K) (unit : |v| ≤ 1) (M0 : 0 ≤ M)
    (inside : (u : ℂ) + Complex.I * v ∈ B.domain) (same : ∀ e ≤ order, realJet e g u = realJet e B.reference u)
    (bound : ∀ e, order < e → e ≤ N → ‖realJet e g u‖ ≤ M) :
    ‖realTaylor N g u v - B.value ((u : ℂ) + Complex.I * v)‖ ≤
      ((((N - order : ℕ) : ℝ) + ((K - order : ℕ) : ℝ)) * max M B.constant + B.constant) * |v| ^ (order + 1) := by
  have refBound : ∀ e, order < e → e ≤ K → ‖realJet e B.reference u‖ ≤ max M B.constant := fun e _ he =>
    (B.real_jet_bound e (by omega) u ⟨v, inside⟩).trans (le_max_right _ _)
  have taylor := realTaylor_sub_of_jets (v := v) hN hK unit (le_max_of_le_left M0) same
    (fun e lo hi => (bound e lo hi).trans (le_max_left _ _)) refBound
  have cmp := B.comparison 0 (Nat.zero_le _) u v inside
  simp only [show ∀ F : ℝ → ℂ, realJet 0 F = F from fun _ => rfl, Nat.sub_zero] at cmp
  have pow : |v| ^ (K + 1) ≤ |v| ^ (order + 1) := pow_le_pow_of_le_one (abs_nonneg v) unit (by omega)
  have split : realTaylor N g u v - B.value ((u : ℂ) + Complex.I * v) =
      (realTaylor N g u v - realTaylor K B.reference u v) - (B.value ((u : ℂ) + Complex.I * v) -
        realTaylor K B.reference u v) := by ring
  rw [split]
  calc _ ≤ ‖realTaylor N g u v - realTaylor K B.reference u v‖ +
        ‖B.value ((u : ℂ) + Complex.I * v) - realTaylor K B.reference u v‖ := norm_sub_le _ _
    _ ≤ (((N - order : ℕ) : ℝ) + ((K - order : ℕ) : ℝ)) * max M B.constant * |v| ^ (order + 1) +
        B.constant * |v| ^ (order + 1) :=
        add_le_add taylor (cmp.trans (mul_le_mul_of_nonneg_left pow B.constant_positive.le))
    _ = _ := by ring

end Hilbert16.CleanRoom
