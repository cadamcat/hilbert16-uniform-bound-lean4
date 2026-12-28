import Hilbert16.Blueprint.Controls
import Hilbert16.CleanRoom.Calculus.TaylorJetGap
import Hilbert16.CleanRoom.Calculus.TaylorReferenceBackground
/-! # Taylor polynomials of a higher order as controlled backgrounds

The Taylor polynomial of a real reference to some order is a controlled background of every lower order on the
strip of height one beyond a start, when the real jets of the reference up to the higher order are bounded there.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–57,795–812`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply

/-- The strip of height one beyond a start. -/
def unitStripAfter (s : ℝ) : Set ℂ := {z : ℂ | s < z.re ∧ |z.im| < 1}

theorem unitStripAfter_open (s : ℝ) : IsOpen (unitStripAfter s) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

theorem vertical_mem_unitStripAfter {s u v : ℝ} (h : (u : ℂ) + Complex.I * (v : ℂ) ∈ unitStripAfter s) :
    s < u ∧ |v| < 1 := by
  have h' : s < ((u : ℂ) + Complex.I * (v : ℂ)).re ∧ |((u : ℂ) + Complex.I * (v : ℂ)).im| < 1 := h
  simpa using h'

/-- The Taylor polynomial of order `N` of a reference as a controlled background of order `K ≤ N` on the strip of
height one beyond a start. Source: `02-flags.tex:352–364`; `04-calculus.tex:795–812`. -/
def ControlledBackground.ofHigherTaylor {K N : ℕ} (ordered : K ≤ N) (f : ℝ → ℂ) (smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (s C : ℝ) (positive : 0 < C) (bounded : ∀ a ≤ N + 1, ∀ u : ℝ, s < u → ‖realJet a f u‖ ≤ C) :
    ControlledBackground K where
  domain := unitStripAfter s
  domain_open := unitStripAfter_open s
  reference := f
  value := fun z => realTaylor N f z.re z.im
  smooth := ((ControlledBackground.ofReferenceTaylor N f smooth (unitStripAfter_open s) C positive
    (fun a small u ⟨v, hv⟩ => bounded a small u (vertical_mem_unitStripAfter hv).1)).smooth).of_le
      (by exact_mod_cast Nat.add_le_add_right ordered 1)
  reference_smooth := smooth.of_le (by simp)
  constant := (N - K + 1 : ℕ) * C
  constant_positive := by positivity
  comparison := by
    intro a small u v inside
    have vertical : (fun w : ℝ =>
        realTaylor N f ((u : ℂ) + Complex.I * (w : ℂ)).re ((u : ℂ) + Complex.I * (w : ℂ)).im) =
        realTaylor N f u := by
      funext w
      simp
    obtain ⟨past, height⟩ := vertical_mem_unitStripAfter inside
    change ‖realJet a (fun w : ℝ =>
        realTaylor N f ((u : ℂ) + Complex.I * (w : ℂ)).re ((u : ℂ) + Complex.I * (w : ℂ)).im) v -
      realJet a (realTaylor K f u) v‖ ≤ _
    rw [vertical]
    have gap := realJet_realTaylor_gap f u small ordered height.le positive.le
      (fun e _ high => bounded e (by omega) u past)
    refine gap.trans ?_
    have count : ((N - K : ℕ) : ℝ) ≤ ((N - K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right count positive.le) (pow_nonneg (abs_nonneg v) _)
  real_jet_bound := fun a small u ⟨v, hv⟩ => by
    have one : (1 : ℝ) ≤ ((N - K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    have h := bounded a (by omega) u (vertical_mem_unitStripAfter hv).1
    calc ‖realJet a f u‖ ≤ C := h
      _ = 1 * C := (one_mul C).symm
      _ ≤ ((N - K + 1 : ℕ) : ℝ) * C := mul_le_mul_of_nonneg_right one positive.le

end Hilbert16.CleanRoom
