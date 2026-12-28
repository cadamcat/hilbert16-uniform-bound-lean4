import Mathlib.Analysis.Calculus.Taylor
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CorrectedStrips
import Hilbert16.CleanRoom.Calculus.FlatTwoPointStrips
import Hilbert16.CleanRoom.Calculus.HorizontalPointStrips
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # The real Taylor error between two entering columns

An ordinary trial matches the real composite branch jets through a
finite order at its complex target's abscissa. Bounds of the next
derivative on the short segment give the error needed to prescribe the
real input at the safe column.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127,695–786,839–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint
open scoped ContDiff

/-- Two real curves with equal jets through order `d` at one endpoint
differ at the other by at most the uniform next-derivative bound times
the interval length to power `d + 1`. -/
theorem horizontal_error_of_matched_jets {f g : ℝ → ℝ} {a b C D : ℝ} (d : ℕ)
    (smoothF : ∀ t ∈ uIcc a b, ContDiffAt ℝ (d + 1 : ℕ) f t)
    (smoothG : ∀ t ∈ uIcc a b, ContDiffAt ℝ (d + 1 : ℕ) g t)
    (jets : ∀ e ≤ d, iteratedDeriv e f a = iteratedDeriv e g a)
    (boundF : ∀ t ∈ uIcc a b, |iteratedDeriv (d + 1) f t| ≤ C)
    (boundG : ∀ t ∈ uIcc a b, |iteratedDeriv (d + 1) g t| ≤ D) :
    |f b - g b| ≤ (C + D) * |b - a| ^ (d + 1) := by
  by_cases same : a = b
  · subst b
    have value := jets 0 (Nat.zero_le d)
    simp only [iteratedDeriv_zero] at value
    simp [value]
  let h := f - g
  have smooth (t : ℝ) (ht : t ∈ uIcc a b) : ContDiffAt ℝ (d + 1 : ℕ) h t :=
    (smoothF t ht).sub (smoothG t ht)
  have zero : taylorWithinEval h d (uIcc a b) a b = 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro e he
    have ed : e ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
    have order : (e : ℕ∞ω) ≤ (d + 1 : ℕ) := by exact_mod_cast ed.trans (Nat.le_succ d)
    have ha := left_mem_uIcc (a := a) (b := b)
    have sm : ContDiffAt ℝ e h a := (smooth a ha).of_le order
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc same) sm ha,
      iteratedDeriv_sub ((smoothF a ha).of_le order) ((smoothG a ha).of_le order),
      jets e ed, sub_self, smul_zero]
  have sd : ContDiffOn ℝ (d + 1) h (uIcc a b) := by
    exact_mod_cast (show ContDiffOn ℝ (d + 1 : ℕ) h (uIcc a b) from
      fun t ht => (smooth t ht).contDiffWithinAt)
  obtain ⟨t, ht, eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv same sd
  have hclosed : t ∈ uIcc a b := uIoo_subset_uIcc_self ht
  have estimate : |iteratedDeriv (d + 1) h t| ≤ C + D := by
    rw [iteratedDeriv_sub (smoothF t hclosed) (smoothG t hclosed)]
    exact (abs_sub _ _).trans (add_le_add (boundF t hclosed) (boundG t hclosed))
  rw [zero, sub_zero] at eq
  change |h b| ≤ _
  rw [eq, abs_div, abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ ((d + 1).factorial : ℝ))]
  have factorial : (1 : ℝ) ≤ ((d + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (d + 1)
  exact (div_le_self (by positivity) factorial).trans
    (mul_le_mul_of_nonneg_right estimate (pow_nonneg (abs_nonneg _) _))

/-- The derivative estimates along the two real columns pay for the flat
correction of a strip which already has the high-order jets at its target. -/
theorem horizontalPointStrips_of_real_jets {r : ℕ} {c : Space r} {κ : Type} (O : StripTests r c κ)
    (narrow : O.width ≤ 1) (N : ℕ) (u v h : κ → ℝ) (curve : κ → ℝ → Space r)
    (heights : ∀ a, |h a| ≤ 1) (close : ∀ a, |v a - u a| ≤ 1)
    {B : ℝ} (B0 : 0 ≤ B)
    (smooth : ∀ a j t, t ∈ uIcc (u a) (v a) →
      ContDiffAt ℝ (N + 3 : ℕ) (fun s => curve a s j) t)
    (jets : ∀ a j e, e ≤ N + 2 →
      realJet e (fun s => (curve a s j : ℂ)) (u a) =
        realJet e (fun s => (O.reference a s j : ℂ)) (u a))
    (bounds : ∀ a j t, t ∈ uIcc (u a) (v a) →
      ‖realJet (N + 3) (fun s => (curve a s j : ℂ)) t‖ ≤ B) :
    ∃ ψ : StripCorrections r κ, ψ.centre = u ∧
      (∀ a, ψ.size a ≤ flatConstant N * (r * (Real.exp 1 * (B + max 0 (O.jetBound (N + 3))))) * |v a - u a|) ∧
      (∀ a, (correctedStrips O ψ narrow).value a (u a + Complex.I * h a) =
        O.value a (u a + Complex.I * h a)) ∧
      (∀ a, (correctedStrips O ψ narrow).value a (v a) = fun j => (curve a (v a) j : ℂ)) ∧
      ∀ a j e, e < N → realJet e (fun x => ((correctedStrips O ψ narrow).reference a x j : ℂ)) (u a) =
        realJet e (fun x => (O.reference a x j : ℂ)) (u a) := by
  refine horizontalPointStrips O narrow N u v h (fun a => curve a (v a)) heights
    (add_nonneg B0 (le_max_left _ _)) close ?_
  intro a j
  have testSmooth (t : ℝ) : ContDiffAt ℝ (N + 3 : ℕ) (fun s => O.reference a s j) t := by
    have hg := (O.reference_smooth a j).contDiffAt (x := t)
    exact (Complex.reCLM.contDiff.contDiffAt.comp t hg).of_le (by simp)
  refine horizontal_error_of_matched_jets (N + 2) (smooth a j) (fun t _ => testSmooth t) ?_ ?_ ?_
  · intro e he
    have eq := jets a j e he
    rw [Hilbert16.ImplicitRoots.realJet_ofReal, Hilbert16.ImplicitRoots.realJet_ofReal] at eq
    exact Complex.ofReal_injective eq
  · intro t ht
    simpa only [Hilbert16.ImplicitRoots.realJet_ofReal, Complex.norm_real, Real.norm_eq_abs] using bounds a j t ht
  · intro t _
    have h := (O.jet_bound a j (N + 3) t).trans (le_max_right 0 _)
    simpa only [Hilbert16.ImplicitRoots.realJet_ofReal, Complex.norm_real, Real.norm_eq_abs] using h

#print axioms horizontal_error_of_matched_jets
#print axioms horizontalPointStrips_of_real_jets

end Hilbert16.CleanRoom
