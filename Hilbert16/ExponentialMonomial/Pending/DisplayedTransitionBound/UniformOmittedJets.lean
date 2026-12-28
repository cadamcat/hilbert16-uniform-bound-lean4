import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueTruncate
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
/-! # Finite cutoff bounds from the original omitted term occurrences -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- A uniform bound on the actual omitted terms controls the whole
cutoff error, with every original finite multiplicity retained. -/
theorem TaylorSeries.subJetBound_truncation_of_omitted_bound {m d q : ℕ}
    (v : ComplexSpace q → TermValuation m d) (Z : ComplexSpace q → ℂ)
    (P : TaylorSeries m d) (M : ℝ) {U : Set (ComplexSpace q)} (hU : IsOpen U)
    (hsm : ∀ p ∈ P, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => TaylorSeries.weight (Z x) p.1 * p.2.value (v x)) U)
    {x : ComplexSpace q} (hx : x ∈ U) {word : List (ComplexDerivativeSlot q)}
    {D : ℝ} (hD : 0 ≤ D)
    (hterms : ∀ p ∈ P, M ≤ p.1 →
      SubJetBound (fun y => TaylorSeries.weight (Z y) p.1 * p.2.value (v y)) x word D) :
    SubJetBound (fun y => value (v y) (Z y) P - value (v y) (Z y) (truncate M P))
      x word ((P.length : ℝ) * D) := by
  let L := P.filter fun p => decide ¬p.1 < M
  have hmem : ∀ p ∈ L, p ∈ P ∧ M ≤ p.1 := by
    intro p hp
    obtain ⟨hp, hcut⟩ := List.mem_filter.mp hp
    exact ⟨hp, not_lt.mp (of_decide_eq_true hcut)⟩
  have hh := subJetBound_list_sum_const hU
    (fun p hp => hsm p (hmem p hp).1) hx hD (fun p hp => hterms p (hmem p hp).1 (hmem p hp).2)
  have heq : (fun y => value (v y) (Z y) P - value (v y) (Z y) (truncate M P)) =
      fun y => (L.map fun p => weight (Z y) p.1 * p.2.value (v y)).sum := by
    funext y
    have hsplit := value_truncate_add (v y) (Z y) M P
    rw [← hsplit]
    simp only [L, value]
    ring
  rw [heq]
  exact hh.mono (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (List.length_filter_le _ P)) hD)

end Hilbert16.ExponentialMonomial
