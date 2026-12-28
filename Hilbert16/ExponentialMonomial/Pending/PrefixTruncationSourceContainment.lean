import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
/-! # Exact prefix truncations inside a fixed source truncation -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

/-- Exact child membership and the source bound suffice for containment.
Use P.exact_terms for original child membership and hbound for the strict
source cutoff, then sourcePrefixTruncation.exact_terms in the reverse direction.
This asserts containment only; the original truncation is retained.
Source: 04-calculus.tex:101–127,141–158,299–308. -/
theorem prefixTruncation_terms_subset_source {m n : ℕ} {b : Space n}
    (T : PacketTree m n b) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (P : PrefixTruncation T sign j α M)
    (hbound : ∀ a ∈ P.terms, a < max 0 M + 1) :
    P.terms ⊆ (sourcePrefixTruncation T sign j α M).terms := by
  intro a ha
  rw [(sourcePrefixTruncation T sign j α M).exact_terms]
  exact ⟨((P.exact_terms a).mp ha).1, hbound a ha⟩

end Hilbert16.ExponentialMonomial
