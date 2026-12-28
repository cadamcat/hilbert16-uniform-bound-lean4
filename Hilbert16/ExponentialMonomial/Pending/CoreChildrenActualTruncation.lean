import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Shallow atlas children inside an actual deeper truncation -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

/-- Both sides retain the original atlas children strictly below L.
Since L <= M < P.cutoff, the actual deeper truncation contains every such
child. Unfold coreChildren and use P.exact_terms in both directions.
This compares exact child sets, not the minima of different finite products.
Source: 04-calculus.tex:101–127,299–308. -/
theorem coreChildren_eq_actualTruncation_filter {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (M L : ℝ)
    (P : PrefixTruncation (C.backgroundAtlas l).tree sign j α M) (hL : L ≤ M) :
    (coreChildren C sign j.val j.isLt L).kids l α =
      P.terms.filter (fun a => a < L) := by
  classical
  ext a
  simp only [coreChildren, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
    Set.mem_Iic, decide_eq_true_eq, P.exact_terms]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, (lt_of_lt_of_le h3 hL).trans P.deeper⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, le_of_lt h3⟩, h3⟩

end Hilbert16.ExponentialMonomial
