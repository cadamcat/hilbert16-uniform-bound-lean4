import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SelectedEntryPrefixes
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CoefficientRoom
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalRequest
set_option autoImplicit false

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A later child collar touches only the new band. Its global labels and
the parents of its entering-band transitions may be announced before the
held joins are selected. -/
theorem probeChildRequest_held_of_announced (C : PacketCore Tag F n b)
    (ell : Space m) (R : PacketRequest m n k b) (p : Fin m) (a ε : ℝ) (hε : 0 < ε)
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (labels : probeChildLabels C ell p a ⊆ R.labels)
    (parents : ∀ sign (q : Fin m), q ≤ p →
      (sign, (⟨q.castSucc, prefixCoefficients ell q⟩ : PacketLabel m)) ∈ R.labels) :
    HeldDemandsKept R (probeChildRequest C ell R p a ε hε) := by
  classical
  have ext := probeChildRequest_extension C ell R p a ε hε joins
  refine ⟨WordsKept.of_subset Finset.Subset.rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j hj l mem touches
    exact (Finset.mem_union.mp mem).elim id (fun added => labels added)
  · intro j hj u mem touches
    change u ∈ R.domainUses ++ [probeChildUse ell true p a, probeChildUse ell false p a] at mem
    rcases List.mem_append.mp mem with old | new
    · exact old
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at new
      rcases new with rfl | rfl <;> rcases touches with before | ⟨_, band⟩
      · exact (not_le_of_gt (joins j hj) before).elim
      · cases band
      · exact (not_le_of_gt (joins j hj) before).elim
      · cases band
  · intro j hj r mem
    by_cases old : r ∈ R.normalizations
    · exact Or.inl old
    · exact Or.inr (ext.2.2.2.2.2.1 r mem old j hj)
  · intro j hj t mem bound fresh
    change t ∈ R.transitions ++ [probeChildTransition ell true p a, probeChildTransition ell false p a] at mem
    rcases List.mem_append.mp mem with old | new
    · exact (fresh old).elim
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at new
      rcases new with rfl | rfl
      · exact parents true p le_rfl
      · exact parents false p le_rfl
  · intro j hj t mem before
    change t ∈ R.transitions ++ [probeChildTransition ell true p a, probeChildTransition ell false p a] at mem
    rcases List.mem_append.mp mem with old | new
    · exact old
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at new
      rcases new with rfl | rfl <;> exact (not_le_of_gt (joins j hj) before).elim
  · exact HeldEntryPrefixes.of_selectedPath parents
      (fun _ listed fresh => (fresh ((Finset.mem_union.mp listed).elim id (fun added => labels added))).elim)
      (fun u used fresh => by
        change u ∈ R.domainUses ++ [probeChildUse ell true p a, probeChildUse ell false p a] at used
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at used
        rcases used.resolve_left fresh with rfl | rfl <;> exact ⟨le_rfl, a, rfl⟩)
      (fun t used fresh => by
        change t ∈ R.transitions ++ [probeChildTransition ell true p a, probeChildTransition ell false p a] at used
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at used
        rcases used.resolve_left fresh with rfl | rfl
        · exact ⟨true, _, rfl⟩
        · exact ⟨false, _, rfl⟩)

/-- The terminal visit has the same local collar demands as its child
request and leaves the normalization list fixed. -/
theorem probeTerminalRequest_held_of_announced (C : PacketCore Tag F n b)
    (ell : Space m) (R : PacketRequest m n k b) (p : Fin m) (a : ℝ)
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (labels : probeChildLabels C ell p a ⊆ R.labels)
    (parents : ∀ sign (q : Fin m), q ≤ p →
      (sign, (⟨q.castSucc, prefixCoefficients ell q⟩ : PacketLabel m)) ∈ R.labels) :
    HeldDemandsKept R (probeTerminalRequest C ell R p a) := by
  obtain ⟨words, items, entries⟩ :=
    probeChildRequest_held_of_announced C ell R p a 1 zero_lt_one joins labels parents
  exact ⟨words, ⟨items.labels, items.uses, fun _ _ _ old => Or.inl old,
    items.transitions, items.earlierTransitions⟩, entries⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
