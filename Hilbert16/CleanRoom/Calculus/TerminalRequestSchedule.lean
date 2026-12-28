import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FirstLeaf
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.TerminalRequestAt
/-! # The next requests before the family is selected

Both requests keep every previously selected join. At the positive-depth
step the new contour is at the next band. Source: `03-separation.tex:91–112,142–147,1065–1147`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The extension at a child reads only the finite request and its retained join indices. -/
theorem childRequestAt_extension (R : PacketRequest m n k b) (p : Fin m) (ell : Space m)
    (held : ∀ j ∈ R.retainedJoins, j < p) (a ε : ℝ) (hε : 0 < ε) :
    LaterRequestExtension R (childRequestAt C R p ell a ε hε) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, le_rfl,
    le_max_left _ _, ?_, ?_⟩
  · exact Finset.subset_union_left
  · intro j hj
    exact Finset.mem_insert_of_mem hj
  · exact subset_rfl
  · intro u hu
    exact hu
  · exact le_max_left _ _
  · intro j
    simp only [childRequestAt]
    split_ifs with h
    · subst h
      exact min_le_left _ _
    · exact le_rfl
  · intro t ht
    exact List.mem_append_left _ ht
  · intro r hr
    simp only [childRequestAt, Finset.mem_union]
    exact Or.inl hr
  · exact le_rfl
  · exact le_max_left _ _
  · exact le_rfl
  · exact subset_rfl
  · exact ⟨subset_rfl, fun _ hU => hU⟩
  · intro j hj
    have hjp : j ≠ p := ne_of_lt (held j hj)
    simp only [childRequestAt, ite_eq_right hjp]
    exact le_rfl
  · intro q hq
    exact hq
  · intro r hr hnot j0 hj0 l hl
    simp only [childRequestAt, Finset.mem_union, Finset.mem_image] at hr
    rcases hr with h | ⟨j', -, rfl⟩
    · exact absurd h hnot
    · have hlt : l < p := lt_of_le_of_lt hl (held j0 hj0)
      have hcond : ¬(j' ≤ l ∧ l = p) := fun hc => (ne_of_lt hlt) hc.2
      simp only [childNormalization, ite_eq_right hcond]
  · intro t ht hj
    simp only [childRequestAt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with old | rfl | rfl
    · exact old
    · exact (lt_irrefl p (held p hj)).elim
    · exact (lt_irrefl p (held p hj)).elim

/-- The terminal request too can be prepared from the join indices alone. -/
theorem terminalRequestAt_extension (R : PacketRequest m n k b) (p : Fin m) (ell : Space m)
    (held : ∀ j ∈ R.retainedJoins, j < p)
    (a : ℝ) (room : OrdinaryRoom n b) (hsmaller : room.smaller ⊆ R.ordinary.smaller)
    (hlarger : room.larger ⊆ R.ordinary.larger) :
    LaterRequestExtension R (terminalRequestAt C R p ell a room) := by
  refine ⟨⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl,
    fun _ hu => List.mem_append_left _ hu,
    le_max_left _ _, fun _ => le_rfl,
    fun _ ht => List.mem_append_left _ ht,
    Finset.Subset.rfl, le_rfl,
    le_max_left _ _, le_rfl,
    hsmaller, hlarger, fun _ hU => hU⟩,
    fun _ _ => le_rfl,
    fun _ hp => hp,
    le_rfl,
    le_max_left _ _,
    fun r hr hnot => (hnot hr).elim, ?_⟩
  · intro t ht hj
    simp only [terminalRequestAt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with old | rfl | rfl
    · exact old
    · exact (lt_irrefl p (held p hj)).elim
    · exact (lt_irrefl p (held p hj)).elim

#print axioms childRequestAt_extension
#print axioms terminalRequestAt_extension

end Hilbert16.CleanRoom
