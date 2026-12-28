import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.LeadingBuffer
import Hilbert16.PackageProofs.FiniteChildIsolation.Request
/-!
# The child request extends the parent's request

The child request only adds labels, a join, transitions and normalizations,
raises the Taylor order and the collar window constant, and lowers the join
parameter at the new join only; its new normalizations act at index `p`,
beyond every retained join of the parent.
Source: 03-separation.tex:91–112.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}


theorem childRequest_extension {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (a ε : ℝ) (hε : 0 < ε) : LaterRequestExtension G.request (childRequest G a ε hε) := by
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
    simp only [childRequest]
    split_ifs with h
    · subst h
      exact min_le_left _ _
    · exact le_rfl
  · intro t ht
    exact List.mem_append_left _ ht
  · intro r hr
    simp only [childRequest, Finset.mem_union]
    exact Or.inl hr
  · exact le_rfl
  · exact le_max_left _ _
  · exact le_rfl
  · exact subset_rfl
  · exact ⟨subset_rfl, fun _ hU => hU⟩
  · intro j hj
    have hjp : j ≠ p := ne_of_lt (G.no_later_joins j hj)
    simp only [childRequest, ite_eq_right hjp]
    exact le_rfl
  · intro q hq
    exact hq
  · intro r hr hnot j0 hj0 l hl
    simp only [childRequest, Finset.mem_union, Finset.mem_image] at hr
    rcases hr with h | ⟨j', -, rfl⟩
    · exact absurd h hnot
    · have hlt : l < p := lt_of_le_of_lt hl (G.no_later_joins j0 hj0)
      have hcond : ¬(j' ≤ l ∧ l = p) := fun hc => (ne_of_lt hlt) hc.2
      simp only [childNormalization, ite_eq_right hcond]
  · intro t ht hj
    simp only [childRequest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with old | rfl | rfl
    · exact old
    · exact (lt_irrefl p (G.no_later_joins p hj)).elim
    · exact (lt_irrefl p (G.no_later_joins p hj)).elim

end Hilbert16.PackageProofs.FiniteChildIsolation
