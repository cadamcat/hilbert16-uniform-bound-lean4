import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PacketData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.RequestUnion
/-! # Finite request unions with both angular buffer lists -/

noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Adjoin two finite demands, including both lists of angular buffers.
The ordinary rooms are intersected and all numerical controls are strengthened.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,519–520. -/
def finiteRequestUnion (Q S : PacketRequest m n k b) : PacketRequest m n k b :=
  { unionReq Q S with angularBufferPowers := Q.angularBufferPowers ++ S.angularBufferPowers }

/-- The first finite demand is retained by the union. -/
theorem finiteRequestUnion_refines_left (Q S : PacketRequest m n k b) :
    Q.Refines (finiteRequestUnion Q S) :=
  unionReq_refines_left Q S

/-- The second finite demand is retained by the union. -/
theorem finiteRequestUnion_refines_right (Q S : PacketRequest m n k b) :
    S.Refines (finiteRequestUnion Q S) :=
  unionReq_refines_right Q S

/-- Both lists of angular buffers are retained, including the second list
which does not occur in the definition of request refinement. -/
theorem finiteRequestUnion_buffers (Q S : PacketRequest m n k b) :
    (∀ p ∈ Q.angularBufferPowers, p ∈ (finiteRequestUnion Q S).angularBufferPowers) ∧
      ∀ p ∈ S.angularBufferPowers, p ∈ (finiteRequestUnion Q S).angularBufferPowers :=
  ⟨fun _ h => List.mem_append_left _ h, fun _ h => List.mem_append_right _ h⟩

/-- The input of a ready request has exactly the output's retained joins:
the datum's initial plan retains its input joins. -/
theorem RoomComplexPathSupply.ready_input_joins {C : PacketCore Tag F n b} {D : PacketData C}
    (V : RoomComplexPathSupply C D) (R Q : PacketRequest m n k b) (hQ : V.ready R Q) :
    Q.retainedJoins = R.retainedJoins :=
  (D.availability.initial_joins Q).symm.trans (V.retained_joins R Q hQ)

/-- With no additional retained joins, the first ready request can be
extended by any finite second demand. Both buffer lists, the safe interval and
the collar window are paid before any controlled family is selected.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,519–520. -/
theorem RoomComplexPathSupply.ready_union_left {C : PacketCore Tag F n b} {D : PacketData C}
    (V : RoomComplexPathSupply C D) (R Q S : PacketRequest m n k b)
    (hQ : V.ready R Q) (hjoins : S.retainedJoins ⊆ Q.retainedJoins) :
    V.ready R (finiteRequestUnion Q S) := by
  apply V.ready_enlarge R Q (finiteRequestUnion Q S) hQ
    (finiteRequestUnion_refines_left Q S)
  · exact Finset.union_eq_left.mpr hjoins
  · exact (finiteRequestUnion_buffers Q S).1
  · exact min_le_left _ _
  · exact le_max_left _ _

end Hilbert16.InversePackets.DatumEstimates
