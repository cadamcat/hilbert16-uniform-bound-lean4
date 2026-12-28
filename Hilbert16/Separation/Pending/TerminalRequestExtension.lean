import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.TerminalRequest
/-!
# The terminal request extends the parent's request

It adds domain uses and transitions, raises the Taylor order, and
shrinks the ordinary room; joins, parameters and normalizations are unchanged.
Source: 03-separation.tex:91–112.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

theorem terminalRequest_extension {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (room : OrdinaryRoom n b) (hsmaller : room.smaller ⊆ G.request.ordinary.smaller)
    (hlarger : room.larger ⊆ G.request.ordinary.larger) :
    LaterRequestExtension G.request (terminalRequest G a room) := by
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
    simp only [terminalRequest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with old | rfl | rfl
    · exact old
    · exact (lt_irrefl p (G.no_later_joins p hj)).elim
    · exact (lt_irrefl p (G.no_later_joins p hj)).elim

end Hilbert16.Separation

