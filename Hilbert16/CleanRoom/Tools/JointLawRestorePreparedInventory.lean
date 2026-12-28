import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.ImplicitTrial.OriginalRawChildTail.Loss
/-! # Restoring stored finite items before continuing a selected path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}
  {visible native demand : PacketRequest m n k b}

/-- Continue the original history with all of its stored items and the
finite demand of the visible request. The later demand still supplies
the actual numerical controls and the ordinary room.
Source: 03-separation.tex:91–112,191–205,1107–1115,1211–1218;
04-calculus.tex:34–77. -/
def restorePreparedInventory (native demand : PacketRequest m n k b) : PacketRequest m n k b := by
  classical
  exact {
    demand with
    labels := demand.labels ∪ native.labels
    domainUses := demand.domainUses ++ native.domainUses
    transitions := demand.transitions ++ native.transitions
    derivatives := demand.derivatives ∪ native.derivatives
    derivatives_sublist := demand.derivatives_sublist.union native.derivatives_sublist
    normalizations := demand.normalizations ∪ native.normalizations }

/-- Replacing the list of finite items leaves each control inherited
from the working request unchanged. -/
theorem readOverlayControl {α : Type} (controls : visible = visible.frameOverlay native)
    (read : PacketRequest m n k b → α) (same : read (visible.frameOverlay native) = read native) :
    read visible = read native :=
  (congrArg read controls).trans same

/-- The restored native path respects its earlier joins and the rule
for newly introduced normalizations. Source:
03-separation.tex:191–205,1107–1115,1211–1254;
04-calculus.tex:34–42,494–537. -/
theorem restorePreparedInventory_later (paid : visible.Refines native)
    (controls : visible = visible.frameOverlay native)
    (later : LaterRequestExtension visible demand) :
    LaterRequestExtension native (restorePreparedInventory native demand) := by
  classical
  have sameJoins : visible.retainedJoins = native.retainedJoins :=
    readOverlayControl controls PacketRequest.retainedJoins rfl
  have angles : visible.maximumJoinEpsilon = native.maximumJoinEpsilon :=
    readOverlayControl controls PacketRequest.maximumJoinEpsilon rfl
  have buffers : visible.angularBufferPowers = native.angularBufferPowers :=
    readOverlayControl controls PacketRequest.angularBufferPowers rfl
  have safe : visible.safeIntervalLength = native.safeIntervalLength :=
    readOverlayControl controls PacketRequest.safeIntervalLength rfl
  have collar : visible.collarWindowConstant = native.collarWindowConstant :=
    readOverlayControl controls PacketRequest.collarWindowConstant rfl
  have side : visible.minimumSideWeight = native.minimumSideWeight :=
    readOverlayControl controls PacketRequest.minimumSideWeight rfl
  have jets : visible.jetOrder = native.jetOrder := readOverlayControl controls PacketRequest.jetOrder rfl
  have order : visible.taylorOrder = native.taylorOrder := readOverlayControl controls PacketRequest.taylorOrder rfl
  have backstep : visible.backstep = native.backstep := readOverlayControl controls PacketRequest.backstep rfl
  have room : visible.ordinary = native.ordinary := readOverlayControl controls PacketRequest.ordinary rfl
  have domains : visible.ordinaryDomainRequirements = native.ordinaryDomainRequirements :=
    readOverlayControl controls PacketRequest.ordinaryDomainRequirements rfl
  obtain ⟨⟨_, joins, _, _, hside, epsilon, _, _, hjet, htaylor, hbackstep,
    small, large, domain⟩, precision, hbuffers, hsafe, hcollar, normalizes, exactEarlier⟩ := later
  refine ⟨⟨Finset.subset_union_right, sameJoins ▸ joins, Finset.subset_union_right,
    fun _ h => List.mem_append_right _ h, side ▸ hside, angles ▸ epsilon,
    fun _ h => List.mem_append_right _ h, Finset.subset_union_right,
    jets ▸ hjet, order ▸ htaylor, backstep ▸ hbackstep, room ▸ small, room ▸ large, domains ▸ domain⟩,
    ?_, buffers ▸ hbuffers, safe ▸ hsafe, collar ▸ hcollar, ?_, ?_⟩
  · intro j held
    exact angles ▸ precision j (sameJoins.symm ▸ held)
  · intro r hr fresh j held l hl
    rcases Finset.mem_union.mp hr with requested | prior
    · exact normalizes r requested (fun h => fresh (paid.2.2.2.2.2.2.2.1 h))
        j (sameJoins.symm ▸ held) l hl
    · exact (fresh prior).elim
  · intro t ht held
    rcases List.mem_append.mp ht with requested | prior
    · exact paid.2.2.2.2.2.2.1 t (exactEarlier t requested (sameJoins.symm ▸ held))
    · exact prior

#print axioms restorePreparedInventory_later
end Hilbert16.CleanRoom.JointGrowth
