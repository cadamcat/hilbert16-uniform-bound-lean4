import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreezeClose
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The frozen points of a segment as a frozen slice

The points whose original free inputs are those of the anchor are the
frozen slice of the original free variables, read in the chart.
Source: `05-elimination.tex:96–98,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} (C : Segment X I E)

theorem frozen_eq_frozenSlice (W : Endpoint source)
    (hW : ∀ j, (C.retention.free j).val < W.k) (a : ℕ) :
    C.frozen W a = frozenSlice (fun j => (⟨(C.retention.free j).val, hW j⟩ : Fin W.k))
      W.anchors.point a := by
  ext x
  simp only [frozen, frozenSlice, Set.mem_setOf_eq]
  constructor
  · intro hx j
    have e := congrFun hx (Fin.natAdd W.n ⟨(C.retention.free j).val, hW j⟩)
    simp only [freeze] at e
    split_ifs at e with h
    · exact e.symm
    · exact absurd ⟨j, rfl⟩ h
  · intro hx
    funext i
    simp only [freeze]
    split_ifs with h
    · obtain ⟨j, hj⟩ := h
      have hi : i = Fin.natAdd W.n ⟨(C.retention.free j).val, hW j⟩ := Fin.ext hj
      subst hi
      exact (hx j).symm
    · rfl

#print axioms frozen_eq_frozenSlice

end Hilbert16.CleanRoom.Segment
