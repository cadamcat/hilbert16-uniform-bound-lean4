import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FrozenSegment
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The frozen points of a segment as a frozen slice, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:96–98,495–506`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} (C : Segment X I E)

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem frozen_eq_frozenSlice_sel (W : Endpoint source)
    (hW : ∀ j, (C.retention.free (fr j)).val < W.k) (a : ℕ) :
    C.frozenSel fr W a = frozenSlice (fun j => (⟨(C.retention.free (fr j)).val, hW j⟩ : Fin W.k))
      W.anchors.point a := by
  ext x
  simp only [frozenSel, frozenSlice, Set.mem_setOf_eq]
  constructor
  · intro hx j
    have e := congrFun hx (Fin.natAdd W.n ⟨(C.retention.free (fr j)).val, hW j⟩)
    simp only [freezeSel] at e
    split_ifs at e with h
    · exact e.symm
    · exact absurd ⟨j, rfl⟩ h
  · intro hx
    funext i
    simp only [freezeSel]
    split_ifs with h
    · obtain ⟨j, hj⟩ := h
      have hi : i = Fin.natAdd W.n ⟨(C.retention.free (fr j)).val, hW j⟩ := Fin.ext hj
      subst hi
      exact (hx j).symm
    · rfl

end Hilbert16.CleanRoom.Segment

#print axioms Hilbert16.CleanRoom.Segment.frozen_eq_frozenSlice_sel
