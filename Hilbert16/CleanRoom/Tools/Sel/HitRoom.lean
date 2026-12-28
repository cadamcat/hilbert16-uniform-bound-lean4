import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.FrozenSegment
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Tools.TaylorSliceSel
/-! # The cut balls about transported points, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:96–98,413–435,495–506,653–673`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E Z : Endpoint source}
  (C : Segment X I E)

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem hitSlice_eq_sel (tail : Z.Earlier E) (kZ : I.k = Z.k) (a : ℕ) :
    C.hitSliceSel fr Z tail a = frozenSlice (fun j => Fin.cast kZ (C.retention.free (fr j)))
      (C.hitAt Z tail) a := by
  ext x
  simp only [hitSliceSel, frozenSlice, Set.mem_setOf_eq]
  constructor
  · intro hx j
    have e := congrFun hx (Fin.natAdd Z.n (Fin.cast kZ (C.retention.free (fr j))))
    simp only [freezeAtSel] at e
    split_ifs at e with h
    · exact e.symm
    · exact absurd ⟨j, rfl⟩ h
  · intro hx
    funext i
    simp only [freezeAtSel]
    split_ifs with h
    · obtain ⟨j, hj⟩ := h
      have hi : i = Fin.natAdd Z.n (Fin.cast kZ (C.retention.free (fr j))) := Fin.ext hj
      subst hi
      exact (hx j).symm
    · rfl

theorem freezeAt_affine_sel (Z : Endpoint source) (q x : Space (Z.n + Z.k)) :
    C.freezeAtSel fr Z q x = C.freezeAtSel fr Z q 0 + C.freezeLinearSel fr Z x := by
  classical
  funext i
  by_cases fixed : ∃ j, i.val = Z.n + (C.retention.free (fr j)).val
  · simp [freezeAtSel, freezeLinearSel, fixed]
  · simp [freezeAtSel, freezeLinearSel, fixed]

end Hilbert16.CleanRoom.Segment

#print axioms Hilbert16.CleanRoom.Segment.hitSlice_eq_sel
#print axioms Hilbert16.CleanRoom.Segment.freezeAt_affine_sel
