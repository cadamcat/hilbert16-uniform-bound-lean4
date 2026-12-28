import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedComparison
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.FrozenSegment
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Tools.TaylorSliceSel
/-! # Comparisons after selection and correction, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:241–245,383–400,425–435,495–506`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N d order accuracy pw : ℕ}

namespace Segment

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E W : Endpoint source}
  (V : Segment X I E)

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem freezeAt_eq_sel (a : ℕ) {q : Space (W.n + W.k)}
    (fixed : q ∈ V.frozenSel fr W a) : V.freezeAtSel fr W q = V.freezeSel fr W a := by
  classical
  funext x i
  have eq := congrFun (show V.freezeSel fr W a q = q from fixed) i
  unfold freezeSel at eq
  by_cases h : ∃ j, i.val = W.n + (V.retention.free (fr j)).val
  · simp only [ite_eq_left h] at eq
    simp only [freezeAtSel, freezeSel, ite_eq_left h, eq]
  · simp only [freezeAtSel, freezeSel, ite_eq_right h]

end Segment

end Hilbert16.CleanRoom

#print axioms Hilbert16.CleanRoom.Segment.freezeAt_eq_sel
