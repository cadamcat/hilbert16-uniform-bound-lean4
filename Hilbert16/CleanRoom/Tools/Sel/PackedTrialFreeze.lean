import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PackedTrialFreeze
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Tools.TaylorSliceSel
import Hilbert16.CleanRoom.TrialBlock
/-! # Trial equations with the original free inputs fixed, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Set Metric

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E U W : Endpoint source} {l l' q extra d d' : ℕ} (C : Segment X I E)

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem freeze_affine_sel (W : Endpoint source) (a : ℕ) (x : Space (W.n + W.k)) :
    C.freezeSel fr W a x = C.freezeSel fr W a 0 + C.freezeLinearSel fr W x := by
  classical
  funext i
  by_cases fixed : ∃ j, i.val = W.n + (C.retention.free (fr j)).val
  · simp [freezeSel, freezeLinearSel, fixed]
  · simp [freezeSel, freezeLinearSel, fixed]

theorem freeze_anchor_sel (W : Endpoint source) (a : ℕ) :
    C.freezeSel fr W a (W.anchors.point a) = W.anchors.point a := by
  classical
  funext i
  simp [freezeSel]

/-- Fixing the original free inputs leaves every unknown of a regular system
independent. Source lines `05-elimination.tex:96–98,319–332,495–506,528–564`. -/

theorem freeze_trialPoint_sel (h : W.n = l' + q) (a : ℕ) (x : Space (W.n + W.k)) (v : Space q) :
    C.freezeSel fr W a (W.trialPoint h x v) = W.trialPoint h (C.freezeSel fr W a x) v := by
  classical
  funext i
  by_cases unknown : l' ≤ i.val ∧ i.val < l' + q
  · have notFree : ¬ ∃ j, i.val = W.n + (C.retention.free (fr j)).val := by
      rintro ⟨j, hj⟩
      omega
    simp only [freezeSel, Endpoint.trialPoint, dite_eq_left unknown, ite_eq_right notFree]
  · simp only [freezeSel, Endpoint.trialPoint, dite_eq_right unknown]

end Hilbert16.CleanRoom.Segment

namespace Hilbert16.CleanRoom.StageHistory

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T Tag : Type} {m k n M K l q d : ℕ} {F : FlagSignature m k} {b : Space n}
  {G : FlagSignature M K} {c : Space l} {u : Space q}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag G (l + q) (Fin.append c u)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

end Hilbert16.CleanRoom.StageHistory

#print axioms Hilbert16.CleanRoom.Segment.freeze_affine_sel
#print axioms Hilbert16.CleanRoom.Segment.freeze_anchor_sel
#print axioms Hilbert16.CleanRoom.Segment.freeze_trialPoint_sel
