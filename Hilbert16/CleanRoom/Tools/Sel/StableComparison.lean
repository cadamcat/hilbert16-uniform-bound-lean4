import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PowerMovePrefix
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StableComparison
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StableSlice
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.FrozenSegment
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SelectedComparison
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Tools.TaylorSliceSel
/-! # Independent tests at corrected points, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:319–332,383–400,425–435,528–573`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Metric

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k d pw order accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I O W W' E : Endpoint source}
  (V : Segment X I E) {ρ : ℕ → ℝ}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem stable_hit_sel (hk : I.k = O.k)
    (stable : O.StableThrough E (fun j => Fin.cast hk (V.retention.free (fr j))) (V.hitScale ρ) pw)
    (start : O.Earlier W) (tail : W.Earlier E) :
    PowerMove (W.anchors.point ∘ W.indexAt E tail) (V.hitAt W tail) (V.hitScale ρ) pw ∧
    ∀ᶠ i in atTop, V.hitAt W tail i ∈ V.frozenSel fr W (W.indexAt E tail i) := by
  obtain ⟨dim, _⟩ := Endpoint.inputAt_free start
  have move := stable start tail dim
  refine ⟨move.1, ?_⟩
  have fits (j : Fin kF) : (V.retention.free (fr j)).val < W.k := (Fin.cast (hk.trans dim) (V.retention.free (fr j))).isLt
  filter_upwards [move.2] with i hi
  rw [V.frozen_eq_frozenSlice_sel W fits]
  exact hi

theorem stable_box_sel (hk : I.k = O.k)
    (stable : O.StableThrough E (fun j => Fin.cast hk (V.retention.free (fr j))) (V.hitScale ρ) pw)
    (start : O.Earlier W) (tail : W.Earlier E) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in atTop, V.boxAtSel fr W (V.hitAt W tail i) (c / 2 * V.hitScale ρ i ^ pw) ⊆
      V.boxSel fr W (W.indexAt E tail i) (c * V.hitScale ρ i ^ pw) := by
  obtain ⟨move, fixed⟩ := V.stable_hit_sel hk stable start tail
  filter_upwards [move.balls hc, fixed] with i hi hf x hx
  refine ⟨hi hx.1, ?_⟩
  rw [← V.freezeAt_eq_sel _ hf]
  exact hx.2

end Hilbert16.CleanRoom.Segment

#print axioms Hilbert16.CleanRoom.Segment.stable_hit_sel
#print axioms Hilbert16.CleanRoom.Segment.stable_box_sel
