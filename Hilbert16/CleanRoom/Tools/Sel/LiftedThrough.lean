import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.ComparedReadings
import Hilbert16.CleanRoom.CorrectedInputs
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.HistoryKeepsSlices
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.LiftOpeningTracking
import Hilbert16.CleanRoom.Tools.Sel.NonstructuralStep
import Hilbert16.CleanRoom.Tools.Sel.OpeningReadings
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PairedPrefix
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.PromotionReadings
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SelectedComparison
import Hilbert16.CleanRoom.Tools.Sel.TrialCompare
import Hilbert16.CleanRoom.Tools.Sel.TrialGeometry
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The transverse equation along a chronological comparison, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:233–245,254–269,319–332,345–400,425–435`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r order accuracy budget pw cnt t : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {ρ : ℕ → ℝ} {time : ℕ → ℕ} {dim : I.k = O.k}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

def liftedThroughSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (V : Segment X I E) (dim : I.k = O.k)
    (time : ℕ → ℕ) (ρ : ℕ → ℝ) (pw order accuracy t : ℕ) : Prop :=
  V.InitialReadings ∧ V.StoredStart ∧
  (∀ i c, V.changes[i]? = some c → V.validChange i c) ∧
  R.orderedThrough V t ∧ R.pairedThroughSel fr V O ρ pw order accuracy t ∧
  I.Earlier O ∧ O.Earlier E ∧
  O.StableThrough E (fun j => Fin.cast dim (R.retention.free (fr j))) (V.hitScale ρ) pw ∧
  R.openingEquation V.earlier time ∧ V.ReadsRoom ∧ E.history.chain.cutsKeepSlices

theorem liftedThroughSel.skip (prev : R.liftedThroughSel fr V dim time ρ pw order accuracy t)
    {c : Change J.m J.k} (hc : C.changes[t]? = some c) (inactive : c.shape = none) :
    R.liftedThroughSel fr V dim time ρ pw order accuracy (t + 1) := by
  obtain ⟨reads, stored, valid, ordered, paired, rest⟩ := prev
  exact ⟨reads, stored, valid, ordered.skip hc inactive, paired.skip hc inactive, rest⟩

theorem liftedThroughSel.extend_empty (prev : R.liftedThroughSel fr V dim time ρ pw order accuracy t)
    (S : Segment E E Z) (empty : S.shape = [])
    (plain : ∀ (i : ℕ) (c : Change E.m E.k), S.changes[i]? = some c → c.Structural)
    (kept : E.AnchorsKept Z S.earlier) (step : Z.path.length ≤ E.path.length + 1)
    (pos : ∀ᶠ i in atTop, 0 < V.hitScale ρ i)
    (fixed : R.mode.fresh = 1 → ∀ j : Fin E.n, j.val = 0 → ∃ l : Fin Z.n, l.val = j.val ∧
      ∀ x, S.atStart x (Fin.castAdd E.k j) = x (Fin.castAdd Z.k l))
    (uncut : ∀ i ∈ Z.instructions.drop E.instructions.length, i.noCut) :
    R.liftedThroughSel fr (V.extend S) dim (time ∘ E.indexAt Z S.earlier) ρ pw order accuracy t := by
  obtain ⟨reads, stored, valid, ordered, paired, init, start, stable, equation, room, slices⟩ := prev
  refine ⟨reads.extend S, stored.extend S, V.extend_valid S valid plain, ordered.append_empty S empty,
    paired.append_empty empty, init, start.trans S.earlier, ?_,
    equation.extend_kept S.earlier kept fixed, room.extend S uncut,
    S.earlier.cutsKeepSlices_uncut slices uncut⟩
  rw [Segment.hitScale, Endpoint.indexAt_trans V.earlier S.earlier]
  exact stable.extend_kept kept step pos

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.liftedThroughSel.skip
#print axioms Hilbert16.CleanRoom.LiftRequest.liftedThroughSel.extend_empty
