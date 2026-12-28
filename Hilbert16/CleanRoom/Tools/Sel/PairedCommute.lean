import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinarySteps
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.PairedCommute
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedSlots
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparePlaced
import Hilbert16.CleanRoom.Tools.Sel.EqualNew
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.GeneratorRoom
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.OrdinaryTestRoom
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SelectedComparison
import Hilbert16.CleanRoom.Tools.Sel.TrialCompare
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TransportTests
/-! # The two jet comparisons after commuting changes, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,319–332,425–435,439–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy budget pw B : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D U W U' W' : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {h : I.Earlier W} {old : J.Earlier U}
  {dim : I.k = W.k} {dim' : I.k = W'.k}
  {p : CommonInputs U W R.mode.fresh} {q : CommonInputs U' W' R.mode.fresh}
  {proj : CommonInputs J I 1} {hU : U.Earlier U'} {hW : W.Earlier W'}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem ordinaryBudget.commute_sel (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time)
    (fixed : hW.fixedFree)
    (commute_sel : ∀ z, p.project (W.inputAt W' hW z) = U.inputAt U' hU (q.project z))
    (test : R.testInputsSel fr (h.trans hW) dim' q pw)
    (prev : R.ordinaryBudget h old p proj B budget) :
    R.ordinaryBudget (h.trans hW) (old.trans hU) q proj B budget := by
  intro o a fit Z tail free j
  have units := equation.current_units calculus (hW.trans tail)
  obtain ⟨_, _, room, _⟩ := test.variation free units (B + 4)
  have read := prev o a fit Z (hW.trans tail) (fixed.trans free) j
  have eq (i) : W.inputAt W' hW ((W'.inputAt Z tail ∘ Z.anchors.point) i) =
      (W.inputAt Z (hW.trans tail) ∘ Z.anchors.point) i := by
    rw [Endpoint.inputAt_trans hW tail]
    rfl
  have hk := (Endpoint.inputAt_free hW).choose
  have pull := NearIn.along_history hW tail.tracks_anchors room units
    (Eventually.of_forall eq) (free := id) (fun j => ⟨Fin.cast hk j, rfl⟩) read
  simp only [Function.comp_def, commute_sel] at pull
  rw [Endpoint.inputAt_trans h hW, Endpoint.inputAt_trans old hU]
  exact pull

set_option maxHeartbeats 1500000 in

theorem pairedValuesSel.commute (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time)
    (fixed : hW.fixedFree) (kept : W.AnchorsKept W' hW)
    (commute_sel : ∀ z, p.project (W.inputAt W' hW z) = U.inputAt U' hU (q.project z))
    (test : R.testInputsSel fr (h.trans hW) dim' q pw)
    {u : Space (U.n + U.k) → ℝ} {v : Space (W.n + W.k) → ℝ}
    (prev : R.pairedValuesSel fr h dim p pw B budget u v) :
    R.pairedValuesSel fr (h.trans hW) dim' q pw B budget (u ∘ U.inputAt U' hU) (v ∘ W.inputAt W' hW) := by
  intro o a fit
  have estimate := prev o a fit
  constructor
  · have tend := (Endpoint.indexAt_strictMono hW).tendsto_atTop
    let x := W.anchors.point ∘ W.indexAt W' hW
    let ρ := R.ambientReferenceTransverse ∘ I.indexAt W' (h.trans hW)
    let free := fun j => Fin.cast dim (R.retention.free (fr j))
    have cmp : p.scalarEstimate x ρ pw (frozenSlice free x) o a 0 u v := by
      unfold ρ
      rw [Endpoint.indexAt_trans h hW]
      exact ⟨estimate.1.1.reindex tend, estimate.1.2.reindex tend⟩
    exact cmp.commute hU hW q commute_sel
      (Tracks.self (s := id) tendsto_id W'.anchors.ordinary_converges)
      test.2.2.2.2.1 test.2.2.2.1 kept (fun j => ⟨j, rfl⟩)
  · intro Z tail free
    have units := equation.current_units calculus (hW.trans tail)
    obtain ⟨_, _, room, _⟩ := test.variation free units (B + 4)
    have eq (i) : W.inputAt W' hW ((W'.inputAt Z tail ∘ Z.anchors.point) i) =
        (W.inputAt Z (hW.trans tail) ∘ Z.anchors.point) i := by
      rw [Endpoint.inputAt_trans hW tail]
      rfl
    have hk := (Endpoint.inputAt_free hW).choose
    exact (estimate.ordinary_scalar (fixed.trans free)).commute hU hW q commute_sel
      tail.tracks_anchors room units (Eventually.of_forall eq) (fun j => ⟨Fin.cast hk j, rfl⟩)

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.ordinaryBudget.commute_sel
#print axioms Hilbert16.CleanRoom.LiftRequest.pairedValuesSel.commute
