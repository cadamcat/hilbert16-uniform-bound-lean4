import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.DivisorProduct
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FrontComparison
import Hilbert16.CleanRoom.FrontInstruction
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.GeneratedSteps
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ProductSites
import Hilbert16.CleanRoom.ProductStart
import Hilbert16.CleanRoom.ProductStorage
import Hilbert16.CleanRoom.QuietEnd
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparePlaced
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.GeneratorRoom
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.LiftedStart
import Hilbert16.CleanRoom.Tools.Sel.LiftedStore
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.LogTransport
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.MatchedRows
import Hilbert16.CleanRoom.Tools.Sel.NonstructuralStep
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PairedPrefix
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.RightStore
import Hilbert16.CleanRoom.Tools.Sel.SelectedComparison
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.Sel.TrialCompare
import Hilbert16.CleanRoom.Tools.Sel.TrialGeometry
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.UnitCalls
import Hilbert16.Retest.PrefixSupport
/-! # The common reciprocal immediately after the opening, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:254–281,283–317,408–435,452–461`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r order accuracy budget pw cnt : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem liftedThroughSel.restart {O : Endpoint source} {dim : I.k = O.k}
    {V : Segment X I E} {time : ℕ → ℕ}
    (lift : R.liftedThroughSel fr V dim time R.ambientReferenceTransverse pw order accuracy 0)
    (pos : ∀ᶠ i in atTop, 0 < V.hitScale R.ambientReferenceTransverse i) :
    R.liftedThroughSel fr V V.sameFree time R.ambientReferenceTransverse pw order accuracy 0 := by
  obtain ⟨reads, stored, valid, ordered, _, _, _, _, equation, room, slices⟩ := lift
  exact ⟨reads, stored, valid, ordered, pairedThroughSel.start _ _ _ _ _ _ _, V.earlier, Or.inl rfl,
    Endpoint.StableThrough.refl _ pos, equation, room, slices⟩

set_option maxHeartbeats 3200000 in

theorem product_start_sel (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} (moderate : R.Moderate powers order) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (γ : Fin cnt → Space J.m) (nonneg : ∀ i, 0 ≤ exponentOfCoordinates J.m (γ i))
    (budget accuracy pw : ℕ) (large : powers.availableSource ≤ pw) (one : 1 ≤ pw) :
    Reached source fun E =>
      ∃ (V : Segment X I E) (time : ℕ → ℕ)
        (p : CommonInputs J E R.mode.fresh) (proj : CommonInputs J I 1),
        R.liftedThroughSel fr V V.sameFree time R.ambientReferenceTransverse pw order accuracy 0 ∧
        R.generated E ∧ R.startingSites V ∧ R.storedReverse V.earlier (2 * budget + 2) γ ∧
        R.storedProduct V.earlier (2 * budget + 2) γ ∧
        (∀ x, proj.project (V.atStart x) = p.project x) ∧
        R.comparedSel fr V (Or.inl rfl : J.Earlier J) C.earlier p proj time
          R.ambientReferenceTransverse pw budget γ := by
  obtain ⟨T', m', k', n', d', F', b', Y', B', H, V, time, p, proj, lift, made, quiet, stored, read, row⟩ :=
    lifted_start_projection_sel (fr := fr) calculus moderate γ nonneg budget accuracy pw large one
  have equation := lift.2.2.2.2.2.2.2.2.1
  obtain ⟨g, adm, ok, pos, can, cost, calls, seen, saved⟩ :=
    stored.store_product calculus equation (by omega)
  let W := H.absorb g adm ok pos can
  let S := H.storeSegment g adm ok pos can
  let V' := V.extend S
  let t := time ∘ H.endpoint.indexAt W.endpoint S.earlier
  let p' : CommonInputs J W.endpoint R.mode.fresh := ⟨p.ordinary, p.count, p.base, p.free⟩
  have moved : R.comparedAtSel fr V'.earlier V'.sameFree (Or.inl rfl : J.Earlier J) C.earlier
      p' proj t R.ambientReferenceTransverse pw budget γ :=
    comparedAtSel.right_store H g adm ok pos can row.interior
  have positive := row.interior.2.2.2.2.2.2.1.mono fun _ hi => hi.1
  have next := liftedThroughSel.store time H lift positive g adm ok pos can
  refine W.endpoint.reached _ ⟨V', t, p', proj, next.restart (moved.2.2.2.2.2.2.1.mono fun _ hi => hi.1),
    made.append V.earlier (H.absorb_instructions g adm ok pos can) ?_, ?_, stored.extend S.earlier,
    saved, ?_, moved.boundary row.1 row.2.1⟩
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact cost
  · exact startingSites.of_store S (g := g) rfl quiet calls seen (fun thick =>
      p.ordinaryBase row.interior.2.2.1 thick (equation.first thick row.interior.1.tendsto_atTop))
  · intro x
    rw [Segment.atStart, Endpoint.inputAt_trans V.earlier S.earlier,
      H.absorb_inputAt g adm ok pos can S.earlier]
    exact read x

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.liftedThroughSel.restart
#print axioms Hilbert16.CleanRoom.LiftRequest.product_start_sel
