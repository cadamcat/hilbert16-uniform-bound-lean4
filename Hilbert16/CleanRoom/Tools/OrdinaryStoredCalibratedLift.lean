import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SharedPowers
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.OrdinaryReplayReceipt
import Hilbert16.CleanRoom.Tools.OrdinaryStoredSharedSelection
import Hilbert16.CleanRoom.Tools.PhysicalCommonThicknessLift
import Hilbert16.CleanRoom.Tools.UnboundedVisible
/-! # The common prescribed powers for calibrated thickness requests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The constant family of a genuinely calibrated thickness has a
single prescribed profile before all comparison accuracies. In
particular its initial full independent room radius is fixed before
the requested correction of the recorded coordinates. -/
theorem calibrated_common_thickness_lift_with_ordinary_and_stores (origin : RootCertificate P A)
    (calculus : Packages.FormulaPacketClosure origin.prepared) {X I Y J D : Endpoint origin.prepared}
    {C : Segment Y J D} {r : ℕ} {L : Layout C 0 r} (R : LiftRequest X I L)
    (fixed : PrefixData J) (order : ℕ)
    (regular : L.Regular) (controlled : L.Controlled fixed R.centerClockWidth (max order 2+1) none)
    (calibrated : R.Calibrated) :
    ∃ (profile : PrefixData I) (N trial : ℕ → ℕ),
      ∀ accuracy ordinaryAccuracy : ℕ, Reached origin.prepared fun E =>
        ∃ (V : Segment X I E) (M : Layout V 0 r),
          R.keeps M ∧ (∀ j c, V.changes[j]? = some c → V.validChange j c) ∧
          R.Comparisons V R.ambientReferenceWidth N trial order accuracy ∧
          R.Tubes V R.ambientReferenceWidth N trial order accuracy ∧
          R.argumentComparisons V R.ambientReferenceWidth N order accuracy ∧
          R.lowerRecords M R.ambientReferenceWidth (N C.shape.length) (trial C.shape.length) accuracy ∧
          LiftRequest.moderateOutput V R.ambientReferenceWidth ∧
          PrefixInvariant V profile R.ambientReferenceWidth order ∧
          M.Bounds (R.ambientReferenceWidth ∘ I.indexAt E V.earlier) order
            (profile.powers profile.shape.length) none ∧
          R.Corrected M R.ambientReferenceWidth (fixed.powers fixed.shape.length)
            (profile.powers profile.shape.length) accuracy ∧ R.OrdinaryReplayReceipt V ordinaryAccuracy ∧ V.StoredStart ∧
          V.ReadsRoom ∧
          (X.history.chain.cutsKeepSlices → I.history.chain.cutsKeepSlices → E.history.chain.cutsKeepSlices) := by
  have fresh := no_promotion_zero_exogenous R
  have precise (t : ℕ) : R.CalibratedAt t := by
    unfold LiftRequest.CalibratedAt
    cases R.mode with
    | thickness => trivial
    | promotion _ _ _ ξ => exact Fin.elim0 ξ
  obtain ⟨profile,run⟩ := LiftRequest.shared_selection_with_ordinary_and_stores
    (R := fun _ : ℕ => R) (fixed := fixed) (order := order) calculus fresh
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨regular,controlled⟩)
  refine ⟨profile,fun _ => R.commonRadius fixed,fun _ => R.commonRadius fixed,?_⟩
  intro accuracy ordinaryAccuracy
  obtain ⟨_,_,_,_,_,_,_,_,_,H,V,M,keeps,compare,tubes,args,valid,paid,records,invariant,bounds,correction,ordinary,saved,
    liftRoom, liftSlices⟩ :=
    run 0 accuracy ordinaryAccuracy
  apply H.endpoint.reached
  exact ⟨V,M,keeps,valid,compare,tubes,args,records,paid calibrated,invariant,bounds,
    (correction calibrated).2 accuracy le_rfl (precise (0+accuracy)),ordinary,saved,liftRoom, liftSlices⟩

#print axioms calibrated_common_thickness_lift_with_ordinary_and_stores

end Hilbert16.CleanRoom.InductionCases
