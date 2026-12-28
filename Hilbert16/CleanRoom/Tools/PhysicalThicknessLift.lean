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
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PhysicalLiftCalibration
import Hilbert16.CleanRoom.Tools.PhysicalThicknessRequest
import Hilbert16.CleanRoom.Tools.UnboundedVisible
/-! # The constant-family lift of a calibrated physical thickness -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The actual order-one thickness gives a calibrated lift of the
completed lower center on a constant family. Keep the full
independent equation and graph-tube comparisons at the requested
accuracy, as well as the exact corrected layout and its profile. -/
theorem calibrated_thickness_lift (origin : RootCertificate P A)
    (lift : Packages.EliminationLift origin) {X I Y J D : Endpoint origin.prepared}
    {C : Segment Y J D} {r : ℕ} {L : Layout C 0 r} (R : LiftRequest X I L)
    (powers : Powers) (order accuracy : ℕ)
    (moderate : R.Moderate powers order) (calibrated : R.Calibrated) :
    Reached origin.prepared fun E =>
      ∃ (V : Segment X I E) (M : Layout V 0 r) (N trial : ℕ → ℕ),
        R.keeps M ∧ (∀ j c, V.changes[j]? = some c → V.validChange j c) ∧
        R.Comparisons V R.ambientReferenceTransverse N trial order accuracy ∧
        R.Tubes V R.ambientReferenceTransverse N trial order accuracy ∧
        R.argumentComparisons V R.ambientReferenceTransverse N order accuracy ∧
        R.lowerRecords M R.ambientReferenceTransverse (N C.shape.length) (trial C.shape.length) accuracy ∧
        LiftRequest.moderateOutput V R.ambientReferenceTransverse ∧
        ∃ profile : PrefixData I,
          PrefixInvariant V profile R.ambientReferenceTransverse order ∧
          M.Bounds (R.ambientReferenceTransverse ∘ I.indexAt E V.earlier) order
            (profile.powers profile.shape.length) none ∧
          R.Corrected M R.ambientReferenceTransverse powers
            (profile.powers profile.shape.length) accuracy := by
  have fresh := no_promotion_zero_exogenous R
  have promoted : R.mode.promoted = 0 := by
    cases R.mode with
    | thickness => rfl
    | promotion _ _ _ ξ => exact Fin.elim0 ξ
  have precise (t : ℕ) : R.CalibratedAt t := by
    unfold LiftRequest.CalibratedAt
    cases R.mode with
    | thickness => trivial
    | promotion _ _ _ ξ => exact Fin.elim0 ξ
  obtain ⟨threshold,run⟩ := lift order powers
  obtain ⟨N,trial,result⟩ := run (fun _ => D) (fun _ => C) (fun _ => L) (fun _ => R)
    (fun _ => rfl) (fun _ => rfl) (fun _ => moderate) threshold accuracy
  obtain ⟨TagE,mE,kE,nE,dE,FE,bE,YE,BE,HE,V,e',r',M,keeps,compare,tubes,args,valid,paid,records,cond⟩ := result
  have dims := keeps.choose_spec
  have ez : e' = 0 := by
    have eq := dims.1
    rw [promoted] at eq
    omega
  have rz : r' = r := by
    have eq := dims.2.1
    rw [promoted,add_zero] at eq
    exact eq
  subst e'
  subst r'
  obtain ⟨profile,invariant,bound,correction⟩ := cond (Or.inl fresh)
  apply HE.endpoint.reached
  exact ⟨V,M,N,trial,keeps,valid,compare,tubes,args,records,paid calibrated,profile,invariant,bound,
    (correction calibrated).2 accuracy le_rfl (precise (threshold+accuracy))⟩

#print axioms calibrated_thickness_lift

end Hilbert16.CleanRoom.InductionCases
