import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedSection
import Hilbert16.CleanRoom.Tools.OrdinaryPhysicalProjection
/-! # The common free inputs of the two regular physical readings -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D U Q : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

/-- The two physical regular readings have exactly the same free
inputs at a common pair of independent points of the replay. -/
theorem LiftRequest.physical_free_eq (R : LiftRequest X I L)
    (proj : CommonInputs J I 1) (lower : ∀ i, (proj.ordinary i).val = i.val)
    (prior : U.Earlier X) (x : Space (I.n+I.k)) (y : Space (J.n+J.k))
    (fixed : ∀ j : Fin J.k, proj.project x (Fin.natAdd J.n j) = y (Fin.natAdd J.n j)) :
    ∀ j : Fin U.k,
      U.inputAt X prior (R.retention.project x) (Fin.natAdd U.n j) =
      U.inputAt X prior (X.inputAt Y R.center.2.2.2.1 (C.retention.project y)) (Fin.natAdd U.n j) := by
  intro j
  obtain ⟨dim,_⟩ := Endpoint.inputAt_free prior
  rw [prior.read_free dim,prior.read_free dim]
  let l := Fin.natAdd Y.n (Fin.cast R.center.2.1 (Fin.cast dim j))
  have read : R.center.inclusion l = Fin.natAdd X.n (Fin.cast dim j) := by
    simp [l,SectionOf.inclusion]
  rw [← read,R.center.read_inclusion]
  rw [R.retention.project_eq,C.retention.project_eq]
  change x (R.retention.position (R.center.inclusion l)) = y (C.retention.position l)
  rw [R.position_section]
  have e := proj.position_of_section R.augmented lower (C.retention.position l)
  change proj.position (C.retention.position l) = R.ambientSlot (C.retention.position l) at e
  rw [← e,← proj.project_position x (C.retention.position l)]
  simp only [l,Retention.position,Fin.addCases_right]
  exact fixed _

/-- In the actual two suffix maps of the replay the lower free
inputs agree before one makes any ordinary comparison. -/
theorem LiftRequest.physical_free_of_maps (R : LiftRequest X I L)
    (h : I.Earlier Q) (p : CommonInputs D Q R.mode.fresh)
    (proj : CommonInputs J I 1) (lower : ∀ i, (proj.ordinary i).val = i.val)
    (prior : U.Earlier X) (x : Space (Q.n+Q.k)) :
    ∀ j : Fin U.k,
      U.inputAt X prior (R.retention.project (I.inputAt Q h x)) (Fin.natAdd U.n j) =
      U.inputAt X prior (X.inputAt Y R.center.2.2.2.1
        (C.input (p.project x))) (Fin.natAdd U.n j) := by
  apply R.physical_free_eq proj lower prior
  intro j
  have same := proj.free.symm.trans (Endpoint.inputAt_free h).choose
  change proj.project (I.inputAt Q h x) (Fin.natAdd J.n j) =
    J.inputAt D C.earlier (p.project x) (Fin.natAdd J.n j)
  rw [projected_free h proj _ _ same,selected_free C.earlier p _ _ same]

#print axioms LiftRequest.physical_free_eq
#print axioms LiftRequest.physical_free_of_maps

end Hilbert16.CleanRoom
