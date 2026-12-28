import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RegularCurveGeometry
/-! # Exact coordinate comparison of the two physical regular inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

theorem SectionOf.read_inclusion (sec : SectionOf X Y)
    (x : Space (Y.n+Y.k)) (j : Fin (Y.n+Y.k)) :
    X.inputAt Y sec.2.2.2.1 x (sec.inclusion j) = x j := by
  obtain ⟨_,_,_,read,_⟩ := Endpoint.restrict_inputAt sec.2.2.2.1 sec.2.2.2.2
  apply read
  rw [sec.inclusion_val]
  split <;> omega

theorem CommonInputs.position_of_section (sec : SectionOf I J)
    (proj : CommonInputs J I 1) (lower : ∀ i, (proj.ordinary i).val = i.val)
    (j : Fin (J.n+J.k)) : proj.position j = sec.inclusion j := by
  induction j using Fin.addCases with
  | left j =>
    simp only [CommonInputs.position,SectionOf.inclusion,Fin.addCases_left]
    exact congrArg (Fin.castAdd I.k) (Fin.ext (by simp [lower]))
  | right j =>
    simp only [CommonInputs.position,SectionOf.inclusion,Fin.addCases_right]

/-- Under the actual paired section embeddings, every nontransverse
coordinate of the physical regular inputs has error at most the
whole lower input comparison. This uses the same free coordinates
and works before imposing corrected physical anchors. -/
theorem LiftRequest.physical_other_distance (R : LiftRequest X I L)
    (proj : CommonInputs J I 1) (lower : ∀ i, (proj.ordinary i).val = i.val)
    (prior : U.Earlier X) (z : Fin U.n)
    (retained : ∀ i : Fin (U.n+U.k), i ≠ Fin.castAdd U.k z →
      ∃ j : Fin (X.n+X.k), j ≠ R.center.transverseIndex ∧ ∀ x, U.inputAt X prior x i = x j)
    (x : Space (I.n+I.k)) (y : Space (J.n+J.k))
    (i : Fin (U.n+U.k)) (hi : i ≠ Fin.castAdd U.k z) :
    dist (U.inputAt X prior (R.retention.project x) i)
      (U.inputAt X prior (X.inputAt Y R.center.2.2.2.1 (C.retention.project y)) i)
      ≤ dist (proj.project x) y := by
  obtain ⟨j,hj,read⟩ := retained i hi
  obtain ⟨l,rfl⟩ := (R.center.cases_index j).resolve_left hj
  rw [read,read,R.center.read_inclusion,Retention.project_eq,Retention.project_eq]
  change dist (x (R.retention.position (R.center.inclusion l))) (y (C.retention.position l)) ≤ _
  rw [R.position_section]
  have e := proj.position_of_section R.augmented lower (C.retention.position l)
  change proj.position (C.retention.position l) = R.ambientSlot (C.retention.position l) at e
  rw [← e,← proj.project_position x (C.retention.position l)]
  exact dist_le_pi_dist _ _ _

#print axioms SectionOf.read_inclusion
#print axioms CommonInputs.position_of_section
#print axioms LiftRequest.physical_other_distance

end Hilbert16.CleanRoom
