import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftOpenSelect
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.HitControl
import Hilbert16.CleanRoom.Tools.PhysicalLiftCalibration
/-! # The whole ambient displacement of a corrected thickness hit -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m k n r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E Y J D : Endpoint source} {C : Segment Y J D} {V : Segment X I E} {L : Layout C 0 r}
  {R : LiftRequest X I L} {M : Layout V 0 r} {ρ : ℕ → ℝ} {old new : Powers} {accuracy : ℕ}

/-- The measured records and the exact physical hits control every
coordinate of the augmented start. The displacement fixes all the
original inputs and is power-small in all added inputs. -/
theorem Corrected.ambient_displacement (correction : R.Corrected M ρ old new accuracy)
    (chron : R.Chronological V) (kept : J.AnchorsKept D C.earlier)
    (positive : ∀ᶠ a in atTop, 0 < V.hitScale ρ a) :
    ∃ (time : ℕ → ℕ) (K : ℝ), StrictMono time ∧ 0 < K ∧
      (∀ a, I.indexAt E V.earlier a = R.referenceIndex (time a)) ∧
      ∀ᶠ a in atTop,
        R.ambientHit (time a) = I.anchors.point (I.indexAt E V.earlier a) ∧
        V.retention.project (R.ambientHit (time a)) = V.input (E.anchors.point a) ∧
        dist (R.ambientHit (time a)) (V.atStart (E.anchors.point a)) ≤ K * V.hitScale ρ a ^ accuracy := by
  obtain ⟨time,keep,K,hK,record⟩ := correction.records
  obtain ⟨_,_,_,_,strict,_,_,_,_,_,clock⟩ := keep
  have cofinal := strict.tendsto_atTop
  have ambient := cofinal.eventually (R.ambientHit_of_kept kept)
  have exactPhysical := (R.referenceIndex_strictMono.comp strict).tendsto_atTop.eventually R.starts.project_anchors
  refine ⟨time,K,strict,hK,clock,?_⟩
  filter_upwards [ambient,exactPhysical,record,positive] with a ha hp hr pos
  rw [← clock] at ha
  simp only [Function.comp_apply] at hp
  have project : V.retention.project (R.ambientHit (time a)) = V.input (E.anchors.point a) := by
    rw [chron.1,ha,clock,hp,correction.1.1.exact_hit a]
    change X.anchors.point (R.clock (R.referenceIndex (time a))) = X.anchors.point (V.index a)
    rw [Segment.index,chron.2.1,clock]
  refine ⟨ha,project,?_⟩
  rw [dist_comm,dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  by_cases old : j ∈ range V.retention.position
  · obtain ⟨i,rfl⟩ := old
    have read := congrFun project i
    change V.retention.project (R.ambientHit (time a)) i = V.retention.project (V.atStart (E.anchors.point a)) i at read
    rw [V.retention.project_eq] at read
    change R.ambientHit (time a) (V.retention.position i) = V.atStart (E.anchors.point a) (V.retention.position i) at read
    rw [Pi.sub_apply,read,sub_self,norm_zero]
    positivity
  · rcases (M.added j).mpr old with ⟨i,rfl⟩ | ⟨i,_⟩
    · exact (norm_le_pi_norm _ i).trans hr
    · exact Fin.elim0 i

#print axioms Corrected.ambient_displacement

end Hilbert16.CleanRoom.LiftRequest
