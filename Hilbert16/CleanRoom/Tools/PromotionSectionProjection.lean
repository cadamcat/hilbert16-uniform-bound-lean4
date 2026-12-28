import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.ComparedTangent
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.TrackedRegime
/-! # The retained coordinates of an ordinary center test

The projection to the original physical chart commutes with the
zero section of the augmented chart. The ordinary input precision
therefore bounds the discrepancy of all retained lower arguments;
the prescribed physical transverse coordinate is read exactly.
Source: `05-elimination.tex:233–245,439–493,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r}

namespace SectionOf

variable (h : SectionOf X Y)

/-- The selected section inclusion is a literal coordinate read. -/
theorem input_inclusion (x : Space (Y.n+Y.k)) (j : Fin (Y.n+Y.k)) :
    X.inputAt Y h.2.2.2.1 x (h.inclusion j) = x j := by
  obtain ⟨_,_,_,read,_⟩ := Endpoint.restrict_inputAt h.2.2.2.1 h.2.2.2.2
  apply read
  rw [h.inclusion_val]
  split <;> omega

/-- The one inserted transverse coordinate of a section is zero. -/
theorem input_transverse (x : Space (Y.n+Y.k)) :
    X.inputAt Y h.2.2.2.1 x h.transverseIndex = 0 := by
  obtain ⟨_,_,_,_,zero⟩ := Endpoint.restrict_inputAt h.2.2.2.1 h.2.2.2.2
  exact zero _ _ rfl

end SectionOf

namespace Retention

/-- Coordinate projection cannot increase the maximum distance. -/
theorem project_dist (p : Retention X I) (x y : Space (I.n+I.k)) :
    dist (p.project x) (p.project y) ≤ dist x y := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  rw [p.project_eq]
  simp only [coordinateSelector_apply]
  exact dist_le_pi_dist x y _

/-- Tracked inputs of an enlarged chart project to tracked inputs
of its retained chart on the actual retested reference clock. -/
theorem Starts.project_tracks {p : Retention X I} {s : ℕ → ℕ} (start : p.Starts s)
    {x : ℕ → Space (I.n+I.k)} {t : ℕ → ℕ} (tr : Tracks I.anchors.point I.b x t) :
    Tracks X.anchors.point X.b (p.project ∘ x) (s ∘ t) := by
  have strict : StrictMono s := by
    rcases start with ⟨_,_,eq⟩ | ⟨h,_⟩
    · rw [eq]
      exact strictMono_id
    · exact h.1.1
  refine ⟨strict.tendsto_atTop.comp tr.1,?_,?_⟩
  · apply tendsto_pi_nhds.mpr
    intro j
    have h := tendsto_pi_nhds.mp tr.2.1 (p.ordinary j)
    change Tendsto (fun i => x i (Fin.castAdd I.k (p.ordinary j))) atTop (𝓝 (I.b (p.ordinary j))) at h
    rw [p.base] at h
    simpa only [Function.comp_apply,p.project_eq,coordinateSelector_apply,Retention.position,Fin.addCases_left] using h
  · intro ε hε
    filter_upwards [tr.2.2 ε hε,tr.1.eventually start.project_anchors] with a ha hp j
    have eq := congrFun hp (Fin.natAdd X.n j)
    simp only [p.project_eq,coordinateSelector_apply,Retention.position,Fin.addCases_right] at eq
    simp only [Function.comp_apply,p.project_eq,coordinateSelector_apply,Retention.position,Fin.addCases_right]
    rw [← eq]
    exact ha (p.free j)

end Retention

namespace LiftRequest

variable (R : LiftRequest X I L)

/-- The two actual zero sections commute with the retained
independent-variable projection. -/
theorem project_zero_section (x : Space (J.n+J.k)) :
    R.retention.project (I.inputAt J R.augmented.2.2.2.1 x) =
      X.inputAt Y R.center.2.2.2.1 (C.retention.project x) := by
  funext j
  rcases R.center.cases_index j with rfl | ⟨i,rfl⟩
  · rw [R.retention.project_eq,coordinateSelector_apply,R.position_transverse,
      R.augmented.input_transverse,R.center.input_transverse]
  · rw [R.retention.project_eq,coordinateSelector_apply,R.position_section,
      R.center.input_inclusion,C.retention.project_eq,coordinateSelector_apply]
    exact R.augmented.input_inclusion _ _

/-- Off the transverse position there is no loss in the ordinary
input comparison on the original physical chart. -/
theorem retained_ordinary_error {proj : CommonInputs J I 1}
    (lower : ∀ i, (proj.ordinary i).val = i.val)
    (x : Space (I.n+I.k)) (y : Space (J.n+J.k))
    (j : Fin (X.n+X.k)) (off : j ≠ R.center.transverseIndex) :
    dist (R.retention.project x j) (X.inputAt Y R.center.2.2.2.1 (C.retention.project y) j) ≤
      dist (proj.project x) y := by
  rcases R.center.cases_index j with eq | ⟨i,rfl⟩
  · exact (off eq).elim
  rw [R.retention.project_eq,coordinateSelector_apply,R.position_section,
    R.center.input_inclusion,C.retention.project_eq,coordinateSelector_apply,
    ← R.project_ambientSlot lower x (C.retention.position i)]
  exact dist_le_pi_dist (proj.project x) y _

/-- The transverse coordinate is the actual promoted input on the
original physical chart. -/
theorem project_transverse (x : Space (I.n+I.k)) :
    R.retention.project x R.center.transverseIndex = x R.augmented.transverseIndex := by
  rw [R.retention.project_eq,coordinateSelector_apply,R.position_transverse]

end LiftRequest

#print axioms SectionOf.input_inclusion
#print axioms SectionOf.input_transverse
#print axioms Retention.project_dist
#print axioms Retention.Starts.project_tracks
#print axioms LiftRequest.project_zero_section
#print axioms LiftRequest.retained_ordinary_error
#print axioms LiftRequest.project_transverse

end Hilbert16.CleanRoom
