import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FloorEmbedding
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.MatchedStart
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SectionScale
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The retained input at a tested extension of the root

Projection from the computed field reads the old scalar and all
the retained scales. The bounded additions are passive before any
substitution in the old ordinary coordinates.
Source: `04-calculus.tex:1107–1125`, `05-elimination.tex:35–48,593–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {pos : P.Positive}
  {record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)}

abbrev atRoot (source : RootCertificate P A) (pos : P.Positive)
    (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) :=
  (StageHistory.start (Origin.initial (source := source) pos record)).endpoint

variable (R : FloorPlan (atRoot source pos record))
  (ok : (Refinement.retest source R.extension R.free).isSome)

variable (rows : Rows R.extension (fun _ _ => True))

abbrev origin :=
  Origin.expanded (source := source) pos R.extension R.free
    ⟨R.preserves,R.ordinary,R.retained,R.centered,rows⟩ ok

abbrev initial := (StageHistory.start (R.origin ok rows)).endpoint

def rootRetention : Retention (atRoot source pos record) (R.initial ok rows) where
  node := R.extension.oldNode
  free := R.free
  ordinary := R.extension.retainedOrdinary
  slot := (OrderIso.refl _).toOrderEmbedding
  zero := rfl
  base := R.retained_limit
  original _ := rfl
  oldFree _ := rfl
  freeNode := R.preserves
  dependent := R.extension.old_dependent
  coefficients := R.extension.old_coefficient
  unused := R.extension.no_new_old_terms

theorem on_product {U : Type} {K : PacketCore U F n b} (D : PacketRegimeWitness K) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
      ∀ x, dist (packetOrdinaryInput (n := n) (k := k) x) b < r →
        dist (packetFreeInput (n := n) (k := k) x)
          (packetFreeInput (D.point a)) < ε → x ∈ K.realDomain := by
  obtain ⟨r, hr, ord⟩ := Metric.mem_nhds_iff.mp
    (K.ordinaryDomain_open.mem_nhds K.ordinary_contains)
  refine ⟨r, hr, Eventually.of_forall fun a => ?_⟩
  obtain ⟨ε, hε, free⟩ := Metric.mem_nhds_iff.mp
    (K.freeDomain_open.mem_nhds ((K.real_domain_product _).mp (D.admissible a)).2)
  exact ⟨ε,hε,fun x h₁ h₂ =>
    (K.real_domain_product x).mpr ⟨ord (mem_ball.mpr h₁), free (mem_ball.mpr h₂)⟩⟩

set_option maxHeartbeats 1400000 in
theorem starts_same :
    (R.rootRetention ok rows).SameStage (Refinement.clock source R.extension R.free ok) := by
  have test := Refinement.tested source R.extension R.free ok
  have scalar := test.2.2.1
  have array := test.2.2.2.1.1
  refine ⟨Refinement.clock_strict _ _ _ _, Eventually.of_forall (Refinement.hit _ _ _ _),
    Eventually.of_forall (fun _ => rfl), ?_, fun _ => array⟩
  let D := Refinement.anchors source R.extension R.free ok
  obtain ⟨r, hr, covered⟩ := on_product D
  refine ⟨r, hr, ?_⟩
  filter_upwards [covered] with a ha
  obtain ⟨ε, pe, inside⟩ := ha
  refine ⟨ε, pe, fun x ord free => ?_⟩
  have hx := inside x ord free
  obtain ⟨prior,_,actual,scale⟩ := scalar x hx
  refine ⟨hx, prior, rfl, fun i => ?_, fun _ => ?_⟩
  · exact (congrFun (RealPacketField.scale_eq_real (Refinement.field source R.extension R.free ok) x hx) (R.extension.oldNode i)).trans (scale i).1
  · exact (congrArg Complex.re actual).trans (Complex.ofReal_re _)

#print axioms on_product
#print axioms starts_same

end Hilbert16.CleanRoom.FloorPlan
