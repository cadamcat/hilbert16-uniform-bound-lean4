import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RecordedGerms
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootInsertion
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TestedPrimitive
import Hilbert16.CleanRoom.Tools.CompletedReferenceSaturation
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! # A fresh primitive at the completed references -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I E : Endpoint source} {positive : P.Positive}
  {record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At the original primitive, the numerical saturation of the
completed reference has a fresh matched start whenever its added
rows are eligible. The actual primitive test supplies exactly the
completed reference coordinates on its selected tail. No additional
instruction is appended to the primitive. -/
theorem completed_primitive_start (B : Segment (FloorPlan.atRoot source positive record) I E) (hits : B.Hits)
    {t : ℕ → ℕ} (ht : StrictMono t) (W : PacketRegimeWitness I.field.core)
    (points : W.point = B.atStart ∘ E.anchors.point ∘ t)
    (eligible : FloorPlan.eligible (B.completedSaturation hits ht W points) B.retention.free)
    (ν : Space I.m) (strict : 0 < exponentOfCoordinates I.m ν) (recorded : RecordedRetests source) :
    ∃ (J : Endpoint source) (p : Retention (FloorPlan.atRoot source positive record) J) (v : ℕ → ℕ),
      StrictMono v ∧ p.Primitive (B.index ∘ t ∘ v) ∧ p.LiteralStart (B.index ∘ t ∘ v) ∧
      J.path = [] ∧ HEq p.node B.retention.node ∧ HEq p.free B.retention.free ∧
      HEq p.ordinary B.retention.ordinary ∧ HEq J.anchors.point (W.point ∘ v) ∧
      J.index = B.index ∘ t ∘ v := by
  let X := FloorPlan.atRoot source positive record
  let S := B.completedSaturation hits ht W points
  let R : FloorPlan X :=
    { extension := S
      free := B.retention.free
      preserves := eligible.1
      ordinary := eligible.2.1
      retained := eligible.2.2.1
      centered := eligible.2.2.2.1
      exponent := ν
      strict := strict
      remainder := none }
  have ok : (Refinement.retest source R.extension R.free).isSome :=
    Refinement.retest_of_eligible source R.extension R.free recorded positive eligible
  let J := R.initial ok eligible.2.2.2.2
  let p := R.rootRetention ok eligible.2.2.2.2
  let v (a : ℕ) := a + R.firstIndex ok
  have hv : StrictMono v := fun _ _ h => Nat.add_lt_add_right h _
  have primitive : p.Primitive (B.index ∘ t ∘ v) := R.tested_primitive ok eligible.2.2.2.2
  have stage := primitive.2.2.2.1
  have pass := primitive.2.2.1
  have chron : p.chronological (B.index ∘ t ∘ v) := by
    refine ⟨stage,pass,0,by omega,fun h => (by omega : False).elim,?_⟩
    change List.Forall₂ _ [] []
    exact .nil
  have start : p.LiteralStart (B.index ∘ t ∘ v) := by
    refine Or.inr ⟨chron,stage.formulas,stage.leading,?_⟩
    exact ⟨p,_,primitive,HEq.rfl,HEq.rfl,pass,rfl⟩
  have pointRead (a : ℕ) : Refinement.point R.extension a = W.point a := by
    change Fin.append (fun j => W.point a (Fin.castAdd I.k j))
      (fun j => W.flag.scale a (I.F.freeNode j)) = W.point a
    rw [← packetFlagProjection_append]
    exact packetFlagProjection_anchor I.field.core W a
  have eq : HEq J.anchors.point (W.point ∘ v) := by
    apply heq_of_eq
    funext a
    exact (R.first_point ok eligible.2.2.2.2 a).trans (pointRead (v a))
  exact ⟨J,p,v,hv,primitive,start,rfl,HEq.rfl,HEq.rfl,HEq.rfl,eq,rfl⟩

#print axioms completed_primitive_start

end Hilbert16.CleanRoom.Segment
