import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.JointRelative
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RelativeOccurrenceFromRoot
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The selected references of the actual initial expressions

Each reached primitive retains the chart and expression of its
own original test. Its actual real anchors are a strict selection
of that same chart's declared references. Source:
`04-calculus.tex:1107–1137`, `11-counting.tex:881–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The selected initial expression is read on its own actual
reference clock, including when it comes from an expansion. -/
theorem Origin.expression_references {Tag : Type} {M N L : ℕ} {G : FlagSignature M L} {c : Space N}
    {X : RealPacketField Tag G N c} {B : PacketRegimeWitness X.core} (O : Origin source X B) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ q, B.point q = O.expression.1.reference (s q) := by
  cases O with
  | initial _ _ =>
    exact source.expression_references
  | expanded pos S free eligible ok =>
    let h := Refinement.rebuilt source S free ok
    exact ⟨h.choose_spec.choose,h.choose_spec.choose_spec.1,h.choose_spec.choose_spec.2.1⟩

/-- The initial expression of a history, when present, uses the
actual chart of its starting anchor witness. -/
theorem StageChain.initialExpression_references {Tag : Type} {M N L d : ℕ} {G : FlagSignature M L} {c : Space N}
    {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}
    {free : Fin k ↪o Fin L} (H : StageChain source free Y B) (ok : H.initialExpression.isSome) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ q, B.point q = (H.initialExpression.get ok).1.reference (s q) := by
  cases H
  case start O same => exact O.expression_references
  all_goals simp [StageChain.initialExpression] at ok

/-- The actual reached primitive's independent chart reference
clock is the one used by its selected occurrence tree. -/
theorem Endpoint.initialExpression_references (E : Endpoint source) (ok : E.initialExpression.isSome) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ q, E.anchors.point q = (E.initialExpression.get ok).1.reference (s q) :=
  E.history.chain.initialExpression_references ok

namespace Retention

variable {D J R : Endpoint source} (p : Retention D J) (r : Retention R D) (s : Retention R J)

/-- The commuting retained ordinary and free positions give precisely
the composition of the original root projections. -/
theorem common_root_project_comp (ord : ∀ i, p.ordinary (r.ordinary i) = s.ordinary i)
    (free : ∀ i, p.free (r.free i) = s.free i) {𝕜 : Type} (x : Fin (J.n+J.k) → 𝕜) :
    r.project (p.project x) = s.project x := by
  funext i
  induction i using Fin.addCases with
  | left i => simp only [Retention.project,Fin.append_left,ord]
  | right i => simp only [Retention.project,Fin.append_right,free]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5500000 in
/-- The two original root tests of the exact selected occurrence trees
supply the relative pair on the actual common anchor sequence. -/
theorem relativePair_of_rootPairs (node : ∀ i, p.node (r.node i) = s.node i)
    (ord : ∀ i, p.ordinary (r.ordinary i) = s.ordinary i)
    (free : ∀ i, p.free (r.free i) = s.free i)
    (eraseD : Fin (R.m+1) → D.Tag → R.Tag) (eraseJ : Fin (R.m+1) → J.Tag → R.Tag)
    (old : r.rootPair eraseD) (new : s.rootPair eraseJ) (clock : ℕ → ℕ)
    (same : p.SameStage clock) : p.relativePair := by
  obtain ⟨root,old,build₁⟩ := old
  obtain ⟨root',new,build₂⟩ := new
  let U := R.initialExpression.get root
  let V := D.initialExpression.get old
  let W := J.initialExpression.get new
  obtain ⟨u,hu,oldRef⟩ := D.initialExpression_references old
  obtain ⟨v,hv,newRef⟩ := J.initialExpression_references new
  have atRefs : ∀ᶠ a in atTop, p.project (W.1.reference (v a)) = V.1.reference (u (clock a)) := by
    filter_upwards [same.2.1] with a ha
    exact (congrArg (p.project (𝕜 := ℝ)) (newRef a)).symm.trans (ha.trans (oldRef (clock a)))
  have references : ∀ᶠ a in atTop, W.1.reference (v a) ∈ J.field.core.realDomain :=
    Eventually.of_forall fun a => newRef a ▸ J.anchors.admissible a
  have admitted : ∀ᶠ a in atTop, p.project (W.1.reference (v a)) ∈ V.1.domain := by
    filter_upwards [atRefs] with a ha
    rw [ha]
    exact ⟨V.1.reference_ordinary _,V.1.reference_free _⟩
  have near : Tendsto (fun a => dist (p.project (W.1.reference (v a))) (V.1.reference ((u ∘ clock) a))) atTop (𝓝 0) := by
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [atRefs] with a ha
    exact ((congrArg (fun x => dist x (V.1.reference (u (clock a)))) ha).trans (dist_self _)).symm
  refine ⟨old,new,u ∘ clock,v,clock,id,hu.comp same.1,hv,same.1,strictMono_id,
    fun a => oldRef (clock a),newRef,?_⟩
  exact Joint.relativeRebuild_of_rootTests V.1 W.1 r.node s.node p.node r.free s.free p.free
    r.ordinary s.ordinary p.ordinary r.project s.project p.project r.project s.project _ _
    (u ∘ clock) v node ord (p.common_root_project_comp r s ord free) (fun _ => rfl) p.freeNode (funext p.base)
    (hu.comp same.1) hv admitted near build₁ build₂ references

/-- Both starting expressions have constant real marks on their own
admitted rooms. Thus a relative pair gives the full primitive
comparison once the real and formal stage receipt has been checked. -/
theorem primitive_of_relativePair (empty : D.path = []) (empty' : J.path = [])
    (passive : p.Passive) (clock : ℕ → ℕ) (same : p.SameStage clock) (pair : p.relativePair) : p.Primitive clock := by
  obtain ⟨old,new,rest⟩ := pair
  let U := D.initialExpression.get old
  let V := J.initialExpression.get new
  let erase : Fin (D.m+1) → J.Tag → D.Tag := fun _ _ => D.field.core.realLift (D.anchors.point 0)
  have mark (x : Space (D.n+D.k)) (hx : x ∈ D.field.core.realDomain) :
      D.field.core.realLift x = D.field.core.realLift (D.anchors.point 0) := by
    exact eq_of_heq ((U.2.property.1.2.choose_spec.choose_spec.2.2 x hx).trans
      (U.2.property.1.2.choose_spec.choose_spec.2.2 _ (D.anchors.admissible 0)).symm)
  exact ⟨empty,empty',passive,same,erase,fun x _ hx => (mark _ hx).symm,Or.inr ⟨old,new,rest⟩⟩

#print axioms relativePair_of_rootPairs
#print axioms primitive_of_relativePair

end Retention

#print axioms Origin.expression_references
#print axioms Endpoint.initialExpression_references
end Hilbert16.CleanRoom
