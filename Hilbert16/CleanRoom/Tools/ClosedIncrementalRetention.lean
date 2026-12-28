import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.ClosedIncrementalScales
import Hilbert16.CleanRoom.Tools.ClosedLiftParent
import Hilbert16.CleanRoom.Tools.ClosedLocalFibers
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.MemberSectionParents
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionIncrementalPhysicalRetention
import Hilbert16.CleanRoom.Tools.PromotionPassiveFiberReanchor
import Hilbert16.CleanRoom.Tools.PromotionPassiveFibers
import Hilbert16.CleanRoom.Tools.PromotionPhysicalLowerPlan
import Hilbert16.CleanRoom.Tools.PromotionPhysicalMemberReplay
import Hilbert16.CleanRoom.Tools.PromotionRetainedCalculated
import Hilbert16.CleanRoom.Tools.PromotionSectionParentUnique
import Hilbert16.CleanRoom.Tools.RealizationSelectTail
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The incremental retained flag of the selected physical member over a closed start

The new residual was selected relative to the already active physical
reference. When the realization of the plan is a strict closed start without
quiet stores, whose first charts are compared primitively and whose chart ends
with selections after its last restriction whenever the planned chart does, the
strict closed comparison of the parents before the zero sections retains the
full flag. The reanchored fields keep the same node, free and ordinary
placements and the local fiber condition.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:138–155,383–401,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The local fiber condition of a strict closed start without quiet stores
whose first charts, read through equal first charts, are compared primitively. -/
theorem Retention.Closed.localFibers_of_first {X D X₀ D₀ : Endpoint source} {p : Retention X D}
    {s : ℕ → ℕ} (closed : p.Closed s) (quiet : p.NoQuietStores) (count : X.d = D.d)
    (hX : X.first = X₀) (hD : D.first = D₀) {g : Retention X₀ D₀} {u : ℕ → ℕ}
    (prim : g.Primitive u) (ins : p.sameInsertion g) : p.LocalFibers := by
  subst hX
  subst hD
  exact closed.localFibers quiet count prim ins

namespace InductionCases.PromotionCall

variable {origin : RootCertificate P A}
  {Q : PromotionCall origin} {I V G J E : Endpoint origin.prepared}
  {B : Segment Q.Z I V} {v : ℕ → ℕ} (S : FloorPlan.PhysicalLowerPlan (G := G) B Q.θ v)
  {C : Segment Q.Z J E} {Start : ∀ {U V : Endpoint origin.prepared}, Retention U V → Prop}
  (M : Q.PhysicalMemberReplay C Start)

private theorem ord_heq' {n n' m : ℕ} (size : n = n') {a : Fin m ↪ Fin n} {b : Fin m ↪ Fin n'}
    (eq : ∀ j, (a j).val = (b j).val) : HEq a b := by
  subst n'
  apply heq_of_eq
  ext j
  exact eq j

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The selected physical member retains the full active numerical flag over
a strict closed realization. Its incremental retained comparison supplies the
local fiber constancy needed for its new residual. -/
theorem closed_incremental_physical_retention {s : ℕ → ℕ} (p : Retention I J) (closed : p.Closed s)
    (quiet : p.NoQuietStores)
    (tailJ : Instruction.SelectTail I.instructions → Instruction.SelectTail J.instructions)
    (primitive : ∃ (g : Retention I.first J.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (node : HEq p.node S.lower.extension.oldNode) (free : HEq p.free S.lower.free)
    (hn : M.ambient.n = S.physical.extension.ordinaryCount)
    (ancestor : ∃ (U K : Endpoint origin.prepared) (before : K.Earlier I) (sec : SectionOf U K)
      (tail : List Instruction), I.instructions = K.instructions ++ tail ∧
      (∀ i ∈ tail, i = .select) ∧ U.SameCalculatedFields G ∧ U.Earlier G) :
    ∃ ret : Retention G M.ambient,
      HEq ret.node S.physical.extension.oldNode ∧ HEq ret.free S.physical.free ∧
      HEq ret.ordinary S.physical.extension.retainedOrdinary ∧ ret.Passive ∧ ret.LocalFibers ∧
      HEq ret.node p.node ∧ HEq ret.free p.free := by
  obtain ⟨U,K,before,sec,tail,steps,only,sameOld,oldEarlier⟩ := ancestor
  obtain ⟨U',K',before',sec',R',tail',steps',only',sameNew,adjusted,_⟩ := M.parent
  obtain ⟨N,L,earlier,q,time,sect,qclosed,ins,_,names,_,_,_,rest,restSteps,restFront⟩ :=
    closed.parent_before_section quiet sec before tail steps only
  have tailI : Instruction.SelectTail I.instructions :=
    ⟨U.instructions, tail, K.n, by rw [steps, sec.2.2.2.2], only⟩
  have restOnly : ∀ i ∈ rest, i = .select :=
    (tailJ tailI).rest_selects (pre := N.instructions) (l := L.n) (by rw [restSteps, sect.2.2.2.2]) restFront
  obtain ⟨equalParent,equalSection⟩ :=
    sect.selected_parent_unique sec' earlier before' rest tail' restSteps steps' restOnly only'
  subst N L
  obtain ⟨ret,retNode,retFree,retOrd,retSlot,retPass⟩ := q.on_calculated_fields sameOld sameNew oldEarlier R'.earlier
  have pass := retPass qclosed.passive
  have ord : HEq ret.ordinary S.physical.extension.retainedOrdinary := by
    apply ord_heq' hn
    intro j
    rw [pass.1,S.physical.retained,hn]
  obtain ⟨g,u,prim,pins⟩ := primitive
  have qins : q.sameInsertion g :=
    ⟨pins.1.trans ins.1.symm, pins.2.1.trans ins.2.1.symm, pins.2.2.1, pins.2.2.2.trans ins.2.2.2.symm⟩
  have fibers : q.LocalFibers :=
    qclosed.localFibers_of_first (q.noQuietStores_of_count names) names
      (sec.2.2.2.1.trans before).first_eq (sect.2.2.2.1.trans earlier).first_eq prim qins
  have final := fibers.reanchored sameOld sameNew retNode retFree retOrd retSlot
  exact ⟨ret,retNode.trans (ins.1.trans (node.trans S.node)),retFree.trans (ins.2.1.trans (free.trans S.free)),ord,pass,final,
    retNode.trans ins.1,retFree.trans ins.2.1⟩

#print axioms Retention.Closed.localFibers_of_first
#print axioms closed_incremental_physical_retention

end InductionCases.PromotionCall

end Hilbert16.CleanRoom
