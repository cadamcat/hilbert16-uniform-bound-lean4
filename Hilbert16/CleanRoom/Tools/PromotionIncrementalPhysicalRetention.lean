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
import Hilbert16.CleanRoom.Leading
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
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionPassiveFiberChronology
import Hilbert16.CleanRoom.Tools.PromotionPassiveFiberReanchor
import Hilbert16.CleanRoom.Tools.PromotionPassiveFibers
import Hilbert16.CleanRoom.Tools.PromotionPhysicalFamily
import Hilbert16.CleanRoom.Tools.PromotionPhysicalLowerPlan
import Hilbert16.CleanRoom.Tools.PromotionPhysicalMemberReplay
import Hilbert16.CleanRoom.Tools.PromotionRetainedCalculated
import Hilbert16.CleanRoom.Tools.PromotionRetainedParent
import Hilbert16.CleanRoom.Tools.PromotionSectionParentUnique
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The incremental retained flag of the selected physical member

The new residual was selected relative to the already active
physical reference. Its actual matched parent comparison retains
that full flag. The reanchored fields keep the same node, free and
ordinary placements and the local fiber condition.
Source: `05-elimination.tex:138–155,383–401,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases.PromotionCall
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  {Q : PromotionCall origin} {I V G J E : Endpoint origin.prepared}
  {B : Segment Q.Z I V} {v : ℕ → ℕ} (S : FloorPlan.PhysicalLowerPlan (G := G) B Q.θ v)
  {C : Segment Q.Z J E} (M : Q.PhysicalMemberReplay C)

private theorem ord_heq {n n' m : ℕ} (size : n = n') {a : Fin m ↪ Fin n} {b : Fin m ↪ Fin n'}
    (eq : ∀ j, (a j).val = (b j).val) : HEq a b := by
  subst n'
  apply heq_of_eq
  ext j
  exact eq j

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The selected physical member retains the full active numerical
flag. Its incremental retained comparison supplies the local
fiber constancy needed for its new residual. -/
theorem incremental_physical_retention {s : ℕ → ℕ} (p : Retention I J) (start : p.LiteralStart s)
    (unequal : I ≠ J) (node : HEq p.node S.lower.extension.oldNode) (free : HEq p.free S.lower.free)
    (hn : M.ambient.n = S.physical.extension.ordinaryCount)
    (ancestor : ∃ (U K : Endpoint origin.prepared) (before : K.Earlier I) (sec : SectionOf U K)
      (tail : List Instruction), I.instructions = K.instructions ++ tail ∧
      (∀ i ∈ tail, i = .select) ∧ U.SameCalculatedFields G ∧ U.Earlier G) :
    ∃ ret : Retention G M.ambient,
      HEq ret.node S.physical.extension.oldNode ∧ HEq ret.free S.physical.free ∧
      HEq ret.ordinary S.physical.extension.retainedOrdinary ∧ ret.Passive ∧ ret.LocalFibers ∧
      HEq ret.node p.node ∧ HEq ret.free p.free := by
  obtain ⟨chron,_,_,prim⟩ := start.resolve_left (fun ⟨eq,_,_⟩ => unequal eq)
  obtain ⟨U,K,before,sec,tail,steps,only,sameOld,oldEarlier⟩ := ancestor
  obtain ⟨U',K',before',sec',R',tail',steps',only',sameNew,adjusted,_⟩ := M.parent
  obtain ⟨N,L,earlier,q,time,sect,_,qchron,qprim,ins,_,_,_,rest,restSteps,restOnly⟩ :=
    p.matched_parent_before_section chron prim sec before tail steps only
  obtain ⟨equalParent,equalSection⟩ := sect.selected_parent_unique sec' earlier before' rest tail' restSteps steps' restOnly only'
  subst N L
  obtain ⟨ret,retNode,retFree,retOrd,retSlot,retPass⟩ := q.on_calculated_fields sameOld sameNew oldEarlier R'.earlier
  have pass := retPass qchron.2.1
  have ord : HEq ret.ordinary S.physical.extension.retainedOrdinary := by
    apply ord_heq hn
    intro j
    rw [pass.1,S.physical.retained,hn]
  obtain ⟨primitive,clock,receipt,kept⟩ := qprim
  have fibers := qchron.localFibers receipt kept
  have final := fibers.reanchored sameOld sameNew retNode retFree retOrd retSlot
  exact ⟨ret,retNode.trans (ins.1.trans (node.trans S.node)),retFree.trans (ins.2.1.trans (free.trans S.free)),ord,pass,final,
    retNode.trans ins.1,retFree.trans ins.2.1⟩

#print axioms incremental_physical_retention

end Hilbert16.CleanRoom.InductionCases.PromotionCall
