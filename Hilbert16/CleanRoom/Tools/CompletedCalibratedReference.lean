import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedAddedReferences
import Hilbert16.CleanRoom.Tools.ExactPrependThickness
import Hilbert16.CleanRoom.Tools.PromotionScalingAsThickness
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetestedRegularAnchors
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
/-! # The common initial reference of a matched calibration

An ordinary thickness preserves its free inputs and the added
passive block. The matching ancestor reads its old and added
coordinates together on the selected completed clock.
Source: `05-elimination.tex:264–289,383–401,636–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y K : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- The selected reference of a regular passive calibration reads
the entire kept input at its matched earlier boundary. -/
theorem completed_calibration_reference (B : Segment X X Y) (plain : B.Plain) (hits : B.Hits)
    (dim : Y.n = X.n) (active : 0 < B.shape.length)
    (valid : ∀ j c, B.changes[j]? = some c → B.validChange j c)
    (noAdjust : Instruction.adjust ∉ B.changes.flatMap Change.instructions)
    (p : Retention Y K) (s : ℕ → ℕ) (chron : p.chronological s)
    (primitive : ∃ (g : Retention Y.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (one : K.n+K.k = Y.n+Y.k+1) :
    ∃ (J : Endpoint source) (C : Segment X J K),
      C.retention.chronological C.clock ∧ p.sameInsertion C.retention ∧
      J.path.length + Y.path.length = K.path.length + X.path.length ∧
      J.AnchorsKept K C.earlier ∧ J.n = K.n ∧
      (∀ j, Change.preserves C.changes (.free j) (.free j)) ∧
      (∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
      ∀ᶠ a in atTop, C.clock (J.indexAt K C.earlier a) = B.index (s a) := by
  obtain ⟨J,C,_,_,_,compare,clock,ins,pairs,_,literal,skip,skipBound,initialSelect,receipt,lenJ⟩ :=
    InductionCases.replay_plain_calibration_retained_with_pairs B p plain active valid chron primitive
  have allowed (c : Change J.m J.k) (mem : c ∈ C.changes) : c.StructuralOrThickness := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    have hb : i < B.asThickness.changes.length := pairs.length_eq.symm ▸ hi
    exact ((List.forall₂_iff_get.mp pairs).2 i hb hi).2.1
  have keep : ∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a) := by
    intro a ha sh used
    obtain ⟨c,mem,eq⟩ := List.mem_filterMap.mp used
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    have hb : i < B.asThickness.changes.length := pairs.length_eq.symm ▸ hi
    exact ((List.forall₂_iff_get.mp pairs).2 i hb hi).2.2.2.2 a ha sh eq
  have oldQuiet : Instruction.adjust ∉ B.asThickness.changes.flatMap Change.instructions := by
    change Instruction.adjust ∉ (B.changes.map Change.asThickness).flatMap Change.instructions
    rwa [Change.asThickness_flatMap]
  have quiet := B.asThickness.no_adjust_of_retested_suffix C receipt lenJ oldQuiet
  have dimJ : X.n ≤ J.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding C.retention.ordinary
  have dimK : Y.n ≤ K.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  have dimension : J.n = K.n := by have := ins.2.2.2; omega
  have aligned : J.path.length + Y.path.length = K.path.length + X.path.length := by
    have len := receipt.length_eq
    rw [List.length_drop] at len
    by_cases small : skip ≤ K.path.length
    · omega
    · have eq : skip = 1 := by omega
      have lt := (List.getElem?_eq_some_iff.mp (initialSelect eq)).choose
      simp [Endpoint.instructions] at lt
      omega
  have ch : C.retention.chronological C.clock := by
    rcases literal with ⟨same,_,_⟩ | ⟨stage,_⟩
    · have free := (congrArg Endpoint.k same).trans C.sameFree
      have oldFree := B.sameFree
      have sameN : X.n = J.n := congrArg Endpoint.n same
      omega
    · exact stage
  have exactMaps : ∀ᶠ a in atTop, C.input (K.anchors.point a) = X.anchors.point (C.index a) := by
    filter_upwards [compare K.anchors,clock,chron.1.2.1] with a cmp time proj
    have free : p.FreeAdmitted (K.anchors.point a) := by
      unfold Retention.FreeAdmitted
      rw [proj]
      exact ((Y.field.core.real_domain_product _).mp (Y.anchors.admissible _)).2
    rw [(cmp free).self_of_nhds,proj,time,hits.exact_hit]
  have free := Change.structuralOrThickness_preserves_free C.changes allowed
  have anchors := anchorsKept_of_passive_regular_eventually_of_free C exactMaps ins.2.2.1 dimension free keep quiet
  exact ⟨J,C,ch,ins,aligned,anchors,dimension,free,keep,clock⟩

#print axioms completed_calibration_reference

end Hilbert16.CleanRoom.Segment
