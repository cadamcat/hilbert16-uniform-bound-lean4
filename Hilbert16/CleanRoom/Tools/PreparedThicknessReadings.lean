import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InsertionIndex
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.LeadingStoredArray
import Hilbert16.CleanRoom.Tools.OrderOneRegularBlock
import Hilbert16.CleanRoom.Tools.OrdinaryStoredPrefix
import Hilbert16.CleanRoom.Tools.PlainOrdinaryLayout
import Hilbert16.CleanRoom.Tools.PreparedThicknessData
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.SingleThicknessAssembly
import Hilbert16.CleanRoom.Tools.StructuralArity
import Hilbert16.CleanRoom.Tools.ThicknessNormalization
import Hilbert16.CleanRoom.Tools.UnboundedAxisRead
import Hilbert16.CleanRoom.Tools.VisibleOrderOne
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The simple active block with its original ordinary inputs stored

The leading factor is selected before the ordinary calculation. The
old independent ordinary readings are stored in their original order
before the regular coordinate replacement. They remain available to
transport any subsequent regular multiplier on the matched width.
Source: `05-elimination.tex:48–58,254–269,636–649,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The selected active block, including its initial ordinary
stores at the prescribed instruction positions. -/
def PreparedThicknessReadings {X W : Endpoint source} (i : Fin (X.d+1)) (δ : NumericalWidth)
    (B : Segment X X W) (L : Layout B 0 0) : Prop :=
  PreparedThicknessData i δ B L ∧ B.earlier.StoresOrdinary ∧
  B.changes[0]? = some .select ∧ ∀ j : Fin X.n,
    B.changes[1+j.val]? = some (.store (.ordinary j : PacketFormula (X.d+j.val+1) X.n X.m X.k))

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Choose the regular ordinary block with all old coordinates
stored before any affine or regular replacement. It is made of changes
which a replay reconstructs and which keep the power rooms. -/
theorem prepare_single_thickness_listed (origin : RootCertificate P A) :
    available origin → ∀ (X : Endpoint origin.prepared) i δ, active X i (.coarse δ) 1 →
      Reached origin.prepared fun W => ∃ (B : Segment X X W) (L : Layout B 0 0),
        PreparedThicknessReadings i δ B L ∧ (∀ c ∈ B.changes, c.Replayable) ∧
        ∀ j ∈ B.changes.flatMap Change.instructions, j.KeepsRoom := by
  intro given X i δ active
  obtain ⟨nz,g,an,coeff,lower,v,hv⟩ := active.2.2.1
  obtain ⟨s,hs,visible,tiny⟩ := coarse_normalization_selection given.1 X i δ nz
    (active.2.2.2.2 δ rfl nz) active.1
  let U := X.select s hs
  let S := Segment.selectPrefix X s hs
  have plainS : S.Plain := ⟨rfl,rfl⟩
  have hitsS := Segment.selectPrefix_hits X s hs
  have inputS : S.input = id := by
    rw [plainS.input]
    exact X.history.subsequence_inputAt s hs S.earlier
  have indexS : S.index = s := by
    rw [plainS.index]
    exact X.history.subsequence_indexAt s hs S.earlier
  obtain ⟨Y,A,H,C,plainC,hitsC,inputC,stores,read,arrays,length,literal,list⟩ :=
    U.store_ordinary_inputs_with_list given.1 U.n le_rfl
  let J := H.endpoint
  let Q := S.extend C
  have plainQ : Q.Plain := plainS
  have hitsQ := hitsS.extend hitsC plainC
  have inputQ : Q.input = id := by
    rw [Segment.extend_input,inputS,Function.id_comp,plainC.input.symm,inputC]
  have indexQ : Q.index = s ∘ C.index := by
    rw [Segment.extend_index,indexS,plainC.index]
  let j : Fin (J.d+1) := Fin.castLE (by change U.d+1 ≤ U.d+U.n+1; omega) i
  have orderU : leadingOrder U i 1 := ⟨nz,g,an,coeff,lower,v,hv⟩
  have sameArray : (Y j).core.tree.array = (U.slots i).core.tree.array := arrays i
  have orderJ := leadingOrder_of_same_array U.history H i j 1 sameArray orderU
  obtain ⟨Tag,M,K,N,d,G,c,Y',A',H',R,l,dim,nzJ,plainR,same,reg,base,noAdjust,structuralR,replayR,roomyR,readR,activeR,
    literalR,back,backRead,backJet⟩ :=
    order_one_regular_block_listed given.1 J j orderJ
  let W := H'.endpoint
  let B := Q.extend R
  have plainB : B.Plain := plainQ
  have hitsB := hitsQ.extend reg.1 plainR
  have sameDim : W.n = X.n := same
  have inputB : B.input = R.input := by
    rw [Segment.extend_input,inputQ,Function.id_comp,plainR.input]
  have indexB : B.index = s ∘ C.index ∘ R.index := by
    rw [Segment.extend_index,indexQ,plainR.index]
    rfl
  let cs : List (Change X.m X.k) := C.changes
  let rs : List (Change X.m X.k) := R.changes
  have prefList : Q.changes = .select :: cs := by
    rw [Segment.extend_changes]
    change [Change.select] ++ cs.map (Change.cast rfl rfl) = _
    rw [show (Change.cast (m := X.m) (k := X.k) rfl rfl) = id from funext fun _ => rfl,List.map_id]
    rfl
  have steps : B.changes = Q.changes ++ rs := by
    rw [Segment.extend_changes]
    change Q.changes ++ rs.map (Change.cast rfl rfl) = _
    rw [show (Change.cast (m := X.m) (k := X.k) rfl rfl) = id from funext fun _ => rfl,List.map_id]
  have oldStores : ∀ c ∈ Q.changes, c.Structural ∧ c.shape = none ∧ Instruction.adjust ∉ c.instructions := by
    rw [prefList]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp [Change.Structural,Change.shape,Change.instructions]
    · obtain ⟨_,_,f,rfl⟩ := stores c hc
      simp [Change.Structural,Change.shape,Change.instructions]
  have structural : ∀ c ∈ B.changes, c.Structural := by
    rw [steps]
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact (oldStores c h).1
    · exact structuralR c h
  have noAdjustB : Instruction.adjust ∉ B.changes.flatMap Change.instructions := by
    rw [steps,List.flatMap_append,List.mem_append]
    rintro (hc | hc)
    · obtain ⟨c,hc,mem⟩ := List.mem_flatMap.mp hc
      exact (oldStores c hc).2.2 mem
    · exact noAdjust hc
  have shapeB : B.shape = R.shape := by
    rw [Segment.shape,steps,List.filterMap_append]
    have empty : Q.changes.filterMap Change.shape = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro sh h
      obtain ⟨c,hc,eq⟩ := List.mem_filterMap.mp h
      rw [(oldStores c hc).2.1] at eq
      cases eq
    rw [empty,List.nil_append]
    rfl
  let L := Layout.plainOrdinary B plainB sameDim.symm
  let N := Layout.plainOrdinary R plainR same.symm
  have square (a : ℕ) : L.square a = N.square a := by
    funext z
    rw [Layout.plainOrdinary_square B plainB sameDim.symm hitsB,
      Layout.plainOrdinary_square R plainR same.symm reg.1,inputB]
    rfl
  have anchor (a : ℕ) : L.anchor a = N.anchor a := rfl
  have regular : L.Regular := by
    refine ⟨hitsB,B.noRestriction_of_ordinaryCount sameDim.symm,?_,?_,?_⟩
    · intro a c hc
      exact B.validChange_of_structural _ _ (structural c (List.mem_of_getElem? hc))
    · apply Eq.symm
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro c hc
      have h := structural c hc
      cases c <;> simp_all [Change.Structural]
    · filter_upwards [reg.2.2.2.2] with a ha
      rw [square,anchor]
      exact ha
  have first := firstExponent_of_same_array U.history H i j sameArray nz nzJ
  have values (x : Space (J.n+J.k)) (hx : x ∈ J.field.core.realDomain) :
      X.history.value (X.division i nz) x = J.history.value (J.division j nzJ) x := by
    rw [X.division_value,J.division_value,first]
    have readSlot := hitsQ.values i x hx
    rw [inputQ,id_eq] at readSlot
    have readScale : J.field.scale x = X.field.scale x := by
      funext a
      have read := hitsQ.current x hx a
      rw [inputQ,id_eq] at read
      exact read
    change (X.slots i).value x / X.field.monomial (X.firstExponent i nz) x =
      (J.slots j).value x / J.field.monomial (X.firstExponent i nz) x
    have eqSlot : Q.outputSlot i hitsQ.slots = j := rfl
    rw [eqSlot] at readSlot
    rw [← readSlot,RealPacketField.monomial,RealPacketField.monomial,readScale]
    rfl
  have normalize (x : Space (W.n+W.k)) (hx : x ∈ W.field.core.realDomain) :
      X.history.value (X.division i nz) (B.input x) = x (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))) := by
    rw [inputB,values _ (reg.1.inside hx)]
    exact readR x hx
  have measure : (fun a => W.anchors.point a (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))) =
      (normalizedSamples X i nz ∘ s) ∘ C.index ∘ R.index := by
    funext a
    have h := normalize _ (W.anchors.admissible a)
    rw [hitsB.exact_hit,indexB] at h
    exact h.symm
  have block : SingleThicknessBlock i δ B L := by
    refine ⟨plainB,noAdjustB,regular,l,dim,nz,base,normalize,?_⟩
    intro M
    rw [measure]
    filter_upwards [(hitsC.strict.comp reg.1.strict).tendsto_atTop.eventually (tiny M)] with a ha
    simpa only [alongFloor,Function.comp_apply,indexB] using ha
  have lead : Visible (alongFloor δ B.index hitsB.strict) (X.leadingSize i nz ∘ B.index) := by
    obtain ⟨L,hL,bound⟩ := visible
    refine ⟨L,hL,?_⟩
    filter_upwards [(hitsC.strict.comp reg.1.strict).tendsto_atTop.eventually bound] with a ha
    simpa only [alongFloor,Function.comp_apply,indexB] using ha
  have literalQ : Q.literalFactors = [] := by
    rw [Segment.literalFactors,prefList]
    simp only [List.flatMap_cons,Change.instructions,List.flatMap_append,Instruction.literalExponents,List.flatMap_nil,List.nil_append]
    exact literal
  have literalB : B.literalFactors = [-exponentCoordinates X.m (X.firstExponent i nz)] := by
    rw [Segment.literalFactors,steps,List.flatMap_append,List.flatMap_append]
    let lr : List (Space X.m) := R.literalFactors
    change Q.literalFactors ++ lr = _
    rw [literalQ,List.nil_append]
    have eq : lr = [-exponentCoordinates X.m (J.firstExponent j nzJ)] := literalR
    rw [eq,first]
    rfl
  obtain ⟨A,hA,bound⟩ := backJet
  have backB : ∀ x ∈ W.field.core.realDomain, back (B.input x) = W.field.ordinaryInput x := by
    intro x hx
    rw [inputB]
    exact backRead x hx
  have backBound : ∀ᶠ a in atTop, DifferentiableAt ℝ back (X.anchors.point (B.index a)) ∧
      ‖fderiv ℝ back (X.anchors.point (B.index a))‖ ≤ A := by
    filter_upwards [reg.1.strict.tendsto_atTop.eventually bound] with a ha
    have eq := hitsQ.exact_hit (R.index a)
    rw [inputQ,id_eq] at eq
    have idx : B.index = Q.index ∘ R.index := by
      rw [Segment.extend_index,plainR.index]
    rw [idx,Function.comp_apply,← eq]
    exact ha
  have readings : B.earlier.StoresOrdinary := by
    intro j
    have known := (read j j.isLt).extend R.earlier
    obtain ⟨slot,eq⟩ := known
    refine ⟨slot,fun x hx => ?_⟩
    rw [eq x hx]
    change U.inputAt W (C.earlier.trans R.earlier) x (Fin.castAdd X.k j) = X.inputAt W B.earlier x (Fin.castAdd X.k j)
    rw [show X.inputAt W B.earlier = X.inputAt U S.earlier ∘ U.inputAt W (C.earlier.trans R.earlier) from
      Endpoint.inputAt_trans S.earlier (C.earlier.trans R.earlier)]
    have mapS : X.inputAt U S.earlier = id := plainS.input.symm.trans inputS
    rw [mapS,Function.id_comp]
  have replayB : ∀ c ∈ B.changes, c.Replayable := by
    rw [steps]
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · rw [prefList] at h
      rcases List.mem_cons.mp h with rfl | h
      · trivial
      · obtain ⟨_,_,f,rfl⟩ := stores c h
        trivial
    · exact replayR c h
  have roomyB : ∀ j ∈ B.changes.flatMap Change.instructions, j.KeepsRoom := by
    rw [steps,List.flatMap_append]
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · obtain ⟨c,hc,mem⟩ := List.mem_flatMap.mp h
      rw [prefList] at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · simp only [Change.instructions,List.mem_singleton] at mem
        subst mem
        trivial
      · obtain ⟨_,_,f,rfl⟩ := stores c hc
        simp only [Change.instructions,List.mem_singleton] at mem
        subst mem
        trivial
    · exact roomyR j h
  apply W.reached
  refine ⟨B,L,⟨⟨block,sameDim,shapeB ▸ activeR,structural,nz,hitsB.strict,lead,literalB,back,backB,A,hA,backBound⟩,readings,?_,?_⟩,
    replayB,roomyB⟩
  · rw [steps,prefList]
    rfl
  · intro j
    have size : cs.length = X.n := length
    have bound : 1+j.val < Q.changes.length := by rw [prefList,List.length_cons,size]; omega
    rw [steps,List.getElem?_append_left bound,prefList,Nat.add_comm 1 j.val,List.getElem?_cons_succ]
    exact list j j.isLt

/-- Choose the regular ordinary block with all old coordinates
stored before any affine or regular replacement. -/
theorem prepare_single_thickness_with_readings (origin : RootCertificate P A) :
    available origin → ∀ (X : Endpoint origin.prepared) i δ, active X i (.coarse δ) 1 →
      Reached origin.prepared fun W => ∃ (B : Segment X X W) (L : Layout B 0 0), PreparedThicknessReadings i δ B L := by
  intro given X i δ act
  apply Reached.elim (prepare_single_thickness_listed origin given X i δ act)
  rintro W ⟨B,L,prepared,_⟩
  exact W.reached _ ⟨B,L,prepared⟩

#print axioms prepare_single_thickness_listed
#print axioms prepare_single_thickness_with_readings

end Hilbert16.CleanRoom.InductionCases
