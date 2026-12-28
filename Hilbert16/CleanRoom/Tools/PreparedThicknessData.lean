import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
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
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InsertionIndex
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.OrderOneRegularBlock
import Hilbert16.CleanRoom.Tools.PlainOrdinaryLayout
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.SingleThicknessAssembly
import Hilbert16.CleanRoom.Tools.ThicknessNormalization
import Hilbert16.CleanRoom.Tools.VisibleOrderOne
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The negligible regular coordinate and its completed clock

Select the visible leading monomial before taking any subsequent
ordinary-coordinate choices. The normalized value remains negligible
on the exact hits of the completed block, including zero values.
Source: `05-elimination.tex:691–705,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {source : RootCertificate P A}

/-- Actual regular choices of the simple thickness, made on a visible
leading-factor clock before the floor is realized. -/
def PreparedThicknessData {X W : Endpoint source} (i : Fin (X.d+1)) (δ : NumericalWidth)
    (B : Segment X X W) (L : Layout B 0 0) : Prop :=
  SingleThicknessBlock i δ B L ∧
  W.n = X.n ∧ 0 < B.shape.length ∧ (∀ c ∈ B.changes, c.Structural) ∧
  ∃ (nz : ¬ (X.slots i).core.tree.array.IsZero) (strict : StrictMono B.index),
    Visible (alongFloor δ B.index strict)
      (X.leadingSize i nz ∘ B.index) ∧
    B.literalFactors = [-exponentCoordinates X.m (X.firstExponent i nz)] ∧
    ∃ back : Space (X.n+X.k) → Space W.n,
      (∀ x ∈ W.field.core.realDomain, back (B.input x) = W.field.ordinaryInput x) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ a in atTop,
        DifferentiableAt ℝ back (X.anchors.point (B.index a)) ∧
          ‖fderiv ℝ back (X.anchors.point (B.index a))‖ ≤ A

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected regular block fixes the active choices for one
pending thickness. No floor insertion is needed for this block. -/
theorem prepare_single_thickness_with_data (origin : RootCertificate P A) :
    available origin → ∀ (X : Endpoint origin.prepared) i δ, active X i (.coarse δ) 1 →
      Reached origin.prepared fun W => ∃ (B : Segment X X W) (L : Layout B 0 0), PreparedThicknessData i δ B L := by
  intro given X i δ active
  obtain ⟨nz,g,an,coeff,lower,v,hv⟩ := active.2.2.1
  obtain ⟨s,hs,visible,tiny⟩ := coarse_normalization_selection given.1 X i δ nz
    (active.2.2.2.2 δ rfl nz) active.1
  let U := X.select s hs
  have order : leadingOrder U i 1 := ⟨nz,g,an,coeff,lower,v,hv⟩
  obtain ⟨Tag,M,K,N,d,G,c,Y,A,H,R,l,dim,nz',plainR,same,reg,base,noAdjust,structural,read,activeR,literal,back,backRead,backJet⟩ :=
    order_one_regular_block_with_factors given.1 U i order
  let W := H.endpoint
  let prior : X.Earlier U := X.history.subsequence_earlier s hs
  let S := Segment.single prior rfl rfl .select (X.history.subsequence_instructions s hs).symm
  have plainS : S.Plain := ⟨rfl,rfl⟩
  have inputS : S.input = id := by
    rw [plainS.input]
    exact X.history.subsequence_inputAt s hs prior
  have indexS : S.index = s := by
    rw [plainS.index]
    exact X.history.subsequence_indexAt s hs prior
  have hitsS : S.Hits := plainS.hits (fun a => by rw [inputS,indexS]; rfl)
  let C := S.extend R
  have plainC : C.Plain := plainS
  have hitsC := hitsS.extend reg.1 plainR
  have inputC : C.input = R.input := by
    rw [Segment.extend_input,inputS,Function.id_comp,plainR.input]
  have indexC : C.index = s ∘ R.index := by
    rw [Segment.extend_index,indexS,plainR.index]
  let rc : List (Change X.m X.k) := R.changes
  have steps : C.changes = .select :: rc := by
    rw [Segment.extend_changes]
    change [Change.select] ++ rc.map (Change.cast rfl rfl) = _
    have cast : (Change.cast (m := X.m) (k := X.k) rfl rfl) = id := funext fun _ => rfl
    rw [cast,List.map_id]
    rfl
  let L := Layout.plainOrdinary C plainC same.symm
  let N := Layout.plainOrdinary R plainR same.symm
  have square (a : ℕ) : L.square a = N.square a := by
    funext z
    rw [Layout.plainOrdinary_square C plainC same.symm hitsC,
      Layout.plainOrdinary_square R plainR same.symm reg.1,inputC]
    rfl
  have anchor (a : ℕ) : L.anchor a = N.anchor a := rfl
  have regular : L.Regular := by
    refine ⟨hitsC,?_,?_,?_,?_⟩
    · intro l
      rw [steps]
      simp only [List.mem_cons,reduceCtorEq,false_or]
      exact reg.2.1 l
    · intro j q hq
      have mem := List.mem_of_getElem? hq
      rw [steps] at mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact C.validChange_of_structural _ _ trivial
      · exact C.validChange_of_structural _ _ (structural q mem)
    · rw [steps]
      apply Eq.symm
      rw [List.length_eq_zero_iff]
      refine List.filter_eq_nil_iff.mpr ?_
      intro q mem
      rcases List.mem_cons.mp mem with rfl | mem
      · change false ≠ true
        decide
      · have valid := structural q mem
        cases q <;> simp_all [Change.Structural]
    · filter_upwards [reg.2.2.2.2] with a ha
      rw [square,anchor]
      exact ha
  have value (x : Space (W.n+W.k)) (hx : x ∈ W.field.core.realDomain) :
      X.history.value (X.division i nz) (C.input x) =
        x (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))) := by
    rw [inputC]
    exact read x hx
  have measured : (fun a => W.anchors.point a (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))) =
      (normalizedSamples X i nz ∘ s) ∘ R.index := by
    funext a
    have h := value _ (W.anchors.admissible a)
    rw [hitsC.exact_hit,indexC] at h
    exact h.symm
  have block : SingleThicknessBlock i δ C L := by
    refine ⟨plainC,?_,regular,l,dim,nz,base,value,?_⟩
    · rw [steps]
      change Instruction.adjust ∉ (Change.select : Change X.m X.k).instructions ++ rc.flatMap Change.instructions
      have no : Instruction.adjust ∉ rc.flatMap Change.instructions := noAdjust
      simp [Change.instructions,no]
    · intro M
      rw [measured]
      filter_upwards [reg.1.strict.tendsto_atTop.eventually (tiny M)] with a ha
      simpa only [alongFloor,Function.comp_apply,indexC] using ha
  have live : Visible (alongFloor δ C.index hitsC.strict) (X.leadingSize i nz ∘ C.index) := by
    obtain ⟨N,hN,bound⟩ := visible
    refine ⟨N,hN,?_⟩
    filter_upwards [reg.1.strict.tendsto_atTop.eventually bound] with a ha
    simpa only [alongFloor,Function.comp_apply,indexC] using ha
  have factors : C.literalFactors = [-exponentCoordinates X.m (X.firstExponent i nz)] := by
    rw [Segment.literalFactors,steps]
    simp only [List.flatMap_cons,Change.instructions,List.flatMap_append,Instruction.literalExponents,List.flatMap_nil,List.nil_append]
    change R.literalFactors = [-exponentCoordinates X.m (X.firstExponent i nz)]
    exact literal
  have activeC : 0 < C.shape.length := by
    rw [Segment.shape,steps,List.filterMap_cons]
    change 0 < R.shape.length
    exact activeR
  have structuralC : ∀ c ∈ C.changes, c.Structural := by
    rw [steps]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · trivial
    · exact structural c hc
  obtain ⟨A,hA,bound⟩ := backJet
  apply W.reached
  refine ⟨C,L,block,same,activeC,structuralC,nz,hitsC.strict,live,factors,back,?_,A,hA,?_⟩
  · intro x hx
    rw [inputC]
    exact backRead x hx
  · filter_upwards [reg.1.strict.tendsto_atTop.eventually bound] with a ha
    rw [indexC]
    exact ha

#print axioms prepare_single_thickness_with_data

end Hilbert16.CleanRoom.InductionCases
