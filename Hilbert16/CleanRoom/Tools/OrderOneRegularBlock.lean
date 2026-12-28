import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Axis
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveSteps
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.OrderOneBackMap
import Hilbert16.CleanRoom.Tools.OrderOneCoordinate
import Hilbert16.CleanRoom.Tools.PlainOrdinaryLayout
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RegularAffineLayout
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.RestrictionDescent
import Hilbert16.CleanRoom.Tools.RestrictionEquation
import Hilbert16.CleanRoom.Tools.SimpleRegularCoordinate
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.Unit
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The unaugmented regular order-one block

Store the leading normalization, align its nonzero directional
coefficient and replace the last ordinary input by the actual
normalized value. The completed square has a differentiable inverse
at every exact hit. Source: `05-elimination.tex:691–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected ordinary block is regular, has no point corrections,
and reads the normalized original scalar as its last coordinate. Its
changes are a store, an interchange and a regular replacement. -/
theorem order_one_regular_block_listed (calculus : Packages.FormulaPacketClosure source)
    (X : Endpoint source) (i : Fin (X.d+1)) (order : leadingOrder X i 1) :
    Reached source fun W =>
      ∃ (C : Segment X X W) (l : ℕ) (dim : W.n = l+1)
        (nz : ¬ (X.slots i).core.tree.array.IsZero) (plain : C.Plain) (same : W.n = X.n),
        (Layout.plainOrdinary C plain same.symm).Regular ∧ W.b = 0 ∧
        Instruction.adjust ∉ C.changes.flatMap Change.instructions ∧
        (∀ q ∈ C.changes, q.Structural) ∧ (∀ q ∈ C.changes, q.Replayable) ∧
        (∀ j ∈ C.changes.flatMap Change.instructions, j.KeepsRoom) ∧
        (∀ x ∈ W.field.core.realDomain,
          X.history.value (X.division i nz) (C.input x) =
            x (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))) ∧
        0 < C.shape.length ∧
        C.literalFactors = [-exponentCoordinates X.m (X.firstExponent i nz)] ∧
        ∃ back : Space (X.n+X.k) → Space W.n,
          (∀ x ∈ W.field.core.realDomain, back (C.input x) = W.field.ordinaryInput x) ∧
          ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, DifferentiableAt ℝ back (X.anchors.point a) ∧
            ‖fderiv ℝ back (X.anchors.point a)‖ ≤ K := by
  rcases X with ⟨Tag,M,K,N,d,G,c,Y,B,H⟩
  let X := H.endpoint
  obtain ⟨nz,g,an,coeff,lower,v,hv⟩ := order
  have vn : v ≠ 0 := by
    intro hz
    exact hv ((iteratedFDeriv ℝ 1 g c).map_coord_zero (0 : Fin 1) hz)
  have dim : 0 < N := by
    by_contra! h
    obtain rfl : N = 0 := Nat.eq_zero_of_le_zero h
    exact vn (Subsingleton.elim _ _)
  obtain ⟨l,rfl⟩ : ∃ l, N = l+1 := ⟨N-1,by omega⟩
  obtain ⟨L,hL⟩ := last_axis v vn
  obtain ⟨ok,pos,can,⟨lim⟩,normalized,actual⟩ := X.leading_normalization calculus i nz
  let f := X.division i nz
  let H₁ := H.absorb f (X.division_wellFormed i nz) ok pos can
  let S₁ := H.storeSegment f (X.division_wellFormed i nz) ok pos can
  have plain₁ : S₁.Plain := ⟨rfl,rfl⟩
  have hits₁ := H.storeSegment_hits f (X.division_wellFormed i nz) ok pos can
  have coeff₁ (sg : Bool) : ((H₁.endpoint.slots (Fin.last (d+1))).core.tree.array sg).coeff 0 =
      realCoefficientGerm g an := by
    change ((Stage.store Y B f ok can (Fin.last (d+1))).core.tree.array sg).coeff 0 = _
    simp only [Stage.store, Stage.cut, Stage.stored, Fin.snoc_last]
    exact (normalized sg).trans (coeff sg)
  let c' := Fin.append (0 : Space l) (0 : Space 1)
  have base : c' = 0 := by
    funext j
    induction j using Fin.addCases <;> simp [c']
  let move := Move.affine c c' L
  obtain ⟨good,points⟩ := H₁.affine_step (calculus.1 H₁.endpoint).2.1 c' L
  let H₂ := H₁.move move good points
  let h₂ := H₁.move_earlier move good points
  have expands : H₁.endpoint.instructions ++ (Change.affine (m := M) (k := K) c c' L).instructions =
      H₂.endpoint.instructions := by
    exact (H₁.move_instructions move good points).symm
  let S₂ := Segment.single h₂ rfl rfl (.affine c c' L) expands
  have plain₂ : S₂.Plain := ⟨rfl,rfl⟩
  have hits₂ : S₂.Hits := plain₂.hits (fun a => by
    rw [plain₂.input, plain₂.index]
    change H₁.endpoint.inputAt H₂.endpoint h₂ (H₂.endpoint.anchors.point a) =
      H₁.endpoint.anchors.point (H₁.endpoint.indexAt H₂.endpoint h₂ a)
    rw [H₁.move_inputAt move good points h₂, H₁.move_indexAt move good points h₂,
      H₁.move_anchors move good points]
    exact Move.input_sample_affine c c' L _ a)
  let S := S₁.extend S₂
  have plainS : S.Plain := plain₁
  have hitsS := hits₁.extend hits₂ plain₂
  have affine : S.input = affinePacketInput K c 0 L := by
    rw [Segment.extend_input,H.storeSegment_input]
    change id ∘ H₁.endpoint.inputAt H₂.endpoint h₂ = _
    rw [H₁.move_inputAt move good points h₂,Function.id_comp]
    change affinePacketInput K c c' L = _
    rw [base]
  let g₂ := g ∘ affineOrdinaryMap c c' L
  have an₂ : AnalyticAt ℝ g₂ c' :=
    an.comp_of_eq (affineOrdinaryMap_analytic c c' L c') (affineOrdinaryMap_base _ _ _)
  have coeff₂ (sg : Bool) : ((H₂.endpoint.slots (Fin.last (d+1))).core.tree.array sg).coeff 0 =
      realCoefficientGerm g₂ an₂ :=
    Move.slots_real_coefficient move H₁.endpoint.slots good (Fin.last (d+1)) rfl sg (coeff₁ sg)
  have vanish : g c = 0 := by
    simpa only [iteratedFDeriv_zero_apply] using lower 0 Nat.zero_lt_one v
  have zero : g₂ c' = 0 := by
    change g (affineOrdinaryMap c c' L c') = 0
    rw [affineOrdinaryMap_base,vanish]
  have regular : fderiv ℝ (fun x : Space 1 => g₂ (Fin.append (0 : Space l) x)) 0 (fun _ => 1) ≠ 0 := by
    rw [derivative_last_unknown an₂]
    change ambientJet (List.replicate 1 (Fin.last l)) (g ∘ affineOrdinaryMap c c' L) c' ≠ 0
    have an' : AnalyticAt ℝ g c := an
    rw [base,affine_diagonal an' L,hL]
    exact hv
  have read (x : Space ((l+1)+K)) (hx : x ∈ H₂.endpoint.field.core.realDomain) :
      (H₂.endpoint.slots (Fin.last (d+1))).value x = H.value f (S.input x) := by
    rw [plainS.input]
    have first : H₂.endpoint.instructions[X.instructions.length]? = some (.absorb f) := by
      rw [← S.expands,List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl
    exact S.earlier.stored f first (Fin.last (d+1)) rfl x hx
  have res := X.history.packet_result _ (Option.some_get ok).symm
  have t := limit_at_anchors (P := X.field) (A := X.anchors) res.1 lim true
  have coeffX (sg : Bool) : ((X.slots i).core.tree.array sg).coeff (X.firstExponent i nz) =
      realCoefficientGerm g an := coeff sg
  rw [normalized true,coeffX true] at t
  change Tendsto _ _ (𝓝 (g c : ℂ)) at t
  rw [vanish,Complex.ofReal_zero] at t
  have real := (Complex.continuous_re.tendsto 0).comp t
  change Tendsto _ atTop (𝓝 (0 : ℝ)) at real
  have limf : Tendsto (H.value f ∘ B.point) atTop (𝓝 0) := by
    refine real.congr' ?_
    filter_upwards [PacketFormula.result_tail X.slots X.anchors res] with a ha
    exact res.2.2.1 ha
  let f₂ := (PacketFormula.base (Fin.last (d+1)) : PacketFormula (d+2) (l+1) M K)
  have lim₂ : Tendsto (H₂.value f₂ ∘ H₂.endpoint.anchors.point) atTop (𝓝 0) := by
    refine (limf.comp hitsS.strict.tendsto_atTop).congr ?_
    intro a
    change H.value f (B.point (S.index a)) = (H₂.endpoint.slots (Fin.last (d+1))).value (H₂.endpoint.anchors.point a)
    have exactAnchor : S.input (H₂.endpoint.anchors.point a) = B.point (S.index a) := hitsS.exact_hit a
    exact (congrArg (H.value f) exactAnchor.symm).trans (read _ (H₂.endpoint.anchors.admissible a)).symm
  have adm₂ : Stage.wellFormed H₂.endpoint.slots H₂.endpoint.anchors f₂ := trivial
  obtain ⟨ok₂,_,pay₂⟩ := (calculus.1 H₂.endpoint).1 f₂ adm₂
  have pos₂ : ((H₂.packet f₂).get ok₂).Positive := H₂.positive (Fin.last (d+1))
  have hcoeff₂ : ∀ sg, (((H₂.packet f₂).get ok₂).core.tree.array sg).coeff 0 = realCoefficientGerm g₂ an₂ := coeff₂
  obtain ⟨Tag',W,E,H',R,plainR,hitsR,stepsR,valueR⟩ :=
    H₂.regular_coordinate_at_values calculus f₂ adm₂ ok₂ pos₂ (pay₂ pos₂).1 g₂ an₂ hcoeff₂ zero regular lim₂
  let C := S.extend R
  have plainC : C.Plain := plainS
  have hitsC := hitsS.extend hitsR plainR
  let N := Layout.plainOrdinary C plainC rfl
  have steps : C.changes = [.store f,.affine c c' L,.regular (0 : Space l) (0 : Space 1) (0 : Space 1) f₂] := by
    rw [Segment.extend_changes,stepsR]
    rfl
  have structural : ∀ q ∈ C.changes, q.Structural := by
    intro q hq
    rw [steps] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl <;> trivial
  have reg : N.Regular := by
    refine ⟨hitsC,?_,?_,?_,Eventually.of_forall ?_⟩
    · intro l
      simp [steps]
    · intro j q hq
      exact C.validChange_of_structural j q (structural q (List.mem_of_getElem? hq))
    · rw [steps]
      rfl
    · exact H.regularAffineJacobian H₂ H' S R L (Fin.last (d+1)) plainS hitsS plainR hitsR affine stepsR valueR
  apply H'.endpoint.reached
  refine ⟨C,l,rfl,nz,plainC,rfl,reg,base,?_,structural,?_,?_,?_,?_,?_,?_⟩
  · simp [steps,Change.instructions,Replacement.regular,Replacement.withFresh]
  · intro q hq
    rw [steps] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl <;> trivial
  · rw [steps]
    simp [Change.instructions,Replacement.regular,Replacement.withFresh,Instruction.KeepsRoom]
  · intro x hx
    rw [Segment.extend_input,Function.comp_apply]
    exact (read _ (R.earlier.inside x hx)).symm.trans (valueR x hx)
  · simp [Segment.shape,steps,Change.shape]
  · simp [Segment.literalFactors,steps,Change.instructions,Instruction.literalExponents,
      PacketFormula.literalExponents,Replacement.regular,Replacement.withFresh,Replacement.regularEquation,
      PacketFormula.diff,f,f₂,Endpoint.division]
    rfl
  · let back := orderOneBack c L (H.value f)
    refine ⟨back,?_,H.order_one_back_bound L f ok pos⟩
    intro x hx
    have reopen : affinePacketInput K 0 c L.symm (C.input x) = R.atStart x := by
      rw [Segment.extend_input,Function.comp_apply,affine]
      exact affinePacketInput_inverse (k := K) 0 c L.symm _
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · change back (C.input x) (Fin.last l) = x (Fin.castAdd K (Fin.last l))
      simp only [back,orderOneBack,Fin.snoc_last]
      rw [Segment.extend_input,Function.comp_apply]
      exact (read _ (R.earlier.inside x hx)).symm.trans (valueR x hx)
    · change back (C.input x) j.castSucc = x (Fin.castAdd K j.castSucc)
      simp only [back,orderOneBack,Fin.snoc_castSucc]
      rw [reopen]
      have keep : Change.preserves R.changes (InputPlace.ofIndex (Fin.castAdd K j.castSucc))
          (InputPlace.ofIndex (Fin.castAdd K j.castSucc)) := by
        simp [stepsR,Change.preserves,Change.shape,follows_single,Shape.keeps,InputPlace.retained,j.isLt]
      exact R.read_retained keep x

/-- The selected ordinary block is regular, has no point corrections,
and reads the normalized original scalar as its last coordinate. -/
theorem order_one_regular_block_with_factors (calculus : Packages.FormulaPacketClosure source)
    (X : Endpoint source) (i : Fin (X.d+1)) (order : leadingOrder X i 1) :
    Reached source fun W =>
      ∃ (C : Segment X X W) (l : ℕ) (dim : W.n = l+1)
        (nz : ¬ (X.slots i).core.tree.array.IsZero) (plain : C.Plain) (same : W.n = X.n),
        (Layout.plainOrdinary C plain same.symm).Regular ∧ W.b = 0 ∧
        Instruction.adjust ∉ C.changes.flatMap Change.instructions ∧
        (∀ q ∈ C.changes, q.Structural) ∧
        (∀ x ∈ W.field.core.realDomain,
          X.history.value (X.division i nz) (C.input x) =
            x (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))) ∧
        0 < C.shape.length ∧
        C.literalFactors = [-exponentCoordinates X.m (X.firstExponent i nz)] ∧
        ∃ back : Space (X.n+X.k) → Space W.n,
          (∀ x ∈ W.field.core.realDomain, back (C.input x) = W.field.ordinaryInput x) ∧
          ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, DifferentiableAt ℝ back (X.anchors.point a) ∧
            ‖fderiv ℝ back (X.anchors.point a)‖ ≤ K := by
  obtain ⟨Tag,M,K,N,d,G,c,Y,A,H,C,l,dim,nz,plain,same,regular,base,adjust,structural,_,_,read,active,literal,back⟩ :=
    order_one_regular_block_listed calculus X i order
  exact H.endpoint.reached _ ⟨C,l,dim,nz,plain,same,regular,base,adjust,structural,read,active,literal,back⟩

/-- The selected regular block and its uniform inverse reading. -/
theorem order_one_regular_block_with_back (calculus : Packages.FormulaPacketClosure source)
    (X : Endpoint source) (i : Fin (X.d+1)) (order : leadingOrder X i 1) :
    Reached source fun W =>
      ∃ (C : Segment X X W) (l : ℕ) (dim : W.n = l+1)
        (nz : ¬ (X.slots i).core.tree.array.IsZero) (plain : C.Plain) (same : W.n = X.n),
        (Layout.plainOrdinary C plain same.symm).Regular ∧ W.b = 0 ∧
        Instruction.adjust ∉ C.changes.flatMap Change.instructions ∧
        (∀ q ∈ C.changes, q.Structural) ∧
        (∀ x ∈ W.field.core.realDomain,
          X.history.value (X.division i nz) (C.input x) =
            x (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))) ∧
        0 < C.shape.length ∧
        ∃ back : Space (X.n+X.k) → Space W.n,
          (∀ x ∈ W.field.core.realDomain, back (C.input x) = W.field.ordinaryInput x) ∧
          ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, DifferentiableAt ℝ back (X.anchors.point a) ∧
            ‖fderiv ℝ back (X.anchors.point a)‖ ≤ K := by
  obtain ⟨Tag,M,K,N,d,G,c,Y,A,H,C,l,dim,nz,plain,same,regular,base,adjust,structural,read,active,_,back⟩ :=
    order_one_regular_block_with_factors calculus X i order
  exact H.endpoint.reached _ ⟨C,l,dim,nz,plain,same,regular,base,adjust,structural,read,active,back⟩

#print axioms order_one_regular_block_listed
#print axioms order_one_regular_block_with_factors

/-- The selected ordinary block is regular and reads the normalized coordinate. -/
theorem order_one_regular_block (calculus : Packages.FormulaPacketClosure source)
    (X : Endpoint source) (i : Fin (X.d+1)) (order : leadingOrder X i 1) :
    Reached source fun W =>
      ∃ (C : Segment X X W) (l : ℕ) (dim : W.n = l+1)
        (nz : ¬ (X.slots i).core.tree.array.IsZero) (plain : C.Plain) (same : W.n = X.n),
        (Layout.plainOrdinary C plain same.symm).Regular ∧ W.b = 0 ∧
        Instruction.adjust ∉ C.changes.flatMap Change.instructions ∧
        (∀ q ∈ C.changes, q.Structural) ∧
        (∀ x ∈ W.field.core.realDomain,
          X.history.value (X.division i nz) (C.input x) =
            x (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))) := by
  obtain ⟨Tag,M,K,N,d,G,c,Y,A,H,C,l,dim,nz,plain,same,regular,base,adjust,structural,read,_,_⟩ :=
    order_one_regular_block_with_back calculus X i order
  exact H.endpoint.reached _ ⟨C,l,dim,nz,plain,same,regular,base,adjust,structural,read⟩

#print axioms order_one_regular_block_with_back

#print axioms order_one_regular_block

end Hilbert16.CleanRoom.InductionCases
