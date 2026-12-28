import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveChronology
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.Tools.PhysicalPositiveJets
import Hilbert16.CleanRoom.Tools.PlainLayoutReading
import Hilbert16.CleanRoom.Tools.PlainTerminalProfile
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RegularAffineJacobian
import Hilbert16.CleanRoom.Tools.RegularAxisMap
import Hilbert16.CleanRoom.Tools.RegularRetainedPlaces
import Hilbert16.CleanRoom.Tools.UniformPositiveDerivativeSegments
import Hilbert16.CleanRoom.TrackPrefix
/-! # The uniform Jacobian bound of the physical regular prefix -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Function Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y W Z : Endpoint source}
  {i : Fin (X.d+1)} {p : ℕ} {z : Fin Y.n}

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected original regular chart has a uniformly invertible
ordinary square. This follows from the actual defining derivative
coordinate, the retained independent readings, and the affine
normalization preceding them. -/
theorem physical_prefix_jacobian (C : Segment X X W) (plain : C.Plain) (hits : C.Hits)
    (dim : W.n=X.n) (ax : axis X i p Y z) (prior : Y.Earlier W)
    (sec : SectionOf W Z)
    (equation : ∀ x ∈ W.field.core.realDomain,
      ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
        (Y.inputAt W prior x) = x sec.transverseIndex)
    (retained : ∀ i : Fin (Y.n+Y.k), i ≠ Fin.castAdd Y.k z →
      ∃ j : Fin (W.n+W.k), j ≠ sec.transverseIndex ∧
        InputPlace.ofIndex j = InputPlace.ofIndex i ∧ ∀ x, Y.inputAt W prior x i = x j) :
    (C.plain_layout plain dim).JacobianBound id (C.plain_layout plain dim).anchor (fun _ => 1) 0 := by
  let L := C.plain_layout plain dim
  let F₀ := ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
  let ξ := Fin.cast ax.2.1 z
  have transverse : sec.transverseIndex =
      Fin.castAdd W.k (Fin.cast dim.symm ξ) := by
    unfold SectionOf.transverseIndex
    apply congrArg (Fin.castAdd W.k)
    apply Fin.ext
    have d : W.n=Z.n+1 := sec.1
    have last := ax.2.2.2.1
    have dimY := ax.2.1
    simp only [ξ,Fin.val_cast,Fin.val_last]
    omega
  obtain ⟨c,A,affine⟩ := ax.ordinary_affine_read
  let a₀ := c-A.symm X.b
  let A₀ := A.symm.toContinuousLinearMap
  let σ : Space X.n →L[ℝ] Space Y.n := coordinateSelector (𝕜 := ℝ) (Fin.cast ax.2.1)
  let inject : Space Y.n →L[ℝ] Space (Y.n+Y.k) :=
    (appendCoordinates Y.n Y.k).toContinuousLinearEquiv.toContinuousLinearMap ∘L inl ℝ (Space Y.n) (Space Y.k)
  let B₀ := inject ∘L σ ∘L A₀
  let y (a : ℕ) := Y.inputAt W prior (W.anchors.point a)
  let b₀ (a : ℕ) := Fin.append (σ a₀) (Y.field.freeInput (y a))
  have pack (a : ℕ) (u : Space X.n) :
      b₀ a + B₀ u = Fin.append (σ (a₀+A₀ u)) (Y.field.freeInput (y a)) := by
    funext j
    induction j using Fin.addCases with
    | left j =>
      simp only [b₀,B₀,inject,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,
        Pi.add_apply,Fin.append_left,map_add]
      change σ a₀ j + Fin.append (σ (A₀ u)) (0 : Space Y.k) (Fin.castAdd Y.k j) = _
      rw [Fin.append_left]
    | right j =>
      simp only [b₀,B₀,inject,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,
        Pi.add_apply,Fin.append_right]
      change Y.field.freeInput (y a) j + Fin.append (σ (A₀ u)) (0 : Space Y.k) (Fin.natAdd Y.n j) = _
      rw [Fin.append_right,Pi.zero_apply,add_zero]
  have physical_map (x : Space (W.n+W.k)) :
      C.input x = X.inputAt Y ax.1 (Y.inputAt W prior x) := by
    rw [plain.input]
    exact congrFun (Endpoint.inputAt_trans ax.1 prior) x
  have freeRead (a : ℕ) (u : Space X.n) :
      Y.field.freeInput (Y.inputAt W prior (L.assemble a u)) = Y.field.freeInput (y a) := by
    obtain ⟨eq,read⟩ := Endpoint.inputAt_free prior
    funext j
    obtain ⟨l,rfl⟩ := (finCongr eq.symm).surjective j
    change Y.inputAt W prior (L.assemble a u) (Fin.natAdd Y.n (Fin.cast eq.symm l)) =
      Y.inputAt W prior (W.anchors.point a) (Fin.natAdd Y.n (Fin.cast eq.symm l))
    rw [read,read,C.plain_layout_assemble plain dim hits,Fin.append_right]
    rfl
  have ordinaryRead (a : ℕ) (u : Space X.n) :
      a₀+A₀ (L.square a u) = fun j =>
        Y.inputAt W prior (L.assemble a u) (Fin.castAdd Y.k (Fin.cast ax.2.1.symm j)) := by
    rw [C.plain_layout_square plain dim,physical_map,affine]
    simp only [a₀,A₀,ContinuousLinearEquiv.coe_coe,affineOrdinaryMap,map_add,map_sub,
      ContinuousLinearEquiv.symm_apply_apply]
    abel
  have inputRead (a : ℕ) (u : Space X.n) :
      b₀ a + B₀ (L.square a u) = Y.inputAt W prior (L.assemble a u) := by
    rw [pack,ordinaryRead]
    funext j
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      change Y.inputAt W prior (L.assemble a u)
        (Fin.castAdd Y.k (Fin.cast ax.2.1.symm (Fin.cast ax.2.1 j))) = _
      rw [Fin.cast_cast,Fin.cast_eq_self]
    | right j =>
      rw [Fin.append_right,← freeRead]
      rfl
  have centerRead (a : ℕ) : b₀ a+B₀ (L.square a (L.anchor a)) = y a := by
    rw [inputRead,L.assemble_anchor hits]
  let f : Y.Expression := .base (Fin.last Y.d)
  let word := List.replicate (p-1) (Fin.castAdd Y.k z)
  have F_read : ambientJet word (Y.history.value f) = F₀ := rfl
  have inside : ∀ᶠ a in atTop, y a ∈ Y.field.core.realDomain :=
    Eventually.of_forall fun a => prior.inside _ (W.anchors.admissible a)
  obtain ⟨K,hK,bounded⟩ := Y.history.positive_derivative_jets_tracking f rfl (Y.history.positive _) word 1 prior.tracks_anchors inside
  rw [F_read] at bounded
  let K' := max ‖A₀‖ (K * ‖B₀‖) + 1
  refine ⟨K',by positivity,?_⟩
  filter_upwards [bounded] with a ha
  have adm : L.anchor a ∈ L.domain a := by
    change L.assemble a (L.anchor a) ∈ W.field.core.realDomain
    rw [L.assemble_anchor hits]
    exact W.anchors.admissible a
  have localInverse : (fun u : Space X.n => fun j =>
      if j=ξ then F₀ (b₀ a+B₀ (L.square a u)) else (a₀+A₀ (L.square a u)) j)
      =ᶠ[𝓝 (L.anchor a)] id := by
    filter_upwards [(L.domain_open a).mem_nhds adm] with u hu
    funext j
    by_cases eq : j=ξ
    · subst j
      rw [if_pos rfl,inputRead]
      change ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
        (Y.inputAt W prior (L.assemble a u)) = u ξ
      change L.assemble a u ∈ W.field.core.realDomain at hu
      rw [equation _ hu,transverse,C.plain_layout_assemble plain dim hits,Fin.append_left,
        Fin.cast_cast,Fin.cast_eq_self]
    · rw [if_neg eq,ordinaryRead]
      change Y.inputAt W prior (L.assemble a u) (Fin.castAdd Y.k (Fin.cast ax.2.1.symm j)) = u j
      have ne : Fin.castAdd Y.k (Fin.cast ax.2.1.symm j) ≠ Fin.castAdd Y.k z := by
        intro h
        apply eq
        apply Fin.ext
        exact congrArg (fun q : Fin (Y.n+Y.k) => q.val) h
      obtain ⟨l,_,place,read⟩ := retained _ ne
      have slot : l=Fin.castAdd W.k (Fin.cast dim.symm j) := by
        apply InputPlace.ofIndex_injective
        rw [place,InputPlace.ofIndex_left,InputPlace.ofIndex_left]
        rfl
      rw [read,slot,C.plain_layout_assemble plain dim hits,Fin.append_left,Fin.cast_cast,Fin.cast_eq_self]
  have hFDiff : DifferentiableAt ℝ F₀ (b₀ a+B₀ (L.square a (L.anchor a))) := by
    rw [centerRead]
    exact ha.1.differentiableAt
  have hBound : ‖fderiv ℝ F₀ (b₀ a+B₀ (L.square a (L.anchor a)))‖ ≤ K := by
    rw [centerRead,← norm_iteratedFDeriv_one]
    exact ha.2 1 le_rfl
  obtain ⟨inv,size⟩ := regular_affine_inverse_jacobian (L.square a) F₀ ξ (L.anchor a) A₀ B₀ a₀ (b₀ a) K
    (L.square_differentiable adm) hFDiff hBound localInverse
  refine ⟨inv,?_⟩
  simpa only [id_eq,one_pow,inv_one,mul_one] using size.trans (le_add_of_nonneg_right one_pos.le)

#print axioms physical_prefix_jacobian

end Hilbert16.CleanRoom.InductionCases
