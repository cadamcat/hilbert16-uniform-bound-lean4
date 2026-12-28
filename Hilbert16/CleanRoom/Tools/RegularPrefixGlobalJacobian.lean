import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.Tools.PromotionBackwardJacobian
import Hilbert16.CleanRoom.Tools.RegularPrefixBackJacobian
import Hilbert16.CleanRoom.Tools.RegularPrefixDifferential
import Hilbert16.CleanRoom.Tools.RegularPrefixSquare
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # The whole square inverse loss through a regular physical prefix

The regular back reading recovers the intermediate independent
physical inputs from the original physical outputs. Exogenous
inputs are unchanged. The bounded derivative of this reading
therefore transfers the fixed suffix inverse loss to the entire
calculation. Source: `05-elimination.tex:184–201,943–968`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y J K E : Endpoint source} {B : Segment X X Y} {C : Segment X J K} {S : Segment Y K E}
  {M : Layout S e r} {L : Layout (C.extend S.suffix) e r} {ρ : ℕ → ℝ} {loss : ℕ}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The suffix's prescribed inverse loss is valid for the global
square whenever its actual regular physical prefix has a bounded
back reading on the selected original hits. -/
theorem jacobian_of_regular_prefix (physical : B.Hits) (plain : B.Plain)
    (ordinary : X.n=Y.n) (free : X.k=Y.k) (perm : HEq L.perm M.perm)
    (clock : (C.extend S.suffix).index = B.index ∘ S.index)
    (map : ∀ x ∈ E.field.core.realDomain, (C.extend S.suffix).input x = B.input (S.input x))
    (hits : S.Hits) (global : (C.extend S.suffix).Hits)
    (back : Space (X.n+X.k) → Space Y.n)
    (backRead : ∀ x ∈ Y.field.core.realDomain, back (B.input x) = Y.field.ordinaryInput x)
    (backBound : ∃ K : ℝ, 0<K ∧ ∀ᶠ i in atTop,
      DifferentiableAt ℝ back (X.anchors.point ((C.extend S.suffix).index i)) ∧
        ‖fderiv ℝ back (X.anchors.point ((C.extend S.suffix).index i))‖ ≤ K)
    (jac : M.JacobianBound id M.anchor ρ loss) :
    L.JacobianBound id L.anchor ρ loss := by
  rcases X with ⟨TagX,MX,KX,NX,dX,FX,bX,YX,AX,HX⟩
  rcases Y with ⟨TagY,MY,KY,NY,dY,FY,bY,YY,AY,HY⟩
  change NX=NY at ordinary
  change KX=KY at free
  subst NY KY
  have same := eq_of_heq perm
  have anchor : L.anchor = M.anchor := by
    funext a j
    change E.anchors.point a (L.perm (Fin.castAdd KX j)) = E.anchors.point a (M.perm (Fin.castAdd KX j))
    rw [same]
  let originalFree := fun a (j : Fin KX) => AX.point ((C.extend S.suffix).index a) (Fin.natAdd NX j)
  let backMap := fun a => retainedBack (e := e) back (originalFree a)
  have dom (a : ℕ) : L.anchor a ∈ L.domain a := by
    change L.assemble a (L.anchor a) ∈ E.field.core.realDomain
    rw [L.assemble_anchor global a]
    exact E.anchors.admissible a
  have backEquation (a : ℕ) (z : Space (NX+e)) (inside : z ∈ L.domain a) :
      M.square a z = backMap a (L.square a z) := by
    have read := square_of_regular_prefix (L := L) (M := M) physical plain rfl rfl perm clock map hits a z inside
    have input := L.assembled_physical_input global a inside
    have actual := map (L.assemble a z) inside
    change Fin.append (sourceBlock (L.square a z)) (originalFree a) = (C.extend S.suffix).input (L.assemble a z) at input
    have exo : unknownBlock (L.square a z) = unknownBlock z := by
      funext j
      simp only [Layout.square,unknownBlock,Fin.append_right]
    change M.square a z = Fin.append (back (Fin.append (sourceBlock (L.square a z)) (originalFree a)))
      (unknownBlock (L.square a z))
    rw [input,actual,read.1,backRead _ (hits.inside read.2.1),exo]
    rfl
  have reading : ∀ᶠ a in atTop, M.square a =ᶠ[𝓝 (L.anchor a)] backMap a ∘ L.square a := by
    refine Eventually.of_forall fun a => ?_
    filter_upwards [(L.domain_open a).mem_nhds (dom a)] with z hz
    exact backEquation a z hz
  have smooth : ∀ᶠ a in atTop, DifferentiableAt ℝ (L.square a) (L.anchor a) :=
    Eventually.of_forall fun a => L.square_differentiable (dom a)
  have uniform : ∃ K : ℝ, 0<K ∧ ∀ᶠ a in atTop,
      DifferentiableAt ℝ (backMap a) (L.square a (L.anchor a)) ∧
      ‖fderiv ℝ (backMap a) (L.square a (L.anchor a))‖ ≤ K := by
    obtain ⟨K,hK,bound⟩ := backBound
    refine ⟨K+1,by positivity,?_⟩
    filter_upwards [bound] with a ha
    have input := L.assembled_physical_input global a (dom a)
    change Fin.append (sourceBlock (L.square a (L.anchor a))) (originalFree a) =
      (C.extend S.suffix).input (L.assemble a (L.anchor a)) at input
    rw [L.assemble_anchor global a,global.exact_hit a] at input
    obtain ⟨diff,norm⟩ := retainedBack_derivative back (originalFree a) (L.square a (L.anchor a)) (input.symm ▸ ha.1)
    have normAt : ‖fderiv ℝ back (Fin.append (sourceBlock (L.square a (L.anchor a))) (originalFree a))‖ ≤ K := by
      rw [input]
      exact ha.2
    exact ⟨diff,norm.trans (add_le_add normAt le_rfl)⟩
  have cond : ∃ K : ℝ, 0<K ∧ ∀ᶠ a in atTop,
      (fderiv ℝ (M.square a) (L.anchor a)).IsInvertible ∧
        ‖(fderiv ℝ (M.square a) (L.anchor a)).inverse‖ ≤ K*(ρ a^loss)⁻¹ := by
    simpa only [JacobianBound,id_eq,anchor] using jac
  exact physical_inverse_of_local_reading L.square M.square backMap L.anchor ρ smooth reading uniform cond

#print axioms jacobian_of_regular_prefix

end Hilbert16.CleanRoom.Layout
