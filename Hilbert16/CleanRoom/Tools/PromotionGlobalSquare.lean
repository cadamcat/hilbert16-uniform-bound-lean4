import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.Tools.PromotionBackwardJacobian
import Hilbert16.CleanRoom.Tools.PromotionGlobalLayout
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.FlagSequences.LinearReduction
/-! # The physical square map through a corrected promotion

The local lifted layout and the global layout use the same
independent variables. The physical square returns the original
ordinary inputs, and the regular back reading gives the local
square on the same admitted room. Its derivative transfers the
local inverse bound to the global square.
Source: `05-elimination.tex:184–201,334–381,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k r loss : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X U I₀ I E : Endpoint source} {G : Segment X I₀ I} {V : Segment U I E}
  (M : Layout V 0 r)

/-- Append the fixed original free coordinates to the physical
square output. Its ordinary block has no exogenous variables. -/
def backSquareInput (X : Endpoint source) (free : Space X.k) (z : Space (X.n+0)) : Space (X.n+X.k) :=
  Fin.append (fun j : Fin X.n => z (Fin.castAdd 0 j)) free

/-- The linear part of this affine append map does not depend on
its fixed free inputs. -/
def backSquareLinear (X : Endpoint source) : Space (X.n+0) →L[ℝ] Space (X.n+X.k) :=
  ContinuousLinearMap.pi (fun i => Fin.addCases
    (fun j => ContinuousLinearMap.proj (Fin.castAdd 0 j)) (fun _ => 0) i)

theorem backSquareInput_derivative (free : Space X.k) (z : Space (X.n+0)) :
    HasFDerivAt (backSquareInput X free) (backSquareLinear X) z := by
  have eq : backSquareInput X free = fun x => backSquareLinear X x + Fin.append (0 : Space X.n) free := by
    funext x j
    induction j using Fin.addCases with
    | left j => simp [backSquareInput,backSquareLinear]
    | right j => simp [backSquareInput,backSquareLinear]
  rw [eq]
  exact (backSquareLinear X).hasFDerivAt.add_const _

/-- At fixed old free inputs the regular ordinary back reading
returns the local square in its own coordinate type. -/
def backSquare (back : Space (X.n+X.k) → Space U.n) (free : Space X.k) :
    Space (X.n+0) → Space (U.n+0) :=
  spaceCongr (Nat.add_zero U.n).symm ∘ back ∘ backSquareInput X free

set_option maxHeartbeats 2600000 in
/-- Exact ordinary readout on the global admitted square room. -/
theorem prependPhysical_square_back_on_final (trace : G.AddedTrace V.retention) (dim : X.n = U.n) (free : X.k = U.k)
    (oldFree : ∀ j : Fin X.k, (G.extend V.suffix).oldFree j = V.oldFree (Fin.cast free j))
    (hits : (G.extend V.suffix).Hits) (localHits : V.Hits)
    (B : Segment X X U)
    (map : ∀ x ∈ E.field.core.realDomain, G.input (V.atStart x) = B.input (V.input x))
    (back : Space (X.n+X.k) → Space U.n)
    (backRead : ∀ x ∈ U.field.core.realDomain, back (B.input x) = U.field.ordinaryInput x)
    (a : ℕ) (z : Space (X.n+0)) (inside : z ∈ (M.prependPhysical trace dim free oldFree).domain a) :
    M.square a (spaceCongr (congrArg (·+0) dim) z) =
      backSquare back (X.field.freeInput (X.anchors.point ((G.extend V.suffix).index a)))
        ((M.prependPhysical trace dim free oldFree).square a z) := by
  let C := G.extend V.suffix
  let N := M.prependPhysical trace dim free oldFree
  let t := spaceCongr (congrArg (·+0) dim) z
  let x := N.assemble a z
  have hx : x ∈ E.field.core.realDomain := inside
  have assembly : x = M.assemble a t := M.prependPhysical_assemble trace dim free oldFree hits localHits a z
  have actual : C.input x = B.input (V.input x) := by
    rw [Segment.extend_input,Function.comp_apply]
    exact map _ hx
  have freeAt (j : Fin X.k) : X.field.freeInput (C.input x) j =
      X.field.freeInput (X.anchors.point (C.index a)) j := by
    rw [hits.explicit _ hx]
    change x (Fin.natAdd E.n (C.oldFree j)) = _
    rw [← N.old]
    change N.assemble a z (N.perm (Fin.natAdd (X.n+0) j)) = _
    simp [Layout.assemble]
    rfl
  have allInput : backSquareInput X (X.field.freeInput (X.anchors.point (C.index a))) (N.square a z) = C.input x := by
    funext j
    induction j using Fin.addCases with
    | left j => simp only [backSquareInput,Fin.append_left,Layout.square,Layout.physical]; rfl
    | right j =>
      rw [backSquareInput,Fin.append_right]
      exact (freeAt j).symm
  change M.square a t = backSquare back (X.field.freeInput (X.anchors.point (C.index a))) (N.square a z)
  unfold backSquare
  rw [Function.comp_apply,Function.comp_apply,allInput,actual,backRead _ (localHits.inside hx),assembly]
  funext j
  induction j using Fin.addCases with
  | left j => simp only [Layout.square,Fin.append_left,Layout.physical,spaceCongr_apply]; rfl
  | right j => exact Fin.elim0 j

set_option maxHeartbeats 2600000 in
/-- Exact ordinary readout on the global admitted square room. -/
theorem prependPhysical_square_back (trace : G.AddedTrace V.retention) (dim : X.n = U.n) (free : X.k = U.k)
    (oldFree : ∀ j : Fin X.k, (G.extend V.suffix).oldFree j = V.oldFree (Fin.cast free j))
    (hits : (G.extend V.suffix).Hits) (localHits : V.Hits)
    (B : Segment X X U)
    (map : ∀ x ∈ I.field.core.realDomain, G.input x = B.input (V.retention.project x))
    (back : Space (X.n+X.k) → Space U.n)
    (backRead : ∀ x ∈ U.field.core.realDomain, back (B.input x) = U.field.ordinaryInput x)
    (a : ℕ) (z : Space (X.n+0)) (inside : z ∈ (M.prependPhysical trace dim free oldFree).domain a) :
    M.square a (spaceCongr (congrArg (·+0) dim) z) =
      backSquare back (X.field.freeInput (X.anchors.point ((G.extend V.suffix).index a)))
        ((M.prependPhysical trace dim free oldFree).square a z) := by
  apply M.prependPhysical_square_back_on_final trace dim free oldFree hits localHits B _ back backRead a z inside
  intro x hx
  exact map _ (V.earlier.inside _ hx)

set_option maxHeartbeats 2600000 in
/-- Transfer the local corrected Jacobian bound to the original
physical square after the retained-coordinate prefix. -/
theorem prependPhysical_jacobian_on_final (trace : G.AddedTrace V.retention) (dim : X.n = U.n) (free : X.k = U.k)
    (oldFree : ∀ j : Fin X.k, (G.extend V.suffix).oldFree j = V.oldFree (Fin.cast free j))
    (hits : (G.extend V.suffix).Hits) (localHits : V.Hits)
    (B : Segment X X U)
    (map : ∀ x ∈ E.field.core.realDomain, G.input (V.atStart x) = B.input (V.input x))
    (back : Space (X.n+X.k) → Space U.n)
    (backRead : ∀ x ∈ U.field.core.realDomain, back (B.input x) = U.field.ordinaryInput x)
    (backBound : ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop,
      DifferentiableAt ℝ back (X.anchors.point ((G.extend V.suffix).index i)) ∧
        ‖fderiv ℝ back (X.anchors.point ((G.extend V.suffix).index i))‖ ≤ K)
    (ρ : ℕ → ℝ) (jac : M.JacobianBound id M.anchor ρ loss) :
    (M.prependPhysical trace dim free oldFree).JacobianBound id
      (M.prependPhysical trace dim free oldFree).anchor ρ loss := by
  let C := G.extend V.suffix
  let N := M.prependPhysical trace dim free oldFree
  let e := spaceCongr (congrArg (·+0) dim)
  let localSquare := fun a => M.square a ∘ e
  let backMap := fun a => backSquare back (X.field.freeInput (X.anchors.point (C.index a)))
  have dom (a : ℕ) : N.anchor a ∈ N.domain a := by
    change N.assemble a (N.anchor a) ∈ E.field.core.realDomain
    rw [N.assemble_anchor hits a]
    exact E.anchors.admissible a
  have localDom (a : ℕ) : M.anchor a ∈ M.domain a := by
    change M.assemble a (M.anchor a) ∈ E.field.core.realDomain
    rw [M.assemble_anchor localHits a]
    exact E.anchors.admissible a
  have reading : ∀ᶠ a in atTop, localSquare a =ᶠ[𝓝 (N.anchor a)] backMap a ∘ N.square a := by
    refine Eventually.of_forall fun a => ?_
    filter_upwards [(N.domain_open a).mem_nhds (dom a)] with z hz
    exact M.prependPhysical_square_back_on_final trace dim free oldFree hits localHits B map back backRead a z hz
  have localCondition : ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop,
      (fderiv ℝ (localSquare a) (N.anchor a)).IsInvertible ∧
      ‖(fderiv ℝ (localSquare a) (N.anchor a)).inverse‖ ≤ K * (ρ a^loss)⁻¹ := by
    obtain ⟨K,hK,ev⟩ := jac
    refine ⟨(‖e.symm.toContinuousLinearMap‖+1)*K,by positivity,?_⟩
    filter_upwards [ev] with a ha
    have anchor := M.prependPhysical_anchor trace dim free oldFree a
    change e (N.anchor a) = M.anchor a at anchor
    have mder : HasFDerivAt (M.square a) (fderiv ℝ (M.square a) (M.anchor a)) (e (N.anchor a)) := by
      rw [anchor]
      exact (M.square_differentiable (localDom a)).hasFDerivAt
    have eq := (mder.comp (N.anchor a) e.toContinuousLinearMap.hasFDerivAt).fderiv
    change fderiv ℝ (localSquare a) (N.anchor a) = _ at eq
    rw [eq]
    have inv := ha.1.comp (ContinuousLinearMap.isInvertible_equiv (f := e))
    refine ⟨inv,?_⟩
    rw [ContinuousLinearMap.IsInvertible.inverse_comp_of_right (ContinuousLinearMap.isInvertible_equiv (f := e)),ContinuousLinearMap.inverse_equiv]
    calc
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖(fderiv ℝ (M.square a) (M.anchor a)).inverse‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖e.symm.toContinuousLinearMap‖+1) * (K * (ρ a^loss)⁻¹) :=
        mul_le_mul (le_add_of_nonneg_right zero_le_one) ha.2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨K,hK,uniform⟩ := backBound
  let f := spaceCongr (Nat.add_zero U.n).symm
  let D := backSquareLinear X
  have backUniform : ∃ B' : ℝ, 0 < B' ∧ ∀ᶠ a in atTop,
      DifferentiableAt ℝ (backMap a) (N.square a (N.anchor a)) ∧
        ‖fderiv ℝ (backMap a) (N.square a (N.anchor a))‖ ≤ B' := by
    refine ⟨‖f.toContinuousLinearMap‖*K*‖D‖+1,by positivity,?_⟩
    filter_upwards [uniform] with a hb
    let z := N.square a (N.anchor a)
    let free' := X.field.freeInput (X.anchors.point (C.index a))
    have input : backSquareInput X free' z = X.anchors.point (C.index a) := by
      funext j
      induction j using Fin.addCases with
      | left j =>
        simp only [backSquareInput,Fin.append_left,z,Layout.square,Layout.physical]
        rw [N.assemble_anchor hits a,hits.exact_hit]
        rfl
      | right j =>
        rw [backSquareInput,Fin.append_right]
        rfl
    have d₁ := backSquareInput_derivative free' z
    have d₂ : HasFDerivAt back (fderiv ℝ back (X.anchors.point (C.index a))) (backSquareInput X free' z) := by
      rw [input]
      exact hb.1.hasFDerivAt
    have d₃ := f.toContinuousLinearMap.hasFDerivAt.comp z (d₂.comp z d₁)
    change HasFDerivAt (backMap a) _ z at d₃
    refine ⟨d₃.differentiableAt,?_⟩
    change ‖fderiv ℝ (backMap a) z‖ ≤ _
    rw [d₃.fderiv]
    calc
      _ ≤ ‖f.toContinuousLinearMap‖ * ‖(fderiv ℝ back (X.anchors.point (C.index a))) ∘L D‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖f.toContinuousLinearMap‖*(‖fderiv ℝ back (X.anchors.point (C.index a))‖*‖D‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖f.toContinuousLinearMap‖*(K*‖D‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb.2 (norm_nonneg _)) (norm_nonneg _)
      _ ≤ _ := by rw [← mul_assoc]; exact le_add_of_nonneg_right zero_le_one
  exact physical_inverse_of_local_reading N.square localSquare backMap N.anchor ρ
    (Eventually.of_forall fun a => N.square_differentiable (dom a)) reading backUniform localCondition

set_option maxHeartbeats 2600000 in
/-- Transfer the local corrected Jacobian bound to the original
physical square after the retained-coordinate prefix. -/
theorem prependPhysical_jacobian (trace : G.AddedTrace V.retention) (dim : X.n = U.n) (free : X.k = U.k)
    (oldFree : ∀ j : Fin X.k, (G.extend V.suffix).oldFree j = V.oldFree (Fin.cast free j))
    (hits : (G.extend V.suffix).Hits) (localHits : V.Hits)
    (B : Segment X X U)
    (map : ∀ x ∈ I.field.core.realDomain, G.input x = B.input (V.retention.project x))
    (back : Space (X.n+X.k) → Space U.n)
    (backRead : ∀ x ∈ U.field.core.realDomain, back (B.input x) = U.field.ordinaryInput x)
    (backBound : ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop,
      DifferentiableAt ℝ back (X.anchors.point ((G.extend V.suffix).index i)) ∧
        ‖fderiv ℝ back (X.anchors.point ((G.extend V.suffix).index i))‖ ≤ K)
    (ρ : ℕ → ℝ) (jac : M.JacobianBound id M.anchor ρ loss) :
    (M.prependPhysical trace dim free oldFree).JacobianBound id
      (M.prependPhysical trace dim free oldFree).anchor ρ loss := by
  apply M.prependPhysical_jacobian_on_final trace dim free oldFree hits localHits B _ back backRead backBound ρ jac
  intro x hx
  exact map _ (V.earlier.inside _ hx)

#print axioms prependPhysical_square_back_on_final
#print axioms prependPhysical_square_back
#print axioms prependPhysical_jacobian_on_final
#print axioms prependPhysical_jacobian

end Hilbert16.CleanRoom.Layout
