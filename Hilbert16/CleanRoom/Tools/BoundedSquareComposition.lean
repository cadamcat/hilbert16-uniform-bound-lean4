import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StartBounds
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.BoundedTerminalRoom
import Hilbert16.CleanRoom.Tools.FullOrdinaryLayout
import Hilbert16.CleanRoom.Tools.RecursionOrder
/-! # The square map on the composed bounded-order calculation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology
open ContinuousLinearMap

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} {C : Segment X I E} {r : ℕ}

namespace Layout

variable (L : Layout C 0 r)

/-- The active source coordinates can be read from the assembled
point, so the assembly is injective at each fixed free tuple. -/
theorem assemble_injective (a : ℕ) : Function.Injective (L.assemble a) := by
  intro z w eq
  funext j
  have read := congrFun eq (L.perm (Fin.castAdd X.k j))
  simpa only [Layout.assemble,Equiv.symm_apply_apply,Fin.append_left] using read

/-- In a square with no exogenous inputs its value and the fixed
original free coordinates reconstruct the full physical output. -/
theorem square_full_input (hits : C.Hits) (a : ℕ) (z : Space (X.n+0)) (inside : z ∈ L.domain a) :
    C.input (L.assemble a z) = Fin.append (sourceBlock (L.square a z))
      (X.field.freeInput (X.anchors.point (C.index a))) := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    change L.physical a z j = sourceBlock (L.square a z) j
    simp only [sourceBlock,Layout.square,Fin.append_left]
  | right j =>
    rw [Fin.append_right]
    change X.field.freeInput (C.input (L.assemble a z)) j = _
    rw [hits.explicit _ inside]
    change L.assemble a z (Fin.natAdd E.n (C.oldFree j)) = _
    rw [L.assemble_free a z (L.anchor a),L.assemble_anchor hits]
    exact (hits.explicit _ (E.anchors.admissible a) j).symm.trans
      (congrArg (fun x => X.field.freeInput x j) (hits.exact_hit a))

end Layout

namespace InductionCases

variable {i : Fin (X.d+1)} {p : ℕ} {mode : Mode}
  (B : BoundedPrefix X i p mode) {J I' D : Endpoint source}
  (S : Segment B.E J D) (V : Segment X I' D)
  {a r' : ℕ} (L : Layout S 0 a) (M : Layout V 0 r')

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- An exact composed physical map gives the square-map germ of
the two actual lower and upper squares. The intervening linear
map is the ordinary coordinate permutation of the calibrated
prefix. The input reordering compares the two final layouts. -/
theorem BoundedPrefix.square_composition (hits : S.Hits) (hitV : V.Hits)
    (map : ∀ x ∈ D.field.core.realDomain, V.input x = B.segment.input (S.input x))
    (R : Space (X.n+0) →L[ℝ] Space (B.E.n+0))
    (assemble : ∀ t z, M.assemble t z = L.assemble t (R z)) :
    ∃ (Q : Space (B.E.n+0) →L[ℝ] Space (X.n+0)), Q.IsInvertible ∧ ‖Q.inverse‖ ≤ 1 ∧
      ∀ t, R (M.anchor t) = L.anchor t ∧ Q (L.square t (L.anchor t)) = B.layout.anchor (S.index t) ∧
        M.square t =ᶠ[𝓝 (M.anchor t)] B.layout.square (S.index t) ∘ Q ∘ L.square t ∘ R := by
  obtain ⟨Q,Qi,inv,inverse,_,norm,readQ⟩ := B.layout.ordinary_reindex B.oldFree_surjective B.dimension
  have norm' : ‖Q.inverse‖ ≤ 1 := inverse.symm ▸ norm
  refine ⟨Q,inv,norm',?_⟩
  intro t
  have anchorEq : R (M.anchor t) = L.anchor t := by
    apply L.assemble_injective t
    rw [← assemble,M.assemble_anchor hitV,L.assemble_anchor hits]
  have intermediate {z : Space (B.E.n+0)} (inside : z ∈ L.domain t) :
      B.layout.assemble (S.index t) (Q (L.square t z)) = S.input (L.assemble t z) := by
    rw [L.square_full_input hits t z inside]
    have read : Q (L.square t z) = fun j => L.square t z (B.layout.ordinaryPerm B.oldFree_surjective B.dimension j) := by
      funext j
      exact readQ _ j
    rw [read,B.layout.assemble_ordinary_reindex B.oldFree_surjective B.dimension B.regular.1]
  have lowerInside : L.anchor t ∈ L.domain t := by
    change L.assemble t (L.anchor t) ∈ D.field.core.realDomain
    rw [L.assemble_anchor hits]
    exact D.anchors.admissible t
  have center : Q (L.square t (L.anchor t)) = B.layout.anchor (S.index t) := by
    apply B.layout.assemble_injective (S.index t)
    rw [intermediate lowerInside,L.assemble_anchor hits,hits.exact_hit,B.layout.assemble_anchor B.regular.1]
  refine ⟨anchorEq,center,?_⟩
  have upperInside : M.anchor t ∈ M.domain t := by
    change M.assemble t (M.anchor t) ∈ D.field.core.realDomain
    rw [M.assemble_anchor hitV]
    exact D.anchors.admissible t
  filter_upwards [(M.domain_open t).mem_nhds upperInside] with z hz
  have onLower : R z ∈ L.domain t := by
    change L.assemble t (R z) ∈ D.field.core.realDomain
    rw [← assemble]
    exact hz
  funext j
  induction j using Fin.addCases with
  | left j =>
    simp only [Function.comp_apply,Layout.square,Fin.append_left]
    change X.field.ordinaryInput (V.input (M.assemble t z)) j =
      X.field.ordinaryInput (B.segment.input (B.layout.assemble (S.index t) (Q (L.square t (R z))))) j
    rw [map _ hz,assemble,intermediate onLower]
  | right j => exact Fin.elim0 j


set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse Jacobian loss of the composed square is the sum of
its two original losses. Both changes of ordinary coordinate order
have inverse operator norm at most one. -/
theorem BoundedPrefix.jacobian_composition (hits : S.Hits) (hitV : V.Hits)
    (map : ∀ x ∈ D.field.core.realDomain, V.input x = B.segment.input (S.input x))
    (R : Space (X.n+0) →L[ℝ] Space (B.E.n+0)) (invR : R.IsInvertible) (normR : ‖R.inverse‖ ≤ 1)
    (assemble : ∀ t z, M.assemble t z = L.assemble t (R z))
    (clock : V.index = B.segment.index ∘ S.index)
    {u v : ℕ}
    (first : B.layout.JacobianBound id B.layout.anchor
      (B.segment.hitScale (fun a => min 1 |X.samples i (B.segment.clock a)|)) u)
    (second : L.JacobianBound id L.anchor (V.hitScale (fun a => min 1 |X.samples i (V.clock a)|)) v) :
    M.JacobianBound id M.anchor (V.hitScale (fun a => min 1 |X.samples i (V.clock a)|)) (u+v) := by
  obtain ⟨Q,invQ,normQ,germs⟩ := B.square_composition S V L M hits hitV map R assemble
  obtain ⟨K,hK,upper⟩ := first
  obtain ⟨K',hK',lower⟩ := second
  refine ⟨K*K',mul_pos hK hK',?_⟩
  filter_upwards [hits.strict.tendsto_atTop.eventually upper,lower] with t upper lower
  let F₁ := fderiv ℝ (B.layout.square (S.index t)) (B.layout.anchor (S.index t))
  let F₂ := fderiv ℝ (L.square t) (L.anchor t)
  let η := V.hitScale (fun a => min 1 |X.samples i (V.clock a)|) t
  have width : B.segment.hitScale (fun a => min 1 |X.samples i (B.segment.clock a)|) (S.index t) = η := by
    change min 1 |X.samples i (B.segment.index (S.index t))| = min 1 |X.samples i (V.index t)|
    rw [clock]
    rfl
  have nonneg : 0 ≤ η := le_min zero_le_one (abs_nonneg _)
  have bound₁ : ‖F₁.inverse‖ ≤ K * (η^u)⁻¹ := by
    change ‖F₁.inverse‖ ≤ K * (η^u)⁻¹
    rw [← width]
    exact upper.2
  have bound₂ : ‖F₂.inverse‖ ≤ K' * (η^v)⁻¹ := lower.2
  have inv₁ : F₁.IsInvertible := upper.1
  have inv₂ : F₂.IsInvertible := lower.1
  obtain ⟨anchor,center,germ⟩ := germs t
  have derivative₂ : HasFDerivAt (L.square t) F₂ (R (M.anchor t)) := by
    rw [anchor]
    apply DifferentiableAt.hasFDerivAt
    apply L.square_differentiable
    change L.assemble t (L.anchor t) ∈ D.field.core.realDomain
    rw [L.assemble_anchor hits]
    exact D.anchors.admissible t
  have derivative₁ : HasFDerivAt (B.layout.square (S.index t)) F₁
      (Q (L.square t (R (M.anchor t)))) := by
    rw [anchor,center]
    apply DifferentiableAt.hasFDerivAt
    apply B.layout.square_differentiable
    change B.layout.assemble (S.index t) (B.layout.anchor (S.index t)) ∈ B.E.field.core.realDomain
    rw [B.layout.assemble_anchor B.regular.1]
    exact B.E.anchors.admissible _
  have diff := derivative₁.comp (M.anchor t) (Q.hasFDerivAt.comp (M.anchor t)
    (derivative₂.comp (M.anchor t) R.hasFDerivAt))
  have actual : fderiv ℝ (M.square t) (M.anchor t) = F₁ ∘L (Q ∘L (F₂ ∘L R)) :=
    (diff.congr_of_eventuallyEq germ).fderiv
  change (fderiv ℝ (M.square t) (M.anchor t)).IsInvertible ∧
    ‖(fderiv ℝ (M.square t) (M.anchor t)).inverse‖ ≤ K*K'*(η^(u+v))⁻¹
  rw [actual]
  refine ⟨inv₁.comp (invQ.comp (inv₂.comp invR)),?_⟩
  rw [inv₁.inverse_comp_of_left,invQ.inverse_comp_of_left,inv₂.inverse_comp_of_left]
  calc
    _ ≤ ‖((R.inverse ∘L F₂.inverse) ∘L Q.inverse)‖ * ‖F₁.inverse‖ := opNorm_comp_le _ _
    _ ≤ ‖(R.inverse ∘L F₂.inverse)‖ * ‖Q.inverse‖ * ‖F₁.inverse‖ :=
      mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖R.inverse‖ * ‖F₂.inverse‖ * ‖Q.inverse‖ * ‖F₁.inverse‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ 1 * (K' * (η^v)⁻¹) * 1 * (K * (η^u)⁻¹) := by
      gcongr <;> positivity
    _ = K*K'*(η^(u+v))⁻¹ := by rw [pow_add,mul_inv]; ring

#print axioms BoundedPrefix.jacobian_composition

#print axioms Layout.assemble_injective
#print axioms Layout.square_full_input
#print axioms BoundedPrefix.square_composition

end InductionCases
end Hilbert16.CleanRoom
