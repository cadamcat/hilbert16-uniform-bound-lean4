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
import Hilbert16.CleanRoom.Tools.BoundedSquareComposition
import Hilbert16.CleanRoom.Tools.FullOrdinaryLayout
import Hilbert16.CleanRoom.Tools.PhysicalPrefixHits
import Hilbert16.CleanRoom.Tools.RegularPrefixLayout
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # The square composition with a full-dimensional regular prefix -/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology
open ContinuousLinearMap

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} {C : Segment X I E} {r : ℕ}

namespace InductionCases

variable {J D W : Endpoint source}
  (B : Segment X I W) {rr a r' : ℕ} (upper : Layout B 0 rr)
  (S : Segment W J D) (V : Segment X E D)
  (L : Layout S 0 a) (M : Layout V 0 r')
  (dim : W.n=X.n) (surj : Function.Surjective B.oldFree) (Bhits : B.Hits)

include dim surj Bhits

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- An exact composed physical map gives the square-map germ of
the two actual lower and upper squares. The intervening linear
map is the ordinary coordinate permutation of the calibrated
prefix. The input reordering compares the two final layouts. -/
theorem square_composition_of_dimension (hits : S.Hits) (hitV : V.Hits)
    (map : ∀ x ∈ D.field.core.realDomain, V.input x = B.input (S.input x))
    (R : Space (X.n+0) →L[ℝ] Space (W.n+0))
    (assemble : ∀ t z, M.assemble t z = L.assemble t (R z)) :
    ∃ (Q : Space (W.n+0) →L[ℝ] Space (X.n+0)), Q.IsInvertible ∧ ‖Q.inverse‖ ≤ 1 ∧
      ∀ t, R (M.anchor t) = L.anchor t ∧ Q (L.square t (L.anchor t)) = upper.anchor (S.index t) ∧
        M.square t =ᶠ[𝓝 (M.anchor t)] upper.square (S.index t) ∘ Q ∘ L.square t ∘ R := by
  obtain ⟨Q,Qi,inv,inverse,_,norm,readQ⟩ := upper.ordinary_reindex surj dim
  have norm' : ‖Q.inverse‖ ≤ 1 := inverse.symm ▸ norm
  refine ⟨Q,inv,norm',?_⟩
  intro t
  have anchorEq : R (M.anchor t) = L.anchor t := by
    apply L.assemble_injective t
    rw [← assemble,M.assemble_anchor hitV,L.assemble_anchor hits]
  have intermediate {z : Space (W.n+0)} (inside : z ∈ L.domain t) :
      upper.assemble (S.index t) (Q (L.square t z)) = S.input (L.assemble t z) := by
    rw [L.square_full_input hits t z inside]
    have read : Q (L.square t z) = fun j => L.square t z (upper.ordinaryPerm surj dim j) := by
      funext j
      exact readQ _ j
    rw [read,upper.assemble_ordinary_reindex surj dim Bhits]
  have lowerInside : L.anchor t ∈ L.domain t := by
    change L.assemble t (L.anchor t) ∈ D.field.core.realDomain
    rw [L.assemble_anchor hits]
    exact D.anchors.admissible t
  have center : Q (L.square t (L.anchor t)) = upper.anchor (S.index t) := by
    apply upper.assemble_injective (S.index t)
    rw [intermediate lowerInside,L.assemble_anchor hits,hits.exact_hit,upper.assemble_anchor Bhits]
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
      X.field.ordinaryInput (B.input (upper.assemble (S.index t) (Q (L.square t (R z))))) j
    rw [map _ hz,assemble,intermediate onLower]
  | right j => exact Fin.elim0 j


set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse Jacobian loss of the composed square is the sum of
its two original losses. Both changes of ordinary coordinate order
have inverse operator norm at most one. -/
theorem jacobian_composition_of_uniform (hits : S.Hits) (hitV : V.Hits)
    (map : ∀ x ∈ D.field.core.realDomain, V.input x = B.input (S.input x))
    (R : Space (X.n+0) →L[ℝ] Space (W.n+0)) (invR : R.IsInvertible) (normR : ‖R.inverse‖ ≤ 1)
    (assemble : ∀ t z, M.assemble t z = L.assemble t (R z))
    (clock : V.index = B.index ∘ S.index)
    {v : ℕ} (ρ : ℕ → ℝ)
    (first : upper.JacobianBound id upper.anchor (fun _ => 1) 0)
    (second : L.JacobianBound id L.anchor ρ v) :
    M.JacobianBound id M.anchor ρ v := by
  obtain ⟨Q,invQ,normQ,germs⟩ := square_composition_of_dimension B upper S V L M dim surj Bhits hits hitV map R assemble
  obtain ⟨K,hK,upperBound⟩ := first
  obtain ⟨K',hK',lower⟩ := second
  refine ⟨K*K',mul_pos hK hK',?_⟩
  filter_upwards [hits.strict.tendsto_atTop.eventually upperBound,lower] with t top lower
  let F₁ := fderiv ℝ (upper.square (S.index t)) (upper.anchor (S.index t))
  let F₂ := fderiv ℝ (L.square t) (L.anchor t)
  let η := ρ t
  have bound₁ : ‖F₁.inverse‖ ≤ K := by simpa using top.2
  have bound₂ : ‖F₂.inverse‖ ≤ K' * (η^v)⁻¹ := lower.2
  have inv₁ : F₁.IsInvertible := top.1
  have inv₂ : F₂.IsInvertible := lower.1
  obtain ⟨anchor,center,germ⟩ := germs t
  have derivative₂ : HasFDerivAt (L.square t) F₂ (R (M.anchor t)) := by
    rw [anchor]
    apply DifferentiableAt.hasFDerivAt
    apply L.square_differentiable
    change L.assemble t (L.anchor t) ∈ D.field.core.realDomain
    rw [L.assemble_anchor hits]
    exact D.anchors.admissible t
  have derivative₁ : HasFDerivAt (upper.square (S.index t)) F₁
      (Q (L.square t (R (M.anchor t)))) := by
    rw [anchor,center]
    apply DifferentiableAt.hasFDerivAt
    apply upper.square_differentiable
    change upper.assemble (S.index t) (upper.anchor (S.index t)) ∈ W.field.core.realDomain
    rw [upper.assemble_anchor Bhits]
    exact W.anchors.admissible _
  have diff := derivative₁.comp (M.anchor t) (Q.hasFDerivAt.comp (M.anchor t)
    (derivative₂.comp (M.anchor t) R.hasFDerivAt))
  have actual : fderiv ℝ (M.square t) (M.anchor t) = F₁ ∘L (Q ∘L (F₂ ∘L R)) :=
    (diff.congr_of_eventuallyEq germ).fderiv
  change (fderiv ℝ (M.square t) (M.anchor t)).IsInvertible ∧
    ‖(fderiv ℝ (M.square t) (M.anchor t)).inverse‖ ≤ K*K'*(η^v)⁻¹
  rw [actual]
  refine ⟨inv₁.comp (invQ.comp (inv₂.comp invR)),?_⟩
  rw [inv₁.inverse_comp_of_left,invQ.inverse_comp_of_left,inv₂.inverse_comp_of_left]
  calc
    _ ≤ ‖((R.inverse ∘L F₂.inverse) ∘L Q.inverse)‖ * ‖F₁.inverse‖ := opNorm_comp_le _ _
    _ ≤ ‖(R.inverse ∘L F₂.inverse)‖ * ‖Q.inverse‖ * ‖F₁.inverse‖ :=
      mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖R.inverse‖ * ‖F₂.inverse‖ * ‖Q.inverse‖ * ‖F₁.inverse‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ 1 * (K' * (η^v)⁻¹) * 1 * K := by
      have h : 0 ≤ K' * (η^v)⁻¹ := (norm_nonneg _).trans bound₂
      apply mul_le_mul ?_ bound₁ (norm_nonneg _) (mul_nonneg (mul_nonneg zero_le_one h) zero_le_one)
      apply mul_le_mul ?_ normQ (norm_nonneg _) (mul_nonneg zero_le_one h)
      exact mul_le_mul normR bound₂ (norm_nonneg _) zero_le_one
    _ = K*K'*(η^v)⁻¹ := by ring


#print axioms square_composition_of_dimension
#print axioms jacobian_composition_of_uniform

end InductionCases
end Hilbert16.CleanRoom

/-! # Exact composition of the physical square maps

The regular prefix changes only the physical coordinates of the
original fixed-free problem. At a fixed original physical input its
intermediate physical input is fixed as well. The suffix's exogenous
and record readings remain the same. Source:
`05-elimination.tex:943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y J K E : Endpoint source} {B : Segment X X Y} {C : Segment X J K} {S : Segment Y K E}
  {M : Layout S e r} {L : Layout (C.extend S.suffix) e r}

/-- The selected physical map of the unaugmented regular prefix,
with the suffix's exogenous coordinates appended unchanged. -/
def prefixSquare (B : Segment X X Y) (S : Segment Y K E) (a : ℕ) (u : Space (Y.n+e)) : Space (X.n+e) :=
  Fin.append (X.field.ordinaryInput (B.input (Fin.append (sourceBlock u)
    (Y.field.freeInput (Y.anchors.point (S.index a)))))) (unknownBlock u)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The independent inputs are identical in both layouts after
identifying their dimension-preserving physical blocks. The actual
whole-history square is therefore the physical prefix map composed
with the suffix square. -/
theorem square_of_regular_prefix (physical : B.Hits) (plain : B.Plain)
    (ordinary : X.n=Y.n) (free : X.k=Y.k) (perm : HEq L.perm M.perm)
    (clock : (C.extend S.suffix).index = B.index ∘ S.index)
    (map : ∀ x ∈ E.field.core.realDomain, (C.extend S.suffix).input x = B.input (S.input x))
    (hits : S.Hits) (a : ℕ) (u : Space (X.n+e)) (inside : u ∈ L.domain a) :
    let v : Space (Y.n+e) := u ∘ Fin.cast (congrArg (·+e) ordinary).symm
    L.assemble a u = M.assemble a v ∧ v ∈ M.domain a ∧
      L.square a u = prefixSquare (e := e) B S a (M.square a v) := by
  rcases X with ⟨TagX,MX,KX,NX,dX,FX,bX,YX,AX,HX⟩
  rcases Y with ⟨TagY,MY,KY,NY,dY,FY,bY,YY,AY,HY⟩
  change NX=NY at ordinary
  change KX=KY at free
  subst NY KY
  change L.assemble a u = M.assemble a u ∧ u ∈ M.domain a ∧
    L.square a u = prefixSquare (e := e) B S a (M.square a u)
  have same := eq_of_heq perm
  have fixed : (fun j : Fin KX => AX.point ((C.extend S.suffix).index a) (Fin.natAdd NX j)) =
      (fun j : Fin KX => AY.point (S.index a) (Fin.natAdd NX j)) := by
    funext j
    have read := physical.explicit (AY.point (S.index a)) (AY.admissible _) j
    rw [plain.oldFree] at read
    change B.input (AY.point (S.index a)) (Fin.natAdd NX j) =
      AY.point (S.index a) (Fin.natAdd NX (Fin.cast B.sameFree j)) at read
    rw [Fin.cast_eq_self] at read
    have hit := congrFun (physical.exact_hit (S.index a)) (Fin.natAdd NX j)
    rw [clock,Function.comp_apply]
    exact hit.symm.trans read
  have assembled : L.assemble a u = M.assemble a u := by
    funext j
    change Fin.append u (fun j : Fin KX => AX.point ((C.extend S.suffix).index a) (Fin.natAdd NX j))
        (L.perm.symm j) = Fin.append u (fun j : Fin KX => AY.point (S.index a) (Fin.natAdd NX j)) (M.perm.symm j)
    rw [fixed,same]
  have admit : u ∈ M.domain a := by
    change M.assemble a u ∈ E.field.core.realDomain
    rw [← assembled]
    exact inside
  refine ⟨assembled,admit,?_⟩
  unfold Layout.square Layout.physical prefixSquare
  rw [assembled,map _ admit]
  let x := S.input (M.assemble a u)
  have split : Fin.append (sourceBlock x) (fun j : Fin KX => AY.point (S.index a) (Fin.natAdd NX j)) = x := by
    funext j
    induction j using Fin.addCases with
    | left j => simp only [Fin.append_left,sourceBlock]
    | right j =>
      simp only [Fin.append_right]
      have explicit := hits.explicit (M.assemble a u) admit j
      change x (Fin.natAdd NX j) = M.assemble a u (Fin.natAdd E.n (S.oldFree j)) at explicit
      rw [← M.old,Layout.assemble,Equiv.symm_apply_apply,Fin.append_right] at explicit
      exact explicit.symm
  have cut : sourceBlock (Fin.append (sourceBlock x) (unknownBlock (a := NX) u)) = sourceBlock (e := KX) x := by
    funext j
    simp only [sourceBlock,Fin.append_left]
  have exo : unknownBlock (Fin.append (sourceBlock (e := KX) x) (unknownBlock (a := NX) u)) = unknownBlock (a := NX) u := by
    funext j
    simp only [unknownBlock,Fin.append_right]
  change Fin.append (sourceBlock (e := KX) (B.input x)) (unknownBlock (a := NX) u) =
    Fin.append (sourceBlock (e := KX) (B.input (Fin.append
      (sourceBlock (Fin.append (sourceBlock (e := KX) x) (unknownBlock (a := NX) u)))
      (fun j : Fin KX => AY.point (S.index a) (Fin.natAdd NX j)))))
      (unknownBlock (Fin.append (sourceBlock (e := KX) x) (unknownBlock (a := NX) u)))
  rw [cut,split,exo]

#print axioms square_of_regular_prefix

end Hilbert16.CleanRoom.Layout
