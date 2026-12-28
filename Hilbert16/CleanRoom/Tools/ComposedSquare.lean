import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StableAdjustment
import Hilbert16.CleanRoom.Tools.BlockTriangularInverse
/-! # The square of a completed prefix followed by a response

The moving coordinates of a completed prefix are the ordinary coordinates and
the added free coordinates of its final chart. A response of that chart moves
the ordinary coordinates and holds every free coordinate of the chart fixed.
In the composed calculation the added free coordinates of the prefix move as
well. Its square is the square of the prefix after a map which keeps these
coordinates and moves the ordinary ones by the square of the response plus a
term in the added free coordinates. The inverse Jacobian of the composed square
has a power bound when both squares have one and the response moves its physical
output by a power of the scale in its added free coordinates.
Source: `05-elimination.tex:84–98,495–526,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Layout

variable {X I E : Endpoint source} {C : Segment X I E} {r : ℕ} (L : Layout C 0 r)

/-- A moving coordinate of the layout which is an ordinary coordinate of the chart. -/
def OrdinaryRow (i : Fin (X.n+0)) : Prop := (L.perm (Fin.castAdd X.k i)).val < E.n

instance (i : Fin (X.n+0)) : Decidable (L.OrdinaryRow i) := Nat.decLt _ _

/-- Every ordinary coordinate of the chart is a moving coordinate of the layout. -/
theorem ordinaryRow_lt (i₀ : Fin (E.n+0)) : (L.perm.symm ⟨i₀.val,by omega⟩).val < X.n+0 := by
  by_contra h
  push_neg at h
  have big := (L.perm.symm ⟨i₀.val,by omega⟩).isLt
  have eq : L.perm.symm ⟨i₀.val,by omega⟩ =
      Fin.natAdd (X.n+0) ⟨(L.perm.symm ⟨i₀.val,by omega⟩).val - (X.n+0),by omega⟩ :=
    Fin.ext (by simp only [Fin.val_natAdd,Fin.val_mk]; omega)
  have back := congrArg L.perm eq
  rw [Equiv.apply_symm_apply,L.old] at back
  have val := congrArg Fin.val back
  rw [Fin.val_natAdd] at val
  have := i₀.isLt
  change i₀.val = E.n + _ at val
  omega

/-- The moving coordinate at an ordinary coordinate of the chart. -/
def ordinaryRowAt (i₀ : Fin (E.n+0)) : Fin (X.n+0) :=
  ⟨(L.perm.symm ⟨i₀.val,by omega⟩).val,L.ordinaryRow_lt i₀⟩

theorem perm_ordinaryRowAt (i₀ : Fin (E.n+0)) :
    L.perm (Fin.castAdd X.k (L.ordinaryRowAt i₀)) = ⟨i₀.val,by omega⟩ := by
  have eq : Fin.castAdd X.k (L.ordinaryRowAt i₀) = L.perm.symm ⟨i₀.val,by omega⟩ := Fin.ext rfl
  rw [eq,Equiv.apply_symm_apply]

theorem ordinaryRow_ordinaryRowAt (i₀ : Fin (E.n+0)) : L.OrdinaryRow (L.ordinaryRowAt i₀) := by
  unfold OrdinaryRow
  rw [L.perm_ordinaryRowAt]
  exact i₀.isLt

theorem ordinaryRowAt_row (i : Fin (X.n+0)) (h : L.OrdinaryRow i) :
    L.ordinaryRowAt ⟨(L.perm (Fin.castAdd X.k i)).val,h⟩ = i := by
  apply Fin.ext
  change (L.perm.symm ⟨(L.perm (Fin.castAdd X.k i)).val,_⟩).val = i.val
  have eq : (⟨(L.perm (Fin.castAdd X.k i)).val,by omega⟩ : Fin (E.n+E.k)) = L.perm (Fin.castAdd X.k i) :=
    Fin.ext rfl
  rw [eq,Equiv.symm_apply_apply]
  rfl

/-- The free coordinate of the chart at a moving coordinate which is not ordinary. -/
def freeRowAt (i : Fin (X.n+0)) (h : ¬ L.OrdinaryRow i) : Fin E.k :=
  ⟨(L.perm (Fin.castAdd X.k i)).val - E.n,by
    have := (L.perm (Fin.castAdd X.k i)).isLt
    unfold OrdinaryRow at h
    omega⟩

theorem perm_freeRowAt (i : Fin (X.n+0)) (h : ¬ L.OrdinaryRow i) :
    L.perm (Fin.castAdd X.k i) = Fin.natAdd E.n (L.freeRowAt i h) := by
  apply Fin.ext
  rw [Fin.val_natAdd]
  unfold OrdinaryRow at h
  change _ = E.n + ((L.perm (Fin.castAdd X.k i)).val - E.n)
  omega

/-- Such a free coordinate is added by the prefix. -/
theorem freeRowAt_added (i : Fin (X.n+0)) (h : ¬ L.OrdinaryRow i) : L.freeRowAt i h ∉ range C.oldFree := by
  rintro ⟨j,hj⟩
  have eq : L.perm (Fin.castAdd X.k i) = L.perm (Fin.natAdd (X.n+0) j) := by
    rw [L.perm_freeRowAt i h,L.old,hj]
  have val := congrArg Fin.val (L.perm.injective eq)
  rw [Fin.val_castAdd,Fin.val_natAdd] at val
  have := i.isLt
  omega

/-- Read the moving coordinates at the ordinary coordinates of the chart. -/
def rowRead : Space (X.n+0) →L[ℝ] Space (E.n+0) := coordinateSelector (𝕜 := ℝ) L.ordinaryRowAt

/-- Place a vector of ordinary coordinates of the chart at its moving coordinates. -/
def rowPlace : Space (E.n+0) →L[ℝ] Space (X.n+0) :=
  ContinuousLinearMap.pi fun i =>
    if h : L.OrdinaryRow i then ContinuousLinearMap.proj ⟨(L.perm (Fin.castAdd X.k i)).val,h⟩ else 0

/-- Keep the moving coordinates which are added free coordinates of the chart. -/
def rowKeep : Space (X.n+0) →L[ℝ] Space (X.n+0) :=
  ContinuousLinearMap.pi fun i => if L.OrdinaryRow i then 0 else ContinuousLinearMap.proj i

theorem rowRead_apply (v : Space (X.n+0)) (i₀ : Fin (E.n+0)) : L.rowRead v i₀ = v (L.ordinaryRowAt i₀) := rfl

theorem rowPlace_apply (u : Space (E.n+0)) (i : Fin (X.n+0)) :
    L.rowPlace u i = if h : L.OrdinaryRow i then u ⟨(L.perm (Fin.castAdd X.k i)).val,h⟩ else 0 := by
  unfold rowPlace
  by_cases h : L.OrdinaryRow i <;> simp [h]

theorem rowKeep_apply (v : Space (X.n+0)) (i : Fin (X.n+0)) :
    L.rowKeep v i = if L.OrdinaryRow i then 0 else v i := by
  unfold rowKeep
  by_cases h : L.OrdinaryRow i <;> simp [h]

theorem rowRead_place (u : Space (E.n+0)) : L.rowRead (L.rowPlace u) = u := by
  funext i₀
  rw [rowRead_apply,rowPlace_apply,dif_pos (L.ordinaryRow_ordinaryRowAt i₀)]
  congr 1
  apply Fin.ext
  change (L.perm (Fin.castAdd X.k (L.ordinaryRowAt i₀))).val = i₀.val
  rw [L.perm_ordinaryRowAt]

theorem rowRead_keep (v : Space (X.n+0)) : L.rowRead (L.rowKeep v) = 0 := by
  funext i₀
  rw [rowRead_apply,rowKeep_apply,if_pos (L.ordinaryRow_ordinaryRowAt i₀)]
  rfl

theorem rowKeep_place (u : Space (E.n+0)) : L.rowKeep (L.rowPlace u) = 0 := by
  funext i
  rw [rowKeep_apply,rowPlace_apply]
  by_cases h : L.OrdinaryRow i
  · rw [if_pos h]
    rfl
  · rw [if_neg h,dif_neg h]
    rfl

theorem rowKeep_keep (v : Space (X.n+0)) : L.rowKeep (L.rowKeep v) = L.rowKeep v := by
  funext i
  rw [rowKeep_apply,rowKeep_apply]
  by_cases h : L.OrdinaryRow i <;> simp [h]

theorem rowSplit (v : Space (X.n+0)) : L.rowPlace (L.rowRead v) + L.rowKeep v = v := by
  funext i
  rw [Pi.add_apply,rowPlace_apply,rowKeep_apply]
  by_cases h : L.OrdinaryRow i
  · rw [dif_pos h,if_pos h,add_zero,rowRead_apply,L.ordinaryRowAt_row i h]
  · rw [dif_neg h,if_neg h,zero_add]

private theorem selector_norm_le {a d : ℕ} (f : Fin d → Fin a) :
    ‖coordinateSelector (𝕜 := ℝ) f‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul,pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro j
  exact norm_le_pi_norm x (f j)

theorem rowRead_norm : ‖L.rowRead‖ ≤ 1 := selector_norm_le _

theorem rowPlace_norm : ‖L.rowPlace‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul,pi_norm_le_iff_of_nonneg (norm_nonneg u)]
  intro i
  rw [rowPlace_apply]
  by_cases h : L.OrdinaryRow i
  · rw [dif_pos h]
    exact norm_le_pi_norm u _
  · rw [dif_neg h,norm_zero]
    exact norm_nonneg u

theorem rowKeep_norm : ‖L.rowKeep‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul,pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro i
  rw [rowKeep_apply]
  by_cases h : L.OrdinaryRow i
  · rw [if_pos h,norm_zero]
    exact norm_nonneg v
  · rw [if_neg h]
    exact norm_le_pi_norm v i

#print axioms rowSplit

end Layout

/-- The moving coordinates of the prefix read off the composed input. -/
def composedThrough {X I E I' D J : Endpoint source} {C : Segment X I E} {V : Segment X J D} {r r' : ℕ}
    (S : Segment E I' D) (L : Layout C 0 r) (M : Layout V 0 r') (t : ℕ) (z : Space (X.n+0)) : Space (X.n+0) :=
  coordinateSelector (𝕜 := ℝ) (fun i : Fin (X.n+0) => L.perm (Fin.castAdd X.k i)) (S.input (M.assemble t z))

section composed

variable {X I E I' D J : Endpoint source}
  {C : Segment X I E} {S : Segment E I' D} {V : Segment X J D} {r r' r'' : ℕ}
  (L : Layout C 0 r) (L' : Layout S 0 r') (M : Layout V 0 r'')

variable {L L' M}

set_option backward.isDefEq.respectTransparency false in
/-- On the room of the composed chart the prefix assembles the response's input
from the moving coordinates read off it. -/
theorem assemble_composedThrough (hitsS : S.Hits) (clock : V.index = C.index ∘ S.index)
    (perm : ∀ j, M.perm j = L'.perm (Fin.cast (by omega) (L.perm j)))
    (t : ℕ) (z : Space (X.n+0)) (inside : M.assemble t z ∈ D.field.core.realDomain) :
    L.assemble (S.index t) (composedThrough S L M t z) = S.input (M.assemble t z) := by
  funext p
  obtain ⟨p,rfl⟩ := L.perm.surjective p
  induction p using Fin.addCases with
  | left i =>
    simp only [Layout.assemble,Equiv.symm_apply_apply,Fin.append_left]
    rfl
  | right j =>
    simp only [Layout.assemble,Equiv.symm_apply_apply,Fin.append_right]
    rw [L.old]
    have read := hitsS.explicit _ inside (C.oldFree j)
    change S.input (M.assemble t z) (Fin.natAdd E.n (C.oldFree j)) = _ at read
    rw [read]
    have position : M.perm (Fin.natAdd (X.n+0) j) = Fin.natAdd D.n (S.oldFree (C.oldFree j)) := by
      rw [perm,L.old]
      have cast : (Fin.cast (by omega) (Fin.natAdd E.n (C.oldFree j)) : Fin (E.n+0+E.k)) =
          Fin.natAdd (E.n+0) (C.oldFree j) := Fin.ext rfl
      rw [cast,L'.old]
    change X.field.freeInput (X.anchors.point (C.index (S.index t))) j =
      M.assemble t z (Fin.natAdd D.n (S.oldFree (C.oldFree j)))
    rw [← position]
    simp only [Layout.assemble,Equiv.symm_apply_apply,Fin.append_right]
    rw [clock]
    rfl

#print axioms assemble_composedThrough

set_option backward.isDefEq.respectTransparency false in
/-- Near the hits the composed square is the square of the prefix after the
moving coordinates read off the composed input.
Source: `05-elimination.tex:84–98,793–816`. -/
theorem composed_square_germ (hitsS : S.Hits) (hitsV : V.Hits)
    (map : ∀ x ∈ D.field.core.realDomain, V.input x = C.input (S.input x))
    (clock : V.index = C.index ∘ S.index)
    (perm : ∀ j, M.perm j = L'.perm (Fin.cast (by omega) (L.perm j))) (t : ℕ) :
    M.square t =ᶠ[𝓝 (M.anchor t)] L.square (S.index t) ∘ composedThrough S L M t := by
  have inside : M.anchor t ∈ M.domain t := by
    change M.assemble t (M.anchor t) ∈ D.field.core.realDomain
    rw [M.assemble_anchor hitsV]
    exact D.anchors.admissible t
  filter_upwards [(M.domain_open t).mem_nhds inside] with z hz
  have through := assemble_composedThrough hitsS clock perm t z hz
  funext j
  induction j using Fin.addCases with
  | left j =>
    simp only [Function.comp_apply,Layout.square,Fin.append_left]
    change X.field.ordinaryInput (V.input (M.assemble t z)) j =
      X.field.ordinaryInput (C.input (L.assemble (S.index t) (composedThrough S L M t z))) j
    rw [through,map _ hz]
  | right j => exact Fin.elim0 j

theorem composedThrough_anchor (hitsS : S.Hits) (hitsV : V.Hits) (t : ℕ) :
    composedThrough S L M t (M.anchor t) = L.anchor (S.index t) := by
  funext i
  change S.input (M.assemble t (M.anchor t)) (L.perm (Fin.castAdd X.k i)) =
    E.anchors.point (S.index t) (L.perm (Fin.castAdd X.k i))
  rw [M.assemble_anchor hitsV,hitsS.exact_hit]

theorem composedThrough_hasFDerivAt (hitsS : S.Hits) (hitsV : V.Hits) (t : ℕ) :
    HasFDerivAt (composedThrough S L M t)
      ((coordinateSelector (𝕜 := ℝ) (fun i : Fin (X.n+0) => L.perm (Fin.castAdd X.k i))).comp
        ((fderiv ℝ S.input (D.anchors.point t)).comp M.assembleLinear)) (M.anchor t) := by
  have inner : HasFDerivAt (M.assemble t) M.assembleLinear (M.anchor t) := by
    have eq : M.assemble t = fun z => M.assemble t 0 + M.assembleLinear z := funext (M.assemble_affine t)
    rw [eq]
    exact M.assembleLinear.hasFDerivAt.const_add _
  have outer : HasFDerivAt S.input (fderiv ℝ S.input (D.anchors.point t)) (M.assemble t (M.anchor t)) := by
    rw [M.assemble_anchor hitsV]
    exact (hitsS.analytic _ (D.anchors.admissible t)).differentiableAt.hasFDerivAt
  exact (coordinateSelector (𝕜 := ℝ) (fun i : Fin (X.n+0) => L.perm (Fin.castAdd X.k i))).hasFDerivAt.comp _
    (outer.comp _ inner)

/-- The derivative of the response's input in a free coordinate of its start
is that free coordinate of the final chart. -/
theorem input_free_derivative (hitsS : S.Hits) (t : ℕ) (j : Fin E.k) (y : Space (D.n+D.k)) :
    (fderiv ℝ S.input (D.anchors.point t)) y (Fin.natAdd E.n j) = y (Fin.natAdd D.n (S.oldFree j)) := by
  have hd : HasFDerivAt S.input (fderiv ℝ S.input (D.anchors.point t)) (D.anchors.point t) :=
    (hitsS.analytic _ (D.anchors.admissible t)).differentiableAt.hasFDerivAt
  have h₁ : HasFDerivAt (fun x => S.input x (Fin.natAdd E.n j))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (E.n+E.k) => ℝ) (Fin.natAdd E.n j)).comp
        (fderiv ℝ S.input (D.anchors.point t))) (D.anchors.point t) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (E.n+E.k) => ℝ) (Fin.natAdd E.n j)).hasFDerivAt.comp _ hd
  have near : (fun x : Space (D.n+D.k) => x (Fin.natAdd D.n (S.oldFree j))) =ᶠ[𝓝 (D.anchors.point t)]
      (fun x => S.input x (Fin.natAdd E.n j)) := by
    filter_upwards [D.field.core.realDomain_open.mem_nhds (D.anchors.admissible t)] with x hx
    exact (hitsS.explicit x hx j).symm
  have h₂ : HasFDerivAt (fun x : Space (D.n+D.k) => x (Fin.natAdd D.n (S.oldFree j)))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (D.n+D.k) => ℝ) (Fin.natAdd D.n (S.oldFree j)))
      (D.anchors.point t) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (D.n+D.k) => ℝ) (Fin.natAdd D.n (S.oldFree j))).hasFDerivAt
  have eq := (h₁.congr_of_eventuallyEq near).unique h₂
  exact congrArg (fun f => f y) eq

set_option backward.isDefEq.respectTransparency false in
/-- The composed layout places a free coordinate added by the prefix where the
response keeps that free coordinate. -/
theorem perm_free_row (perm : ∀ j, M.perm j = L'.perm (Fin.cast (by omega) (L.perm j)))
    (i : Fin (X.n+0)) (h : ¬ L.OrdinaryRow i) :
    M.perm (Fin.castAdd X.k i) = Fin.natAdd D.n (S.oldFree (L.freeRowAt i h)) := by
  rw [perm,← L'.old]
  congr 1
  apply Fin.ext
  simp only [Fin.val_cast,L.perm_freeRowAt i h,Fin.val_natAdd]
  omega

set_option backward.isDefEq.respectTransparency false in
theorem perm_ordinary_row (perm : ∀ j, M.perm j = L'.perm (Fin.cast (by omega) (L.perm j)))
    (i₀ : Fin (E.n+0)) :
    M.perm (Fin.castAdd X.k (L.ordinaryRowAt i₀)) = L'.perm (Fin.castAdd E.k i₀) := by
  rw [perm]
  congr 1
  apply Fin.ext
  simp only [Fin.val_cast,L.perm_ordinaryRowAt,Fin.val_castAdd]

set_option backward.isDefEq.respectTransparency false in
/-- The response's moving coordinates are the prefix's ordinary rows of the
composed layout. -/
theorem assembleLinear_rowPlace (perm : ∀ j, M.perm j = L'.perm (Fin.cast (by omega) (L.perm j)))
    (w : Space (E.n+0)) : M.assembleLinear (L.rowPlace w) = L'.assembleLinear w := by
  funext p
  obtain ⟨p,rfl⟩ := L'.perm.surjective p
  induction p using Fin.addCases with
  | left i₀ =>
    have rhs : L'.assembleLinear w (L'.perm (Fin.castAdd E.k i₀)) = w i₀ := by
      simp [Layout.assembleLinear]
    rw [rhs,← perm_ordinary_row perm i₀]
    simp only [Layout.assembleLinear,ContinuousLinearMap.pi_apply,Equiv.symm_apply_apply,
      Fin.addCases_left,ContinuousLinearMap.proj_apply]
    exact congrFun (L.rowRead_place w) i₀
  | right j' =>
    have pos : M.perm (L.perm.symm (Fin.natAdd E.n j')) = L'.perm (Fin.natAdd (E.n+0) j') := by
      rw [perm]
      congr 1
      apply Fin.ext
      simp only [Fin.val_cast,Equiv.apply_symm_apply,Fin.val_natAdd]
      omega
    have rhs : L'.assembleLinear w (L'.perm (Fin.natAdd (E.n+0) j')) = 0 := by
      simp [Layout.assembleLinear]
    rw [rhs,← pos]
    simp only [Layout.assembleLinear,ContinuousLinearMap.pi_apply,Equiv.symm_apply_apply]
    obtain ⟨q,hq⟩ : ∃ q, q = L.perm.symm (Fin.natAdd E.n j') := ⟨_,rfl⟩
    rw [← hq]
    induction q using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left,ContinuousLinearMap.proj_apply]
      have back : L.perm (Fin.castAdd X.k i) = Fin.natAdd E.n j' := by rw [hq,Equiv.apply_symm_apply]
      have notRow : ¬ L.OrdinaryRow i := by
        unfold Layout.OrdinaryRow
        rw [back,Fin.val_natAdd]
        omega
      rw [L.rowPlace_apply,dif_neg notRow]
    | right j =>
      simp only [Fin.addCases_right]
      rfl

#print axioms composed_square_germ
#print axioms composedThrough_hasFDerivAt
#print axioms input_free_derivative
#print axioms assembleLinear_rowPlace

private theorem power_product {η K₁ K₂ K₃ x y : ℝ} {u v w : ℕ} (h0 : 0 < η) (h1 : η ≤ 1)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hxb : x ≤ K₂ * (η^v)⁻¹ * (1 + K₃ * (η^w)⁻¹) + 1) (hy : 0 ≤ y) (hyb : y ≤ K₁ * (η^u)⁻¹) :
    x * y ≤ K₁ * (K₂ * (1+K₃) + 1) * (η^(u+v+w))⁻¹ := by
  have one (p : ℕ) : 1 ≤ (η^p)⁻¹ := (one_le_inv₀ (pow_pos h0 p)).mpr (pow_le_one₀ h0.le h1)
  have split : (η^(u+v+w))⁻¹ = (η^u)⁻¹ * (η^v)⁻¹ * (η^w)⁻¹ := by
    rw [pow_add,pow_add,mul_inv,mul_inv]
  rw [split]
  have ha := one u
  have hb := one v
  have hc := one w
  have h₁ : K₂ * (η^v)⁻¹ ≤ K₂ * (η^v)⁻¹ * (η^w)⁻¹ := le_mul_of_one_le_right (by positivity) hc
  have h₂ : 1 ≤ (η^v)⁻¹ * (η^w)⁻¹ := one_le_mul_of_one_le_of_one_le hb hc
  have mid : K₂ * (η^v)⁻¹ * (1 + K₃ * (η^w)⁻¹) + 1 ≤ (K₂ * (1+K₃) + 1) * ((η^v)⁻¹ * (η^w)⁻¹) := by
    nlinarith [h₁,h₂]
  have pos : 0 ≤ K₁ * (η^u)⁻¹ := by positivity
  calc x * y ≤ (K₂ * (η^v)⁻¹ * (1 + K₃ * (η^w)⁻¹) + 1) * (K₁ * (η^u)⁻¹) :=
        mul_le_mul hxb hyb hy (by positivity)
    _ ≤ ((K₂ * (1+K₃) + 1) * ((η^v)⁻¹ * (η^w)⁻¹)) * (K₁ * (η^u)⁻¹) := mul_le_mul_of_nonneg_right mid pos
    _ = K₁ * (K₂ * (1+K₃) + 1) * ((η^u)⁻¹ * (η^v)⁻¹ * (η^w)⁻¹) := by ring

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The composed square has a power bound for its inverse Jacobian at the hits,
when the prefix and the response have one at the same scale and the response
moves its physical output by a power of the scale in its added free
coordinates. Source: `05-elimination.tex:84–98,495–526,793–816`. -/
theorem composed_jacobian (hitsC : C.Hits) (hitsS : S.Hits) (hitsV : V.Hits)
    (map : ∀ x ∈ D.field.core.realDomain, V.input x = C.input (S.input x))
    (clock : V.index = C.index ∘ S.index)
    (perm : ∀ j, M.perm j = L'.perm (Fin.cast (by omega) (L.perm j)))
    (η : ℕ → ℝ) (unit : ∀ᶠ t in atTop, 0 < η t ∧ η t ≤ 1) {u v : ℕ}
    (upper : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in atTop,
      (fderiv ℝ (L.square (S.index t)) (L.anchor (S.index t))).IsInvertible ∧
      ‖(fderiv ℝ (L.square (S.index t)) (L.anchor (S.index t))).inverse‖ ≤ K * (η t ^ u)⁻¹)
    (lower : L'.JacobianBound id L'.anchor η v)
    (forward : ∃ (K : ℝ) (power : ℕ), 0 < K ∧ ∀ᶠ t in atTop, ∀ y : Space (D.n+D.k),
      (∀ l, y l ≠ 0 → ∃ j : Fin E.k, l = Fin.natAdd D.n (S.oldFree j) ∧ j ∉ range E.oldFree) →
      ‖fderiv ℝ (fun x => E.field.ordinaryInput (S.input x)) (D.anchors.point t) y‖ ≤
        K * (η t ^ power)⁻¹ * ‖y‖) :
    ∃ loss : ℕ, M.JacobianBound id M.anchor η loss := by
  obtain ⟨K₁,hK₁,up⟩ := upper
  obtain ⟨K₂,hK₂,low⟩ := lower
  obtain ⟨K₃,pw,hK₃,fw⟩ := forward
  refine ⟨u+v+pw,K₁*(K₂*(1+K₃)+1),by positivity,?_⟩
  filter_upwards [up,low,fw,unit] with t hu hl hf hη
  have hl' : (fderiv ℝ (L'.square t) (L'.anchor t)).IsInvertible ∧
      ‖(fderiv ℝ (L'.square t) (L'.anchor t)).inverse‖ ≤ K₂ * (η t ^ v)⁻¹ := hl
  obtain ⟨Ad,hA⟩ : ∃ Ad, fderiv ℝ S.input (D.anchors.point t) = Ad := ⟨_,rfl⟩
  have dS : HasFDerivAt S.input Ad (D.anchors.point t) :=
    hA ▸ (hitsS.analytic _ (D.anchors.admissible t)).differentiableAt.hasFDerivAt
  have coord : ∀ (j : Fin E.k) (y : Space (D.n+D.k)), Ad y (Fin.natAdd E.n j) = y (Fin.natAdd D.n (S.oldFree j)) :=
    fun j y => hA ▸ input_free_derivative hitsS t j y
  let sel := coordinateSelector (𝕜 := ℝ) (fun i : Fin (X.n+0) => L.perm (Fin.castAdd X.k i))
  let ord : Space (E.n+E.k) →L[ℝ] Space (E.n+0) := coordinateSelector (𝕜 := ℝ) (Fin.castAdd E.k)
  obtain ⟨Tl,hT⟩ : ∃ Tl, sel.comp (Ad.comp M.assembleLinear) = Tl := ⟨_,rfl⟩
  obtain ⟨Q,hQ⟩ : ∃ Q, ord.comp (Ad.comp M.assembleLinear) = Q := ⟨_,rfl⟩
  have Tapp : ∀ w i, Tl w i = Ad (M.assembleLinear w) (L.perm (Fin.castAdd X.k i)) := by
    intro w i
    rw [← hT]
    rfl
  have Qapp : ∀ w (i₀ : Fin (E.n+0)), Q w i₀ = Ad (M.assembleLinear w) (Fin.castAdd E.k i₀) := by
    intro w i₀
    rw [← hQ]
    rfl
  -- the derivative of the composed square
  have dTh : HasFDerivAt (composedThrough S L M t) Tl (M.anchor t) := by
    have h := composedThrough_hasFDerivAt (L := L) (M := M) hitsS hitsV t
    rw [hA,hT] at h
    exact h
  have insideL : L.anchor (S.index t) ∈ L.domain (S.index t) := by
    change L.assemble (S.index t) (L.anchor (S.index t)) ∈ E.field.core.realDomain
    rw [L.assemble_anchor hitsC]
    exact E.anchors.admissible _
  have dL : HasFDerivAt (L.square (S.index t)) (fderiv ℝ (L.square (S.index t)) (L.anchor (S.index t)))
      (composedThrough S L M t (M.anchor t)) := by
    rw [composedThrough_anchor hitsS hitsV t]
    exact (L.square_differentiable insideL).hasFDerivAt
  have actual : fderiv ℝ (M.square t) (M.anchor t) =
      (fderiv ℝ (L.square (S.index t)) (L.anchor (S.index t))).comp Tl :=
    ((dL.comp _ dTh).congr_of_eventuallyEq (composed_square_germ hitsS hitsV map clock perm t)).fderiv
  -- the square of the response
  have dP : HasFDerivAt (L'.square t) (Q.comp L.rowPlace) (L'.anchor t) := by
    have eq : L'.square t = fun w => ord (S.input (L'.assemble t w)) := by
      funext w j
      induction j using Fin.addCases with
      | left j =>
        simp only [Layout.square,Fin.append_left]
        rfl
      | right j => exact Fin.elim0 j
    have inner : HasFDerivAt (L'.assemble t) L'.assembleLinear (L'.anchor t) := by
      have e2 : L'.assemble t = fun z => L'.assemble t 0 + L'.assembleLinear z :=
        funext (L'.assemble_affine t)
      rw [e2]
      exact L'.assembleLinear.hasFDerivAt.const_add _
    have outer : HasFDerivAt S.input Ad (L'.assemble t (L'.anchor t)) := by
      rw [L'.assemble_anchor hitsS]
      exact dS
    have comp := ord.hasFDerivAt.comp _ (outer.comp _ inner)
    have lin : ord.comp (Ad.comp L'.assembleLinear) = Q.comp L.rowPlace := by
      apply ContinuousLinearMap.ext
      intro w
      rw [← hQ]
      change ord (Ad (L'.assembleLinear w)) = ord (Ad (M.assembleLinear (L.rowPlace w)))
      rw [assembleLinear_rowPlace perm w]
    rw [eq,← lin]
    exact comp
  have hPd : fderiv ℝ (L'.square t) (L'.anchor t) = Q.comp L.rowPlace := dP.fderiv
  have invP : (Q.comp L.rowPlace).IsInvertible := hPd ▸ hl'.1
  have boundP : ‖(Q.comp L.rowPlace).inverse‖ ≤ K₂ * (η t ^ v)⁻¹ := hPd ▸ hl'.2
  -- the rows of the moving map
  have rowsT : ∀ w, L.rowRead (Tl w) = (Q.comp L.rowPlace) (L.rowRead w) + Q (L.rowKeep w) := by
    intro w
    have read : L.rowRead (Tl w) = Q w := by
      funext i₀
      rw [L.rowRead_apply,Tapp,Qapp,L.perm_ordinaryRowAt]
      rfl
    rw [read,ContinuousLinearMap.comp_apply,← map_add,L.rowSplit]
  have keptT : ∀ w, L.rowKeep (Tl w) = L.rowKeep w := by
    intro w
    funext i
    rw [L.rowKeep_apply,L.rowKeep_apply]
    by_cases h : L.OrdinaryRow i
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h,Tapp,L.perm_freeRowAt i h,coord,← perm_free_row perm i h]
      simp [Layout.assembleLinear]
  -- the coupling in the added free coordinates
  have hq : 0 ≤ K₃ * (η t ^ pw)⁻¹ := by
    have := hη.1
    positivity
  have coupling : ∀ w, ‖Q (L.rowKeep w)‖ ≤ K₃ * (η t ^ pw)⁻¹ * ‖w‖ := by
    intro w
    have support : ∀ l, M.assembleLinear (L.rowKeep w) l ≠ 0 →
        ∃ j : Fin E.k, l = Fin.natAdd D.n (S.oldFree j) ∧ j ∉ range E.oldFree := by
      intro l nz
      obtain ⟨l,rfl⟩ := M.perm.surjective l
      induction l using Fin.addCases with
      | left i =>
        by_cases h : L.OrdinaryRow i
        · exfalso
          apply nz
          simp only [Layout.assembleLinear,ContinuousLinearMap.pi_apply,Equiv.symm_apply_apply,
            Fin.addCases_left,ContinuousLinearMap.proj_apply]
          rw [L.rowKeep_apply,if_pos h]
        · refine ⟨L.freeRowAt i h,perm_free_row perm i h,?_⟩
          rintro ⟨r₀,hr⟩
          exact L.freeRowAt_added i h ⟨X.oldFree r₀,(C.retained_original r₀).trans hr⟩
      | right j =>
        exfalso
        apply nz
        simp only [Layout.assembleLinear,ContinuousLinearMap.pi_apply,Equiv.symm_apply_apply,
          Fin.addCases_right,ContinuousLinearMap.zero_apply]
    have bound := hf _ support
    have same : Q (L.rowKeep w) =
        fderiv ℝ (fun x => E.field.ordinaryInput (S.input x)) (D.anchors.point t)
          (M.assembleLinear (L.rowKeep w)) := by
      have hd : HasFDerivAt (fun x => E.field.ordinaryInput (S.input x)) (ord.comp Ad) (D.anchors.point t) :=
        ord.hasFDerivAt.comp _ dS
      rw [hd.fderiv,← hQ]
      rfl
    rw [same]
    have ysmall : ‖M.assembleLinear (L.rowKeep w)‖ ≤ ‖w‖ :=
      (M.assembleLinear.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) M.assembleLinear_norm).trans
        ((L.rowKeep.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) L.rowKeep_norm)))
    exact bound.trans (mul_le_mul_of_nonneg_left ysmall hq)
  obtain ⟨invT,normT⟩ := split_triangular_inverse Tl L.rowRead L.rowPlace L.rowKeep (Q.comp L.rowPlace) Q
    L.rowRead_place L.rowRead_keep L.rowKeep_place L.rowKeep_keep L.rowSplit rowsT keptT invP hq coupling
  have Tbound : ‖Tl.inverse‖ ≤ K₂ * (η t ^ v)⁻¹ * (1 + K₃ * (η t ^ pw)⁻¹) + 1 := by
    refine normT.trans ?_
    have b1 := L.rowPlace_norm
    have b2 := L.rowRead_norm
    have b3 := L.rowKeep_norm
    have n1 := norm_nonneg (Q.comp L.rowPlace).inverse
    calc ‖L.rowPlace‖ * ‖(Q.comp L.rowPlace).inverse‖ * (‖L.rowRead‖ + K₃ * (η t ^ pw)⁻¹) + ‖L.rowKeep‖
        ≤ 1 * ‖(Q.comp L.rowPlace).inverse‖ * (1 + K₃ * (η t ^ pw)⁻¹) + 1 := by gcongr
      _ ≤ K₂ * (η t ^ v)⁻¹ * (1 + K₃ * (η t ^ pw)⁻¹) + 1 := by
          rw [one_mul]
          gcongr
  change (fderiv ℝ (M.square t) (M.anchor t)).IsInvertible ∧
    ‖(fderiv ℝ (M.square t) (M.anchor t)).inverse‖ ≤ K₁*(K₂*(1+K₃)+1) * (η t ^ (u+v+pw))⁻¹
  rw [actual]
  refine ⟨hu.1.comp invT,?_⟩
  rw [hu.1.inverse_comp_of_left]
  calc ‖Tl.inverse.comp (fderiv ℝ (L.square (S.index t)) (L.anchor (S.index t))).inverse‖
      ≤ ‖Tl.inverse‖ * ‖(fderiv ℝ (L.square (S.index t)) (L.anchor (S.index t))).inverse‖ :=
        opNorm_comp_le _ _
    _ ≤ K₁*(K₂*(1+K₃)+1) * (η t ^ (u+v+pw))⁻¹ :=
        power_product hη.1 hη.2 hK₁ hK₂ hK₃ Tbound (norm_nonneg _) hu.2

#print axioms composed_jacobian

end composed

end Hilbert16.CleanRoom
