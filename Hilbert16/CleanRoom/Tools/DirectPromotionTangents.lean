import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.Tools.DirectPromotedLayout
import Hilbert16.CleanRoom.Tools.DirectPromotionAdmission
import Hilbert16.CleanRoom.Tools.SingleRecordLayout
/-! # The tangent coordinates of a direct promotion

The full old input map at fixed old free inputs has the same tangent
norm as the ordinary physical square. Composing with the inverse of
the regular ordinary block bounds every coordinate before the final
promotion except its unique added residual. The final solve retains
all independent output coordinates.
Source: `05-elimination.tex:84–118,184–201,334–381,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W J K E : Endpoint source} {Q : Segment X J E}

set_option backward.isDefEq.respectTransparency false in
/-- At fixed old free inputs, the tangent of the whole physical
input is bounded by the tangent of the ordinary square. -/
theorem physical_input_tangent_bound (L : Layout Q 0 r) {a : ℕ} {z : Space (X.n+0)}
    (inside : z ∈ L.domain a) (v : Space (X.n+0)) :
    ‖fderiv ℝ (Q.input ∘ L.assemble a) z v‖ ≤ ‖fderiv ℝ (L.square a) z v‖ := by
  let select := coordinateSelector (𝕜 := ℝ) Q.retention.position
  have d : HasFDerivAt (Q.input ∘ L.assemble a) (select.comp (L.tangent a z)) z := by
    change HasFDerivAt ((Q.retention.project ∘ Q.atStart) ∘ L.assemble a) _ _
    rw [Q.retention.project_eq]
    exact select.hasFDerivAt.comp z (L.has_tangent inside)
  rw [d.fderiv]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  change ‖L.tangent a z v (Q.retention.position i)‖ ≤ _
  induction i using Fin.addCases with
  | left i =>
    have read := L.square_tangent inside v (Fin.castAdd 0 i)
    rw [Layout.squarePosition,Fin.addCases_left] at read
    rw [Retention.position,Fin.addCases_left,← read]
    exact norm_le_pi_norm _ _
  | right i =>
    rw [Retention.position,Fin.addCases_right,L.free_tangent inside v i,norm_zero]
    exact norm_nonneg _

variable {C : Segment X J K} {S : Segment K K E}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The derivative of the full map before the promotion retains an
isometric reading of the independent layout tangent. -/
theorem promotion_tangent_same (L : Layout (C.extend S) 0 r) (l : ℕ) (d : ℕ)
    (c : Space l) (q : Promotion l K.m K.k)
    (steps : S.changes = [.promotion d c q none]) (dimK : K.n = l+1) (dimE : E.n = l)
    {a : ℕ} {z : Space (X.n+0)} (inside : z ∈ L.domain a) (v : Space (X.n+0)) :
    ‖v‖ ≤ ‖fderiv ℝ (S.atStart ∘ L.assemble a) z v‖ := by
  let g := fderiv ℝ (S.atStart ∘ L.assemble a) z
  have diff : DifferentiableAt ℝ S.atStart (L.assemble a z) :=
    (S.earlier.analytic_input _ inside).differentiableAt
  have hG : HasFDerivAt (S.atStart ∘ L.assemble a) g z :=
    (diff.comp z ((L.assemble_contDiff a).differentiable (by simp) _)).hasFDerivAt
  let embed : Fin (E.n+E.k) → Fin (K.n+K.k) := Fin.addCases
    (fun j => Fin.castAdd K.k (Fin.cast dimK.symm (Fin.cast dimE j).castSucc))
    (fun j => Fin.natAdd K.n (Fin.cast S.sameFree.symm j))
  have retained (i : Fin (E.n+E.k)) (x : Space (E.n+E.k)) : S.atStart x (embed i) = x i := by
    induction i using Fin.addCases with
    | left i =>
      simp only [embed,Fin.addCases_left]
      have read := S.promotion_reads_ordinary l d c q steps dimK dimE (Fin.cast dimE i) x
      simpa only [Fin.cast_cast,Fin.cast_eq_self] using read
    | right i =>
      simp only [embed,Fin.addCases_right]
      rw [S.read_added_free,Fin.cast_cast,Fin.cast_eq_self]
      rfl
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  let p := L.perm (Fin.castAdd X.k j)
  let proj : Space (K.n+K.k) →L[ℝ] ℝ := ContinuousLinearMap.proj (embed p)
  have value : proj ∘ S.atStart ∘ L.assemble a = fun y => y j := by
    funext y
    change S.atStart (L.assemble a y) (embed p) = y j
    rw [retained]
    simp [p,Layout.assemble]
  have h := (proj.hasFDerivAt.comp z hG).fderiv
  let oldProj : Space (X.n+0) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have funEq : (fun y : Space (X.n+0) => y j) = oldProj := rfl
  rw [value,funEq,oldProj.hasFDerivAt.fderiv] at h
  have eq := DFunLike.congr_fun h v
  change v j = g v (embed p) at eq
  rw [eq]
  exact norm_le_pi_norm _ _

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The retained ordinary tangent is read by the back map of the
old regular block. The retained free components vanish, so every
non-residual column is bounded by this same physical derivative. -/
theorem promotion_other_tangent (L : Layout (C.extend S) 0 r)
    (B : Segment X X W) (plain : B.Plain) (hitsB : B.Hits)
    (p : Retention W K) (one : K.n+K.k = W.n+W.k+1)
    (ξ : Fin (K.n+K.k)) (residual : ξ ∉ range p.position)
    (admit : MapsTo p.project K.field.core.realDomain W.field.core.realDomain)
    (map : ∀ x ∈ K.field.core.realDomain, C.input x = B.input (p.project x))
    (hits : (C.extend S).Hits)
    (back : Space (X.n+X.k) → Space W.n)
    (read : ∀ x ∈ W.field.core.realDomain, back (B.input x) = W.field.ordinaryInput x)
    {a : ℕ} {z : Space (X.n+0)} (inside : z ∈ L.domain a) {A : ℝ} (hA : 0 ≤ A)
    (diff : DifferentiableAt ℝ back ((C.extend S).input (L.assemble a z)))
    (bound : ‖fderiv ℝ back ((C.extend S).input (L.assemble a z))‖ ≤ A)
    (v : Space (X.n+0)) :
    let g := fderiv ℝ (S.atStart ∘ L.assemble a) z v
    ‖g - g ξ • (Pi.single ξ 1 : Space (K.n+K.k))‖ ≤ A * ‖fderiv ℝ (L.square a) z v‖ := by
  let Q := C.extend S
  let G := S.atStart ∘ L.assemble a
  let Y := Q.input ∘ L.assemble a
  let g := fderiv ℝ G z v
  have adiff := (L.assemble_contDiff a).differentiable (by simp) z
  have Gdiff : DifferentiableAt ℝ G z := (S.earlier.analytic_input _ inside).differentiableAt.comp z adiff
  have Ydiff : DifferentiableAt ℝ Y z := (hits.analytic _ inside).differentiableAt.comp z adiff
  have exactY (y : Space (X.n+0)) (hy : y ∈ L.domain a) :
      Y y = B.input (p.project (G y)) := by
    change Q.input (L.assemble a y) = B.input (p.project (S.atStart (L.assemble a y)))
    rw [Segment.extend_input,Function.comp_apply]
    exact map _ (S.earlier.inside _ hy)
  have insideW (y : Space (X.n+0)) (hy : y ∈ L.domain a) : p.project (G y) ∈ W.field.core.realDomain :=
    admit (S.earlier.inside _ hy)
  let ord := coordinateSelector (𝕜 := ℝ) (fun j : Fin W.n => p.position (Fin.castAdd W.k j))
  have readOrd : back ∘ Y =ᶠ[𝓝 z] ord ∘ G := by
    filter_upwards [(L.domain_open a).mem_nhds inside] with y hy
    rw [Function.comp_apply,exactY y hy,read _ (insideW y hy)]
    funext j
    change p.project (G y) (Fin.castAdd W.k j) = G y (p.position (Fin.castAdd W.k j))
    rw [p.project_eq]
    rfl
  have eq := readOrd.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z diff Ydiff,(ord.hasFDerivAt.comp z Gdiff.hasFDerivAt).fderiv] at eq
  have normOrd : ‖ord g‖ ≤ A * ‖fderiv ℝ (L.square a) z v‖ := by
    have readD := DFunLike.congr_fun eq v
    change fderiv ℝ back (Y z) (fderiv ℝ Y z v) = ord g at readD
    rw [← readD]
    refine ((fderiv ℝ back (Y z)).le_opNorm _).trans ?_
    exact mul_le_mul bound (L.physical_input_tangent_bound inside v) (norm_nonneg _) hA
  have card := p.addedCount_card
  have added : p.addedCount = 1 := by omega
  have covered (j : Fin (K.n+K.k)) (different : j ≠ ξ) : j ∈ range p.position := by
    by_contra outside
    obtain ⟨i,eqi⟩ := (p.mem_extra j).mpr outside
    obtain ⟨d,eqd⟩ := (p.mem_extra ξ).mpr residual
    have same : i = d := Fin.ext (by have := i.isLt; have := d.isLt; omega)
    exact different (eqi.symm.trans (same ▸ eqd))
  have oldFree (j : Fin W.k) : g (p.position (Fin.natAdd W.n j)) = 0 := by
    obtain ⟨i,hi⟩ : ∃ i, B.oldFree i = j := by
      rw [show B.oldFree = Fin.cast B.sameFree from funext plain.oldFree]
      exact (finCongr B.sameFree).surjective j
    let proj : Space (K.n+K.k) →L[ℝ] ℝ := ContinuousLinearMap.proj (p.position (Fin.natAdd W.n j))
    have eqFun : proj ∘ G =ᶠ[𝓝 z] fun _ => X.field.freeInput (X.anchors.point (Q.index a)) i := by
      filter_upwards [(L.domain_open a).mem_nhds inside] with y hy
      change G y (p.position (Fin.natAdd W.n j)) = _
      have eq : G y (p.position (Fin.natAdd W.n j)) = W.field.freeInput (p.project (G y)) j := by
        change _ = p.project (G y) (Fin.natAdd W.n j)
        rw [p.project_eq]
        rfl
      rw [eq,← hi,← hitsB.explicit _ (insideW y hy) i,← exactY y hy]
      change X.field.freeInput (Q.input (L.assemble a y)) i = _
      rw [hits.explicit _ hy]
      change L.assemble a y (Fin.natAdd E.n (Q.oldFree i)) = _
      rw [← L.old]
      simp [Layout.assemble]
      rfl
    have h := ((proj.hasFDerivAt.comp z Gdiff.hasFDerivAt).congr_of_eventuallyEq eqFun.symm).fderiv
    rw [fderiv_const_apply] at h
    exact (DFunLike.congr_fun h v).symm
  dsimp only
  change ‖g - g ξ • (Pi.single ξ 1 : Space (K.n+K.k))‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  by_cases eq : j = ξ
  · rw [eq,Pi.sub_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one,sub_self,norm_zero]
    positivity
  rw [Pi.sub_apply,Pi.smul_apply,Pi.single_eq_of_ne eq,smul_zero,sub_zero]
  obtain ⟨i,rfl⟩ := covered j eq
  induction i using Fin.addCases with
  | left i => exact (norm_le_pi_norm (ord g) i).trans normOrd
  | right i => rw [oldFree i,norm_zero]; positivity

#print axioms physical_input_tangent_bound
#print axioms promotion_tangent_same
#print axioms promotion_other_tangent

end Hilbert16.CleanRoom.Layout
