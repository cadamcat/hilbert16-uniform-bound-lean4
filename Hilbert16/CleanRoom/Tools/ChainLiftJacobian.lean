import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.Tools.ChainCompositeJacobian
import Hilbert16.CleanRoom.Tools.ComposedSquareInverse
import Hilbert16.CleanRoom.Tools.LiftChainJacobian
import Hilbert16.CleanRoom.Tools.PlainLayoutReading
import Hilbert16.CleanRoom.Tools.PlainTerminalProfile
/-! # The square of the chain of the plain prefix and the lift

Read through the plain prefix and the lift, the square of the chain of a member
of the bounded composite is, at each index of the member, the original physical
output of the plain prefix followed by the lift, in the coordinates of the lift
read along the dimension of the prefix. Its inverse loss is therefore that of
the lift at the index of the lift. Source: `05-elimination.tex:184–201,750–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Reading coordinates along a cast of the index is invertible, with an
inverse of norm at most one. -/
theorem castCoordinates_inverse {a c : ℕ} (h : c = a) :
    (coordinateSelector (𝕜 := ℝ) (Fin.cast h) : Space a →L[ℝ] Space c).IsInvertible ∧
      ‖(coordinateSelector (𝕜 := ℝ) (Fin.cast h) : Space a →L[ℝ] Space c).inverse‖ ≤ 1 := by
  let f : Space a →L[ℝ] Space c := coordinateSelector (𝕜 := ℝ) (Fin.cast h)
  let g : Space c →L[ℝ] Space a := coordinateSelector (𝕜 := ℝ) (Fin.cast h.symm)
  have left : ∀ x, g (f x) = x := fun x => by
    funext i
    simp [f, g, coordinateSelector_apply]
  have right : ∀ y, f (g y) = y := fun y => by
    funext i
    simp [f, g, coordinateSelector_apply]
  let eqv := ContinuousLinearEquiv.equivOfInverse f g left right
  have hf : (eqv : Space a →L[ℝ] Space c) = f := rfl
  refine ⟨⟨eqv, hf⟩, ?_⟩
  change ‖f.inverse‖ ≤ 1
  rw [← hf, ContinuousLinearMap.inverse_equiv]
  have hg : (eqv.symm : Space c →L[ℝ] Space a) = g := rfl
  rw [hg]
  refine opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg y)]
  intro j
  simp only [g, coordinateSelector_apply]
  exact norm_le_pi_norm y _

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The square of the chain of the plain prefix and the lift, at the read-off
anchors of a member, has the inverse loss of the lift at the index of the lift. -/
theorem Layout.chain_lift_jacobian {X W' U D K E J₁ : Endpoint source} (C : Segment X X W') (plain : C.Plain)
    (hitsC : C.Hits) (dim : W'.n = X.n) (VV : Segment W' U D) (hitsV : VV.Hits) {q : ℕ} (Mℓ : Layout VV 0 q)
    {V : Segment X J₁ E} {e r : ℕ} (M : Layout V e r) (hitsVc : V.Hits) {S : Segment D K E} (hitsS : S.Hits)
    (clock : V.index = (C.index ∘ VV.index) ∘ S.index) {ρ : ℕ → ℝ} {ℓ : ℕ}
    (jacC : (C.plain_layout plain dim).JacobianBound id (C.plain_layout plain dim).anchor (fun _ => 1) 0)
    (jacM : Mℓ.JacobianBound id Mℓ.anchor ρ ℓ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in atTop,
      DifferentiableAt ℝ (chainSquare M ((C.plain_layout plain dim).perm.trans Mℓ.perm) (fun y => C.input (VV.input y)) t)
        (chainThrough S M ((C.plain_layout plain dim).perm.trans Mℓ.perm) t (M.anchor t)) ∧
      (fderiv ℝ (chainSquare M ((C.plain_layout plain dim).perm.trans Mℓ.perm) (fun y => C.input (VV.input y)) t)
        (chainThrough S M ((C.plain_layout plain dim).perm.trans Mℓ.perm) t (M.anchor t))).IsInvertible ∧
      ‖(fderiv ℝ (chainSquare M ((C.plain_layout plain dim).perm.trans Mℓ.perm) (fun y => C.input (VV.input y)) t)
        (chainThrough S M ((C.plain_layout plain dim).perm.trans Mℓ.perm) t (M.anchor t))).inverse‖ ≤
        K * (ρ (S.index t) ^ ℓ)⁻¹ := by
  obtain ⟨K, hK, ev⟩ := Layout.lift_chain_jacobian C plain hitsC dim VV hitsV Mℓ jacC jacM
  refine ⟨K, hK, ?_⟩
  filter_upwards [hitsS.strict.tendsto_atTop.eventually ev] with t ht
  obtain ⟨dΦ, iΦ, nΦ⟩ := ht
  let Cl := C.plain_layout plain dim
  let Q := Cl.perm.trans Mℓ.perm
  let castL : Space X.n →L[ℝ] Space (W'.n + 0) := coordinateSelector (𝕜 := ℝ) (Fin.cast dim)
  obtain ⟨icast, ncast⟩ := castCoordinates_inverse (a := X.n) (c := W'.n + 0) dim
  let Φ := fun w : Space (W'.n + 0) => X.field.ordinaryInput (C.input (VV.input (Mℓ.assemble (S.index t) w)))
  -- the chain square is the lift chain after the cast
  have assembleEq : ∀ w, chainAssemble Q (X.field.freeInput (X.anchors.point (V.index t))) w =
      Mℓ.assemble (S.index t) (castL w) := by
    intro w
    have pl := congrFun (Segment.plain_layout_assemble C plain dim hitsC (VV.index (S.index t)) w)
    funext d
    obtain ⟨d, rfl⟩ := Mℓ.perm.surjective d
    have e1 : chainAssemble Q (X.field.freeInput (X.anchors.point (V.index t))) w (Mℓ.perm d) =
        Cl.assemble (VV.index (S.index t)) w d := by
      unfold chainAssemble
      simp only [Layout.assemble, Q, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
      rw [clock]
      exact congrArg (fun p => Fin.append w (X.field.freeInput (X.anchors.point (C.index (VV.index (S.index t)))))
        (Cl.perm.symm p)) (Mℓ.perm.symm_apply_apply d)
    rw [e1, pl d]
    simp only [Layout.assemble, Equiv.symm_apply_apply]
    rfl
  have eqFun : chainSquare M Q (fun y => C.input (VV.input y)) t = Φ ∘ castL := by
    funext w
    change X.field.ordinaryInput (C.input (VV.input
        (chainAssemble Q (X.field.freeInput (X.anchors.point (V.index t))) w))) =
      X.field.ordinaryInput (C.input (VV.input (Mℓ.assemble (S.index t) (castL w))))
    rw [assembleEq]
  have eqPt : castL (chainThrough S M Q t (M.anchor t)) = Mℓ.anchor (S.index t) := by
    funext j
    change S.input (M.assemble t (M.anchor t)) (Q (Fin.castAdd X.k (Fin.cast dim j))) =
      D.anchors.point (S.index t) (Mℓ.perm (Fin.castAdd W'.k j))
    rw [M.assemble_anchor hitsVc, hitsS.exact_hit]
    change D.anchors.point (S.index t) (Mℓ.perm (Cl.perm (Fin.castAdd X.k (Fin.cast dim j)))) = _
    rw [Segment.plain_layout_ordinary C plain dim j]
  have germ : chainSquare M Q (fun y => C.input (VV.input y)) t =ᶠ[𝓝 (chainThrough S M Q t (M.anchor t))]
      Φ ∘ castL := Eventually.of_forall (congrFun eqFun)
  have dh : DifferentiableAt ℝ Φ (castL (chainThrough S M Q t (M.anchor t))) := by
    rw [eqPt]
    exact dΦ
  have ig : (fderiv ℝ castL (chainThrough S M Q t (M.anchor t))).IsInvertible := by
    rw [castL.fderiv]
    exact icast
  have ih : (fderiv ℝ Φ (castL (chainThrough S M Q t (M.anchor t)))).IsInvertible := by
    rw [eqPt]
    exact iΦ
  obtain ⟨d, i, nrm⟩ := inverse_of_local_composition_between _ castL Φ _ germ castL.differentiableAt dh ig ih
  refine ⟨d, i, nrm.trans ?_⟩
  rw [castL.fderiv, eqPt]
  calc ‖castL.inverse‖ * ‖(fderiv ℝ Φ (Mℓ.anchor (S.index t))).inverse‖ ≤ 1 * (K * (ρ (S.index t) ^ ℓ)⁻¹) :=
        mul_le_mul ncast nΦ (norm_nonneg _) zero_le_one
    _ = K * (ρ (S.index t) ^ ℓ)⁻¹ := one_mul _

#print axioms castCoordinates_inverse
#print axioms Layout.chain_lift_jacobian

end Hilbert16.CleanRoom
