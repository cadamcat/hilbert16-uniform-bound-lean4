import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.Tools.BlockTriangularInverse
import Hilbert16.CleanRoom.Tools.ComposedSquare
import Hilbert16.CleanRoom.Tools.ComposedSquareInverse
import Hilbert16.CleanRoom.Tools.CompositeLayout
import Hilbert16.CleanRoom.Tools.RowSplitEquiv
/-! # The square of a member read through a chain after a member with exogenous inputs

A member whose input map is, on the whole real domain of its final chart, a
fixed map of the old chart of a smaller member applied to the input of the
smaller member, and whose independent coordinates are those of the smaller
member through a bijection which inserts the exogenous block and keeps the old
free inputs, has as its square, near its anchors, the square of the chain after
a map which reads the coordinates of the original chart off the old chart of
the smaller member and keeps the exogenous block. That map keeps the moving
coordinates which go to free coordinates, and on the others it is the square of
the smaller member plus a term in the kept ones. So the inverse Jacobian of the
member has a power bound when the square of the chain and that of the smaller
member have one at the same scale and the smaller member moves its physical
output by a power of the scale in its free inputs which are not old free inputs
of the member. Source: `05-elimination.tex:84–98,495–526,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

section chain

variable {X J₁ D K E : Endpoint source} {V : Segment X J₁ E} {e r : ℕ}

/-- The point of the old chart of the smaller member assembled from coordinates
of the original chart through a bijection, the old free inputs at given values. -/
def chainAssemble (Q : Fin (X.n + X.k) ≃ Fin (D.n + D.k)) (g : Space X.k) (w : Space X.n) :
    Space (D.n + D.k) :=
  fun d => Fin.append w g (Q.symm d)

/-- The coordinates of the original chart read off the old chart of the smaller
member at the assembled point of the member. -/
def chainThrough (S : Segment D K E) (M : Layout V e r) (Q : Fin (X.n + X.k) ≃ Fin (D.n + D.k)) (t : ℕ)
    (z : Space (X.n + e)) : Space X.n :=
  fun i => S.input (M.assemble t z) (Q (Fin.castAdd X.k i))

/-- The read-off coordinates with the exogenous block kept. -/
def chainExt (S : Segment D K E) (M : Layout V e r) (Q : Fin (X.n + X.k) ≃ Fin (D.n + D.k)) (t : ℕ)
    (z : Space (X.n + e)) : Space (X.n + e) :=
  Fin.append (chainThrough S M Q t z) (unknownBlock z)

/-- The square of the chain: the physical output of the original chart at the
assembled point of the old chart of the smaller member. -/
def chainSquare (M : Layout V e r) (Q : Fin (X.n + X.k) ≃ Fin (D.n + D.k))
    (Θ : Space (D.n + D.k) → Space (X.n + X.k)) (t : ℕ) (w : Space X.n) : Space X.n :=
  X.field.ordinaryInput (Θ (chainAssemble Q (X.field.freeInput (X.anchors.point (V.index t))) w))

variable {S : Segment D K E}

set_option backward.isDefEq.respectTransparency false in
/-- On the room of the member, the read-off coordinates assemble the input of
the smaller member. -/
theorem chain_assemble_through (hitsS : S.Hits) (M : Layout V e r) (Q : Fin (X.n + X.k) ≃ Fin (D.n + D.k))
    {φ : Fin X.k → Fin D.k} (Qfree : ∀ j, Q (Fin.natAdd X.n j) = Fin.natAdd D.n (φ j))
    (oldV : ∀ j, V.oldFree j = S.oldFree (φ j)) (t : ℕ) (z : Space (X.n + e))
    (inside : M.assemble t z ∈ E.field.core.realDomain) :
    chainAssemble Q (X.field.freeInput (X.anchors.point (V.index t))) (chainThrough S M Q t z) =
      S.input (M.assemble t z) := by
  funext d
  obtain ⟨d, rfl⟩ := Q.surjective d
  unfold chainAssemble
  rw [Equiv.symm_apply_apply]
  induction d using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    rfl
  | right j =>
    rw [Fin.append_right, Qfree j]
    have read := hitsS.explicit _ inside (φ j)
    change S.input (M.assemble t z) (Fin.natAdd D.n (φ j)) = _ at read
    rw [read]
    change X.field.freeInput (X.anchors.point (V.index t)) j = M.assemble t z (Fin.natAdd E.n (S.oldFree (φ j)))
    rw [← oldV j, ← M.old j]
    simp only [Layout.assemble, Equiv.symm_apply_apply, Fin.append_right]

set_option backward.isDefEq.respectTransparency false in
/-- Near its anchors the square of the member is the square of the chain after
the read-off coordinates, with the exogenous block kept. -/
theorem chain_square_germ (hitsV : V.Hits) (hitsS : S.Hits) (M : Layout V e r)
    (Q : Fin (X.n + X.k) ≃ Fin (D.n + D.k)) {φ : Fin X.k → Fin D.k}
    (Qfree : ∀ j, Q (Fin.natAdd X.n j) = Fin.natAdd D.n (φ j))
    (oldV : ∀ j, V.oldFree j = S.oldFree (φ j)) (Θ : Space (D.n + D.k) → Space (X.n + X.k))
    (map : ∀ x ∈ E.field.core.realDomain, V.input x = Θ (S.input x)) (t : ℕ) :
    M.square t =ᶠ[𝓝 (M.anchor t)] appendMap (e := e) (chainSquare M Q Θ t) ∘ chainExt S M Q t := by
  have inside : M.anchor t ∈ M.domain t := by
    change M.assemble t (M.anchor t) ∈ E.field.core.realDomain
    rw [M.assemble_anchor hitsV]
    exact E.anchors.admissible t
  filter_upwards [(M.domain_open t).mem_nhds inside] with z hz
  have through := chain_assemble_through hitsS M Q Qfree oldV t z hz
  have src : sourceBlock (chainExt S M Q t z) = chainThrough S M Q t z :=
    funext fun i => Fin.append_left _ _ i
  have unk : unknownBlock (chainExt S M Q t z) = unknownBlock z :=
    funext fun ξ => Fin.append_right _ _ ξ
  show Fin.append (M.physical t z) (unknownBlock z) = appendMap (chainSquare M Q Θ t) (chainExt S M Q t z)
  unfold appendMap
  rw [src, unk]
  congr 1
  change X.field.ordinaryInput (V.input (M.assemble t z)) =
    X.field.ordinaryInput (Θ (chainAssemble Q (X.field.freeInput (X.anchors.point (V.index t)))
      (chainThrough S M Q t z)))
  rw [map _ hz, through]

theorem assembleLinear_perm_left (M : Layout V e r) (w : Space (X.n + e)) (p : Fin (X.n + e)) :
    M.assembleLinear w (M.perm (Fin.castAdd X.k p)) = w p := by
  simp [Layout.assembleLinear]

theorem assembleLinear_perm_right (M : Layout V e r) (w : Space (X.n + e)) (j : Fin X.k) :
    M.assembleLinear w (M.perm (Fin.natAdd (X.n + e) j)) = 0 := by
  simp [Layout.assembleLinear]

/-- A moving coordinate which goes to a free coordinate goes to a free
coordinate outside the old free inputs. -/
theorem fresh_of_not_row {Q : Fin (X.n + X.k) ≃ Fin (D.n + D.k)} {φ : Fin X.k → Fin D.k}
    (Qfree : ∀ j, Q (Fin.natAdd X.n j) = Fin.natAdd D.n (φ j)) (i : Fin X.n)
    (h : ¬ CoordinateSplit.Row Q i) :
    ∃ j' : Fin D.k, Q (Fin.castAdd X.k i) = Fin.natAdd D.n j' ∧ j' ∉ range φ := by
  unfold CoordinateSplit.Row at h
  push_neg at h
  have hlt := (Q (Fin.castAdd X.k i)).isLt
  refine ⟨⟨(Q (Fin.castAdd X.k i)).val - D.n, by omega⟩, Fin.ext (by simp only [Fin.val_natAdd]; omega), ?_⟩
  rintro ⟨j, hj⟩
  have eq : Q (Fin.natAdd X.n j) = Q (Fin.castAdd X.k i) := by
    rw [Qfree j, hj]
    exact Fin.ext (by simp only [Fin.val_natAdd]; omega)
  have := congrArg Fin.val (Q.injective eq)
  simp only [Fin.val_natAdd, Fin.val_castAdd] at this
  omega

variable {r' : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The member places a moving coordinate which goes to a free coordinate where
the smaller member keeps that free coordinate. -/
theorem perm_fresh_row (M : Layout V e r) (L' : Layout S e r') (Q : Fin (X.n + X.k) ≃ Fin (D.n + D.k))
    (perm : M.perm = (insertBijection e Q).trans L'.perm) (i : Fin X.n) (j' : Fin D.k)
    (hj : Q (Fin.castAdd X.k i) = Fin.natAdd D.n j') :
    M.perm (Fin.castAdd X.k (Fin.castAdd e i)) = Fin.natAdd E.n (S.oldFree j') := by
  rw [perm, Equiv.trans_apply, insertBijection_ordinary, hj, ← L'.old j']
  congr 1
  exact (Equiv.symm_apply_eq _).mpr (insertMiddle_free D.n e D.k j').symm

set_option backward.isDefEq.respectTransparency false in
/-- The smaller member's moving coordinates are the ordinary and exogenous rows
of the member. -/
theorem assembleLinear_place (M : Layout V e r) (L' : Layout S e r') (Q : Fin (X.n + X.k) ≃ Fin (D.n + D.k))
    {φ : Fin X.k → Fin D.k} (Qfree : ∀ j, Q (Fin.natAdd X.n j) = Fin.natAdd D.n (φ j))
    (perm : M.perm = (insertBijection e Q).trans L'.perm) (u : Space (D.n + e)) :
    M.assembleLinear (CoordinateSplit.place e Q u) = L'.assembleLinear u := by
  funext p
  obtain ⟨p, rfl⟩ := L'.perm.surjective p
  obtain ⟨y, rfl⟩ := (insertBijection e Q).surjective p
  have back : M.perm.symm (L'.perm (insertBijection e Q y)) = y := by
    rw [Equiv.symm_apply_eq, perm]
    rfl
  simp only [Layout.assembleLinear, ContinuousLinearMap.pi_apply, back, Equiv.symm_apply_apply]
  induction y using Fin.addCases with
  | left y₁ =>
    induction y₁ using Fin.addCases with
    | left i =>
      rw [insertBijection_ordinary]
      simp only [Fin.addCases_left, ContinuousLinearMap.proj_apply]
      rw [CoordinateSplit.place_left]
      by_cases h : CoordinateSplit.Row Q i
      · rw [dif_pos h]
        have mid : (insertMiddle D.n e D.k).symm (Sum.inl (Q (Fin.castAdd X.k i))) =
            Fin.castAdd D.k (Fin.castAdd e ⟨(Q (Fin.castAdd X.k i)).val, h⟩) := by
          rw [Equiv.symm_apply_eq, insertMiddle_ordinary]
          exact congrArg Sum.inl (Fin.ext rfl)
        rw [mid]
        simp only [Fin.addCases_left, ContinuousLinearMap.proj_apply]
      · rw [dif_neg h]
        obtain ⟨j', hj', _⟩ := fresh_of_not_row Qfree i h
        have mid : (insertMiddle D.n e D.k).symm (Sum.inl (Fin.natAdd D.n j')) = Fin.natAdd (D.n + e) j' :=
          (Equiv.symm_apply_eq _).mpr (insertMiddle_free _ _ _ _).symm
        rw [hj', mid]
        simp only [Fin.addCases_right]
        rfl
    | right ξ =>
      rw [insertBijection_exogenous]
      simp only [Fin.addCases_left, ContinuousLinearMap.proj_apply, CoordinateSplit.place_right]
  | right j =>
    rw [insertBijection_free e Q j (φ j) (Qfree j)]
    simp only [Fin.addCases_right]
    rfl

private theorem power_product' {η K₁ K₂ K₃ x y : ℝ} {u v w : ℕ} (h0 : 0 < η) (h1 : η ≤ 1)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hxb : x ≤ K₂ * (η^v)⁻¹ * (1 + K₃ * (η^w)⁻¹) + 1) (hy : 0 ≤ y) (hyb : y ≤ K₁ * (η^u)⁻¹) :
    x * y ≤ K₁ * (K₂ * (1+K₃) + 1) * (η^(u+v+w))⁻¹ := by
  have one (p : ℕ) : 1 ≤ (η^p)⁻¹ := (one_le_inv₀ (pow_pos h0 p)).mpr (pow_le_one₀ h0.le h1)
  have split : (η^(u+v+w))⁻¹ = (η^u)⁻¹ * (η^v)⁻¹ * (η^w)⁻¹ := by
    rw [pow_add,pow_add,mul_inv,mul_inv]
  rw [split]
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

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The member read through a chain after a smaller member with exogenous
inputs has a power bound for its inverse Jacobian at its anchors, when the
square of the chain at the read-off anchors and the square of the smaller
member have one at the same scale, and the smaller member moves its physical
output by a power of the scale in its free inputs which are not old free inputs
of the member. -/
theorem Layout.chain_composite_jacobian (M : Layout V e r) (hitsV : V.Hits) (hitsS : S.Hits)
    (L' : Layout S e r') (Q : Fin (X.n + X.k) ≃ Fin (D.n + D.k)) (φ : Fin X.k → Fin D.k)
    (Qfree : ∀ j, Q (Fin.natAdd X.n j) = Fin.natAdd D.n (φ j))
    (perm : M.perm = (insertBijection e Q).trans L'.perm)
    (oldV : ∀ j, V.oldFree j = S.oldFree (φ j)) (Θ : Space (D.n + D.k) → Space (X.n + X.k))
    (map : ∀ x ∈ E.field.core.realDomain, V.input x = Θ (S.input x))
    (η : ℕ → ℝ) (unit : ∀ᶠ t in atTop, 0 < η t ∧ η t ≤ 1) {u v pw : ℕ}
    (upper : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in atTop,
      DifferentiableAt ℝ (chainSquare M Q Θ t) (chainThrough S M Q t (M.anchor t)) ∧
      (fderiv ℝ (chainSquare M Q Θ t) (chainThrough S M Q t (M.anchor t))).IsInvertible ∧
      ‖(fderiv ℝ (chainSquare M Q Θ t) (chainThrough S M Q t (M.anchor t))).inverse‖ ≤ K * (η t ^ u)⁻¹)
    (lower : L'.JacobianBound id L'.anchor η v)
    (forward : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in atTop, ∀ y : Space (E.n + E.k),
      (∀ l, y l ≠ 0 → ∃ j : Fin D.k, l = Fin.natAdd E.n (S.oldFree j) ∧ j ∉ range φ) →
      ‖fderiv ℝ (fun x => D.field.ordinaryInput (S.input x)) (E.anchors.point t) y‖ ≤
        K * (η t ^ pw)⁻¹ * ‖y‖) :
    M.JacobianBound id M.anchor η (u + v + pw) := by
  have free : ∀ j : Fin X.k, D.n ≤ (Q (Fin.natAdd X.n j)).val := fun j => by
    rw [Qfree j, Fin.val_natAdd]
    omega
  obtain ⟨K₁, hK₁, up⟩ := upper
  obtain ⟨K₂, hK₂, low⟩ := lower
  obtain ⟨K₃, hK₃, fw⟩ := forward
  refine ⟨(K₁ + 1) * (K₂ * (1 + K₃) + 1), by positivity, ?_⟩
  filter_upwards [up, low, fw, unit] with t hu hl hf hη
  have hl' : (fderiv ℝ (L'.square t) (L'.anchor t)).IsInvertible ∧
      ‖(fderiv ℝ (L'.square t) (L'.anchor t)).inverse‖ ≤ K₂ * (η t ^ v)⁻¹ := hl
  let z₀ := M.anchor t
  -- the derivative of the smaller member's input at the hit
  obtain ⟨Ad, hA⟩ : ∃ Ad, fderiv ℝ S.input (E.anchors.point t) = Ad := ⟨_, rfl⟩
  have dS : HasFDerivAt S.input Ad (E.anchors.point t) :=
    hA ▸ (hitsS.analytic _ (E.anchors.admissible t)).differentiableAt.hasFDerivAt
  have coord : ∀ (j : Fin D.k) (y : Space (E.n + E.k)), Ad y (Fin.natAdd D.n j) = y (Fin.natAdd E.n (S.oldFree j)) :=
    fun j y => hA ▸ input_free_derivative hitsS t j y
  have assembleM : HasFDerivAt (M.assemble t) M.assembleLinear z₀ := by
    have eq : M.assemble t = fun z => M.assemble t 0 + M.assembleLinear z := funext (M.assemble_affine t)
    rw [eq]
    exact M.assembleLinear.hasFDerivAt.const_add _
  have assembleL : HasFDerivAt (L'.assemble t) L'.assembleLinear (L'.anchor t) := by
    have eq : L'.assemble t = fun z => L'.assemble t 0 + L'.assembleLinear z := funext (L'.assemble_affine t)
    rw [eq]
    exact L'.assembleLinear.hasFDerivAt.const_add _
  -- the read-off coordinates with the exogenous block
  let sel : Space (D.n + D.k) →L[ℝ] Space X.n :=
    coordinateSelector (𝕜 := ℝ) (fun i : Fin X.n => Q (Fin.castAdd X.k i))
  let ord : Space (D.n + D.k) →L[ℝ] Space D.n := coordinateSelector (𝕜 := ℝ) (Fin.castAdd D.k)
  let unk : Space (X.n + e) →L[ℝ] Space e := coordinateSelector (𝕜 := ℝ) (Fin.natAdd X.n)
  let unk' : Space (D.n + e) →L[ℝ] Space e := coordinateSelector (𝕜 := ℝ) (Fin.natAdd D.n)
  let pack := (appendCoordinates X.n e).toContinuousLinearEquiv.toContinuousLinearMap
  let pack' := (appendCoordinates D.n e).toContinuousLinearEquiv.toContinuousLinearMap
  have packApply : ∀ (a : Space X.n) (c : Space e), pack (a, c) = Fin.append a c := fun _ _ => rfl
  have packApply' : ∀ (a : Space D.n) (c : Space e), pack' (a, c) = Fin.append a c := fun _ _ => rfl
  let Text : Space (X.n + e) →L[ℝ] Space (X.n + e) := pack.comp ((sel.comp (Ad.comp M.assembleLinear)).prod unk)
  have atHit : M.assemble t z₀ = E.anchors.point t := M.assemble_anchor hitsV t
  have dExt : HasFDerivAt (chainExt S M Q t) Text z₀ := by
    have outer : HasFDerivAt S.input Ad (M.assemble t z₀) := by
      rw [atHit]
      exact dS
    have dThrough : HasFDerivAt (chainThrough S M Q t) (sel.comp (Ad.comp M.assembleLinear)) z₀ :=
      sel.hasFDerivAt.comp _ (outer.comp _ assembleM)
    exact pack.hasFDerivAt.comp _ (dThrough.prodMk unk.hasFDerivAt)
  have Tleft : ∀ w (i : Fin X.n), Text w (Fin.castAdd e i) = Ad (M.assembleLinear w) (Q (Fin.castAdd X.k i)) := by
    intro w i
    change pack ((sel (Ad (M.assembleLinear w))), unk w) (Fin.castAdd e i) = _
    rw [packApply, Fin.append_left]
    rfl
  have Tright : ∀ w (ξ : Fin e), Text w (Fin.natAdd X.n ξ) = w (Fin.natAdd X.n ξ) := by
    intro w ξ
    change pack ((sel (Ad (M.assembleLinear w))), unk w) (Fin.natAdd X.n ξ) = _
    rw [packApply, Fin.append_right]
    rfl
  -- the square of the smaller member
  let Pd : Space (D.n + e) →L[ℝ] Space (D.n + e) := pack'.comp ((ord.comp (Ad.comp L'.assembleLinear)).prod unk')
  have dP : HasFDerivAt (L'.square t) Pd (L'.anchor t) := by
    have outer : HasFDerivAt S.input Ad (L'.assemble t (L'.anchor t)) := by
      rw [L'.assemble_anchor hitsS]
      exact dS
    have inner : HasFDerivAt (fun w => ord (S.input (L'.assemble t w))) (ord.comp (Ad.comp L'.assembleLinear))
        (L'.anchor t) := ord.hasFDerivAt.comp _ (outer.comp _ assembleL)
    exact pack'.hasFDerivAt.comp _ (inner.prodMk unk'.hasFDerivAt)
  have hPd : fderiv ℝ (L'.square t) (L'.anchor t) = Pd := dP.fderiv
  have invP : Pd.IsInvertible := hPd ▸ hl'.1
  have boundP : ‖Pd.inverse‖ ≤ K₂ * (η t ^ v)⁻¹ := hPd ▸ hl'.2
  have Pleft : ∀ u' (i₀ : Fin D.n), Pd u' (Fin.castAdd e i₀) = Ad (L'.assembleLinear u') (Fin.castAdd D.k i₀) := by
    intro u' i₀
    change pack' (ord (Ad (L'.assembleLinear u')), unk' u') (Fin.castAdd e i₀) = _
    rw [packApply', Fin.append_left]
    rfl
  have Pright : ∀ u' (ξ : Fin e), Pd u' (Fin.natAdd D.n ξ) = u' (Fin.natAdd D.n ξ) := by
    intro u' ξ
    change pack' (ord (Ad (L'.assembleLinear u')), unk' u') (Fin.natAdd D.n ξ) = _
    rw [packApply', Fin.append_right]
    rfl
  -- the coupling in the kept coordinates
  let Qc : Space (X.n + e) →L[ℝ] Space (D.n + e) := pack'.comp ((ord.comp (Ad.comp M.assembleLinear)).prod 0)
  have Cleft : ∀ w (i₀ : Fin D.n), Qc w (Fin.castAdd e i₀) = Ad (M.assembleLinear w) (Fin.castAdd D.k i₀) := by
    intro w i₀
    change pack' (ord (Ad (M.assembleLinear w)), (0 : Space (X.n + e) →L[ℝ] Space e) w) (Fin.castAdd e i₀) = _
    rw [packApply', Fin.append_left]
    rfl
  have Cright : ∀ w (ξ : Fin e), Qc w (Fin.natAdd D.n ξ) = 0 := by
    intro w ξ
    change pack' (ord (Ad (M.assembleLinear w)), (0 : Space (X.n + e) →L[ℝ] Space e) w) (Fin.natAdd D.n ξ) = _
    rw [packApply', Fin.append_right]
    rfl
  have sum : ∀ w, M.assembleLinear w = M.assembleLinear (CoordinateSplit.place e Q (CoordinateSplit.read e Q free w)) +
      M.assembleLinear (CoordinateSplit.keep e Q w) := fun w => by
    rw [← map_add, CoordinateSplit.split]
  have rows : ∀ w, CoordinateSplit.read e Q free (Text w) = Pd (CoordinateSplit.read e Q free w) + Qc (CoordinateSplit.keep e Q w) := by
    intro w
    funext j
    induction j using Fin.addCases with
    | left i₀ =>
      rw [Pi.add_apply, CoordinateSplit.read_left, Tleft, CoordinateSplit.perm_rowAt, Pleft, Cleft, sum w,
        map_add, Pi.add_apply, assembleLinear_place M L' Q Qfree perm]
    | right ξ =>
      rw [Pi.add_apply, CoordinateSplit.read_right, Tright, Pright, Cright, CoordinateSplit.read_right, add_zero]
  have kept : ∀ w, CoordinateSplit.keep e Q (Text w) = CoordinateSplit.keep e Q w := by
    intro w
    funext j
    induction j using Fin.addCases with
    | left i =>
      rw [CoordinateSplit.keep_left, CoordinateSplit.keep_left]
      by_cases h : CoordinateSplit.Row Q i
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, Tleft]
        obtain ⟨j', hj', _⟩ := fresh_of_not_row Qfree i h
        rw [hj', coord, ← perm_fresh_row M L' Q perm i j' hj', assembleLinear_perm_left]
    | right ξ => rw [CoordinateSplit.keep_right, CoordinateSplit.keep_right]
  have hq : 0 ≤ K₃ * (η t ^ pw)⁻¹ := by
    have := hη.1
    positivity
  have dOrd : HasFDerivAt (fun x => D.field.ordinaryInput (S.input x)) (ord.comp Ad) (E.anchors.point t) :=
    ord.hasFDerivAt.comp _ dS
  have coupling : ∀ w, ‖Qc (CoordinateSplit.keep e Q w)‖ ≤ K₃ * (η t ^ pw)⁻¹ * ‖w‖ := by
    intro w
    let y := M.assembleLinear (CoordinateSplit.keep e Q w)
    have support : ∀ l, y l ≠ 0 → ∃ j : Fin D.k, l = Fin.natAdd E.n (S.oldFree j) ∧ j ∉ range φ := by
      intro l nz
      obtain ⟨l, rfl⟩ := M.perm.surjective l
      induction l using Fin.addCases with
      | left p =>
        induction p using Fin.addCases with
        | left i =>
          by_cases h : CoordinateSplit.Row Q i
          · exfalso
            apply nz
            change M.assembleLinear (CoordinateSplit.keep e Q w) (M.perm (Fin.castAdd X.k (Fin.castAdd e i))) = 0
            rw [assembleLinear_perm_left, CoordinateSplit.keep_left, if_pos h]
          · obtain ⟨j', hj', fresh⟩ := fresh_of_not_row Qfree i h
            exact ⟨j', perm_fresh_row M L' Q perm i j' hj', fresh⟩
        | right ξ =>
          exfalso
          apply nz
          change M.assembleLinear (CoordinateSplit.keep e Q w) (M.perm (Fin.castAdd X.k (Fin.natAdd X.n ξ))) = 0
          rw [assembleLinear_perm_left, CoordinateSplit.keep_right]
      | right j =>
        exfalso
        apply nz
        exact assembleLinear_perm_right M (CoordinateSplit.keep e Q w) j
    have bound := hf y support
    rw [dOrd.fderiv] at bound
    have same : ‖Qc (CoordinateSplit.keep e Q w)‖ = ‖(ord.comp Ad) y‖ := by
      have eq : Qc (CoordinateSplit.keep e Q w) = (appendCoordinates D.n e) (ord (Ad y), 0) := rfl
      rw [eq, LinearIsometryEquiv.norm_map, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      rfl
    have ysmall : ‖y‖ ≤ ‖w‖ :=
      (M.assembleLinear.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) M.assembleLinear_norm).trans
        (((CoordinateSplit.keep e Q).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (CoordinateSplit.keep_norm e Q))))
    rw [same]
    exact bound.trans (mul_le_mul_of_nonneg_left ysmall hq)
  obtain ⟨invT, normT⟩ := split_triangular_inverse Text (CoordinateSplit.read e Q free) (CoordinateSplit.place e Q) (CoordinateSplit.keep e Q) Pd Qc
    CoordinateSplit.read_place CoordinateSplit.read_keep CoordinateSplit.keep_place CoordinateSplit.keep_keep
    CoordinateSplit.split rows kept invP hq coupling
  have Tbound : ‖Text.inverse‖ ≤ K₂ * (η t ^ v)⁻¹ * (1 + K₃ * (η t ^ pw)⁻¹) + 1 := by
    refine normT.trans ?_
    have b1 := CoordinateSplit.place_norm e Q
    have b2 := CoordinateSplit.read_norm e Q free
    have b3 := CoordinateSplit.keep_norm e Q
    have n1 := norm_nonneg Pd.inverse
    calc ‖CoordinateSplit.place e Q‖ * ‖Pd.inverse‖ * (‖CoordinateSplit.read e Q free‖ + K₃ * (η t ^ pw)⁻¹) + ‖CoordinateSplit.keep e Q‖
        ≤ 1 * ‖Pd.inverse‖ * (1 + K₃ * (η t ^ pw)⁻¹) + 1 := by gcongr
      _ ≤ K₂ * (η t ^ v)⁻¹ * (1 + K₃ * (η t ^ pw)⁻¹) + 1 := by
          rw [one_mul]
          gcongr
  -- the square of the chain
  have src : sourceBlock (chainExt S M Q t z₀) = chainThrough S M Q t z₀ := funext fun i => Fin.append_left _ _ i
  obtain ⟨dΨ, iΨ, nΨ⟩ := hu
  rw [← src] at dΨ iΨ nΨ
  obtain ⟨dApp, iApp, nApp⟩ := appendMap_inverse (e := e) (chainSquare M Q Θ t) (chainExt S M Q t z₀) dΨ iΨ
  have actual : fderiv ℝ (M.square t) z₀ = (fderiv ℝ (appendMap (e := e) (chainSquare M Q Θ t)) (chainExt S M Q t z₀)).comp Text :=
    ((dApp.hasFDerivAt.comp _ dExt).congr_of_eventuallyEq
      (chain_square_germ hitsV hitsS M Q Qfree oldV Θ map t)).fderiv
  have hη1 : 1 ≤ (η t ^ u)⁻¹ := (one_le_inv₀ (pow_pos hη.1 u)).mpr (pow_le_one₀ hη.1.le hη.2)
  have appBound : ‖(fderiv ℝ (appendMap (e := e) (chainSquare M Q Θ t)) (chainExt S M Q t z₀)).inverse‖ ≤
      (K₁ + 1) * (η t ^ u)⁻¹ := by
    refine nApp.trans ?_
    nlinarith [nΨ]
  change (fderiv ℝ (M.square t) z₀).IsInvertible ∧
    ‖(fderiv ℝ (M.square t) z₀).inverse‖ ≤ (K₁ + 1) * (K₂ * (1 + K₃) + 1) * (η t ^ (u + v + pw))⁻¹
  rw [actual]
  refine ⟨iApp.comp invT, ?_⟩
  rw [iApp.inverse_comp_of_left]
  calc ‖Text.inverse.comp (fderiv ℝ (appendMap (e := e) (chainSquare M Q Θ t)) (chainExt S M Q t z₀)).inverse‖
      ≤ ‖Text.inverse‖ * ‖(fderiv ℝ (appendMap (e := e) (chainSquare M Q Θ t)) (chainExt S M Q t z₀)).inverse‖ :=
        opNorm_comp_le _ _
    _ ≤ (K₁ + 1) * (K₂ * (1 + K₃) + 1) * (η t ^ (u + v + pw))⁻¹ :=
        power_product' hη.1 hη.2 (by linarith) hK₂ hK₃ Tbound (norm_nonneg _) appBound

end chain

#print axioms chain_assemble_through
#print axioms chain_square_germ
#print axioms assembleLinear_place
#print axioms Layout.chain_composite_jacobian

end Hilbert16.CleanRoom
