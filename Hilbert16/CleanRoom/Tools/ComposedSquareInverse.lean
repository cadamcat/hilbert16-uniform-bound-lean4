import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessEstimate
import Hilbert16.CleanRoom.Tools.RegularPrefixBackJacobian
/-! # The inverse of a composite square map

A square map which agrees near a point with a composite of two maps whose
derivatives are invertible has an invertible derivative there, and the norm of
its inverse is at most the product of the two inverse norms. A square map of
the physical block which keeps the exogenous block unchanged has an inverse of
norm at most that of the physical part plus one. So inverse power losses add
along a chain of square maps. Source: `05-elimination.tex:184–201,800–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set ContinuousLinearMap Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- Two invertible square maps compose to an invertible map whose inverse has
at most the product of the two inverse norms. -/
theorem inverse_of_composed_invertible {N : ℕ} (f g : Space N →L[ℝ] Space N)
    (hf : f.IsInvertible) (hg : g.IsInvertible) :
    (g ∘L f).IsInvertible ∧ ‖(g ∘L f).inverse‖ ≤ ‖f.inverse‖ * ‖g.inverse‖ := by
  refine inverse_of_lower_bound (g ∘L f) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
  calc
    ‖v‖ = ‖f.inverse (f v)‖ := by rw [hf.inverse_apply_self]
    _ ≤ ‖f.inverse‖ * ‖f v‖ := f.inverse.le_opNorm _
    _ = ‖f.inverse‖ * ‖g.inverse (g (f v))‖ := by rw [hg.inverse_apply_self]
    _ ≤ ‖f.inverse‖ * (‖g.inverse‖ * ‖g (f v)‖) :=
      mul_le_mul_of_nonneg_left (g.inverse.le_opNorm _) (norm_nonneg _)
    _ = ‖f.inverse‖ * ‖g.inverse‖ * ‖(g ∘L f) v‖ := by rw [comp_apply]; ring

/-- A map which agrees near a point with a composite of two maps with
invertible derivatives has an invertible derivative there, with at most the
product of the two inverse norms. -/
theorem inverse_of_local_composition {N : ℕ} (f g h : Space N → Space N) (x : Space N)
    (eq : f =ᶠ[𝓝 x] h ∘ g) (dg : DifferentiableAt ℝ g x) (dh : DifferentiableAt ℝ h (g x))
    (ig : (fderiv ℝ g x).IsInvertible) (ih : (fderiv ℝ h (g x)).IsInvertible) :
    (fderiv ℝ f x).IsInvertible ∧
      ‖(fderiv ℝ f x).inverse‖ ≤ ‖(fderiv ℝ g x).inverse‖ * ‖(fderiv ℝ h (g x)).inverse‖ := by
  have hfd : fderiv ℝ f x = fderiv ℝ h (g x) ∘L fderiv ℝ g x := by
    rw [eq.fderiv_eq]
    exact fderiv_comp x dh dg
  rw [hfd]
  exact inverse_of_composed_invertible _ _ ig ih

/-- A square map of the physical block, the exogenous block kept unchanged. -/
def appendIdentity {n e : ℕ} (ψ : Space n → Space n) (x : Space (n+e)) : Space (n+e) :=
  Fin.append (ψ (sourceBlock x)) (unknownBlock x)

/-- A square map of the physical block which keeps the exogenous block has an
invertible derivative where the physical part has one, with at most the
physical inverse norm plus one. -/
theorem appendIdentity_inverse {n e : ℕ} (ψ : Space n → Space n) (z : Space (n+e))
    (dψ : DifferentiableAt ℝ ψ (sourceBlock z)) (iψ : (fderiv ℝ ψ (sourceBlock z)).IsInvertible) :
    DifferentiableAt ℝ (appendIdentity ψ) z ∧ (fderiv ℝ (appendIdentity ψ) z).IsInvertible ∧
      ‖(fderiv ℝ (appendIdentity ψ) z).inverse‖ ≤ ‖(fderiv ℝ ψ (sourceBlock z)).inverse‖ + 1 := by
  let pack := (appendCoordinates n e).toContinuousLinearEquiv
  let first := fst ℝ (Space n) (Space e) ∘L pack.symm.toContinuousLinearMap
  let second := snd ℝ (Space n) (Space e) ∘L pack.symm.toContinuousLinearMap
  let D := fderiv ℝ ψ (sourceBlock z)
  let J := pack.toContinuousLinearMap ∘L (D ∘L first).prod second
  have part (x : Space (n+e)) : ‖first x‖ ≤ ‖x‖ ∧ ‖second x‖ ≤ ‖x‖ := by
    have eq := (appendCoordinates n e).symm.norm_map x
    rw [Prod.norm_def] at eq
    exact ⟨(le_max_left _ _).trans_eq eq, (le_max_right _ _).trans_eq eq⟩
  have whole (x : Space (n+e)) : ‖x‖ = max ‖first x‖ ‖second x‖ := by
    have eq := (appendCoordinates n e).symm.norm_map x
    rw [Prod.norm_def] at eq
    exact eq.symm
  have src : (fun x : Space (n+e) => sourceBlock x) = first := by
    funext x i
    rfl
  have unk : (fun x : Space (n+e) => unknownBlock x) = second := by
    funext x i
    rfl
  have form : appendIdentity ψ = fun x => pack (ψ (first x), second x) := by
    funext x
    change Fin.append (ψ (sourceBlock x)) (unknownBlock x) = Fin.append (ψ (first x)) (second x)
    rw [show sourceBlock x = first x from congrFun src x, show unknownBlock x = second x from congrFun unk x]
  have dψ' : DifferentiableAt ℝ ψ (first z) := by
    rw [← show sourceBlock z = first z from congrFun src z]
    exact dψ
  have hder : HasFDerivAt (appendIdentity ψ) J z := by
    rw [form]
    have inner : HasFDerivAt (fun x => (ψ (first x), second x)) ((D ∘L first).prod second) z := by
      have hψ : HasFDerivAt ψ D (first z) := by
        change HasFDerivAt ψ (fderiv ℝ ψ (sourceBlock z)) (first z)
        rw [show sourceBlock z = first z from congrFun src z]
        exact dψ'.hasFDerivAt
      exact (hψ.comp z first.hasFDerivAt).prodMk second.hasFDerivAt
    exact pack.toContinuousLinearMap.hasFDerivAt.comp z inner
  refine ⟨hder.differentiableAt, ?_⟩
  rw [hder.fderiv]
  refine inverse_of_lower_bound J (add_nonneg (norm_nonneg D.inverse) zero_le_one) fun v => ?_
  have image : ‖J v‖ = max ‖D (first v)‖ ‖second v‖ := by
    change ‖appendCoordinates n e (D (first v), second v)‖ = _
    rw [LinearIsometryEquiv.norm_map, Prod.norm_def]
  have firstBound : ‖first v‖ ≤ ‖D.inverse‖ * ‖D (first v)‖ := by
    calc ‖first v‖ = ‖D.inverse (D (first v))‖ := by rw [iψ.inverse_apply_self]
      _ ≤ ‖D.inverse‖ * ‖D (first v)‖ := D.inverse.le_opNorm _
  rw [whole v, image]
  apply max_le
  · calc ‖first v‖ ≤ ‖D.inverse‖ * ‖D (first v)‖ := firstBound
      _ ≤ (‖D.inverse‖ + 1) * max ‖D (first v)‖ ‖second v‖ :=
        mul_le_mul (le_add_of_nonneg_right zero_le_one) (le_max_left _ _) (norm_nonneg _)
          (add_nonneg (norm_nonneg _) zero_le_one)
  · calc ‖second v‖ ≤ max ‖D (first v)‖ ‖second v‖ := le_max_right _ _
      _ ≤ (‖D.inverse‖ + 1) * max ‖D (first v)‖ ‖second v‖ :=
        le_mul_of_one_le_left (le_trans (norm_nonneg _) (le_max_right _ _))
          (le_add_of_nonneg_left (norm_nonneg _))

/-- Inverse power losses add along maps which agree eventually, near the
selected points, with a composite of two maps with power inverse bounds. -/
theorem eventual_inverse_of_composition {N : ℕ} (f g h : ℕ → Space N → Space N) (point : ℕ → Space N)
    (ρ : ℕ → ℝ) (ℓ₁ ℓ₂ : ℕ)
    (factor : ∀ᶠ a in atTop, f a =ᶠ[𝓝 (point a)] h a ∘ g a)
    (dg : ∀ᶠ a in atTop, DifferentiableAt ℝ (g a) (point a))
    (dh : ∀ᶠ a in atTop, DifferentiableAt ℝ (h a) (g a (point a)))
    (Jg : ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, (fderiv ℝ (g a) (point a)).IsInvertible ∧
      ‖(fderiv ℝ (g a) (point a)).inverse‖ ≤ K * (ρ a ^ ℓ₁)⁻¹)
    (Jh : ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, (fderiv ℝ (h a) (g a (point a))).IsInvertible ∧
      ‖(fderiv ℝ (h a) (g a (point a))).inverse‖ ≤ K * (ρ a ^ ℓ₂)⁻¹)
    (pos : ∀ᶠ a in atTop, 0 < ρ a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, (fderiv ℝ (f a) (point a)).IsInvertible ∧
      ‖(fderiv ℝ (f a) (point a)).inverse‖ ≤ K * (ρ a ^ (ℓ₁ + ℓ₂))⁻¹ := by
  obtain ⟨K₁, hK₁, b₁⟩ := Jg
  obtain ⟨K₂, hK₂, b₂⟩ := Jh
  refine ⟨K₁ * K₂, mul_pos hK₁ hK₂, ?_⟩
  filter_upwards [factor, dg, dh, b₁, b₂, pos] with a hf hg hh ha hb hp
  obtain ⟨inv, norm⟩ := inverse_of_local_composition (f a) (g a) (h a) (point a) hf hg hh ha.1 hb.1
  refine ⟨inv, norm.trans ?_⟩
  have e : K₁ * K₂ * (ρ a ^ (ℓ₁ + ℓ₂))⁻¹ = (K₁ * (ρ a ^ ℓ₁)⁻¹) * (K₂ * (ρ a ^ ℓ₂)⁻¹) := by
    rw [pow_add, mul_inv]
    ring
  rw [e]
  exact mul_le_mul ha.2 hb.2 (norm_nonneg _) (mul_nonneg hK₁.le (inv_nonneg.mpr (pow_nonneg hp.le _)))

/-- A square map of the physical block with a power inverse bound, the
exogenous block kept, has the same inverse power loss. -/
theorem eventual_appendIdentity_inverse {n e : ℕ} (ψ : ℕ → Space n → Space n) (point : ℕ → Space (n+e))
    (ρ : ℕ → ℝ) (ℓ : ℕ) (dψ : ∀ᶠ a in atTop, DifferentiableAt ℝ (ψ a) (sourceBlock (point a)))
    (Jψ : ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, (fderiv ℝ (ψ a) (sourceBlock (point a))).IsInvertible ∧
      ‖(fderiv ℝ (ψ a) (sourceBlock (point a))).inverse‖ ≤ K * (ρ a ^ ℓ)⁻¹)
    (unit : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1) :
    (∀ᶠ a in atTop, DifferentiableAt ℝ (appendIdentity (e := e) (ψ a)) (point a)) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, (fderiv ℝ (appendIdentity (e := e) (ψ a)) (point a)).IsInvertible ∧
      ‖(fderiv ℝ (appendIdentity (e := e) (ψ a)) (point a)).inverse‖ ≤ K * (ρ a ^ ℓ)⁻¹ := by
  obtain ⟨K, hK, bound⟩ := Jψ
  refine ⟨?_, K + 1, by positivity, ?_⟩
  · filter_upwards [dψ, bound] with a hd hb
    exact (appendIdentity_inverse (ψ a) (point a) hd hb.1).1
  · filter_upwards [dψ, bound, unit] with a hd hb hu
    obtain ⟨_, inv, norm⟩ := appendIdentity_inverse (ψ a) (point a) hd hb.1
    refine ⟨inv, norm.trans ?_⟩
    have one : 1 ≤ (ρ a ^ ℓ)⁻¹ := one_le_inv₀ (pow_pos hu.1 _) |>.mpr (pow_le_one₀ hu.1.le hu.2)
    calc ‖(fderiv ℝ (ψ a) (sourceBlock (point a))).inverse‖ + 1 ≤ K * (ρ a ^ ℓ)⁻¹ + (ρ a ^ ℓ)⁻¹ :=
          add_le_add hb.2 one
      _ = (K + 1) * (ρ a ^ ℓ)⁻¹ := by ring

/-- Two invertible maps between possibly different spaces compose to an
invertible map whose inverse has at most the product of the two inverse norms. -/
theorem inverse_of_composition_between {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E →L[ℝ] F) (g : F →L[ℝ] G) (hf : f.IsInvertible) (hg : g.IsInvertible) :
    (g ∘L f).IsInvertible ∧ ‖(g ∘L f).inverse‖ ≤ ‖f.inverse‖ * ‖g.inverse‖ := by
  refine ⟨hg.comp hf, ?_⟩
  rw [hg.inverse_comp_of_left]
  exact opNorm_comp_le _ _

/-- A map which agrees near a point with a composite of two maps with
invertible derivatives, between possibly different coordinate spaces, has an
invertible derivative there, with at most the product of the inverse norms. -/
theorem inverse_of_local_composition_between {N M N' : ℕ} (f : Space N → Space N') (g : Space N → Space M)
    (h : Space M → Space N') (x : Space N)
    (eq : f =ᶠ[𝓝 x] h ∘ g) (dg : DifferentiableAt ℝ g x) (dh : DifferentiableAt ℝ h (g x))
    (ig : (fderiv ℝ g x).IsInvertible) (ih : (fderiv ℝ h (g x)).IsInvertible) :
    DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).IsInvertible ∧
      ‖(fderiv ℝ f x).inverse‖ ≤ ‖(fderiv ℝ g x).inverse‖ * ‖(fderiv ℝ h (g x)).inverse‖ := by
  have hfd : fderiv ℝ f x = fderiv ℝ h (g x) ∘L fderiv ℝ g x := by
    rw [eq.fderiv_eq]
    exact fderiv_comp x dh dg
  refine ⟨(dh.comp x dg).congr_of_eventuallyEq eq, ?_⟩
  rw [hfd]
  exact inverse_of_composition_between _ _ ig ih

/-- A map of the physical block into another physical block, the exogenous
block kept unchanged. -/
def appendMap {n n' e : ℕ} (ψ : Space n → Space n') (x : Space (n+e)) : Space (n'+e) :=
  Fin.append (ψ (sourceBlock x)) (unknownBlock x)

/-- A map of the physical block which keeps the exogenous block has an
invertible derivative where the physical part has one, with at most the
physical inverse norm plus one. -/
theorem appendMap_inverse {n n' e : ℕ} (ψ : Space n → Space n') (z : Space (n+e))
    (dψ : DifferentiableAt ℝ ψ (sourceBlock z)) (iψ : (fderiv ℝ ψ (sourceBlock z)).IsInvertible) :
    DifferentiableAt ℝ (appendMap (e := e) ψ) z ∧ (fderiv ℝ (appendMap (e := e) ψ) z).IsInvertible ∧
      ‖(fderiv ℝ (appendMap (e := e) ψ) z).inverse‖ ≤ ‖(fderiv ℝ ψ (sourceBlock z)).inverse‖ + 1 := by
  let pack := (appendCoordinates n e).toContinuousLinearEquiv
  let pack' := (appendCoordinates n' e).toContinuousLinearEquiv
  let first := fst ℝ (Space n) (Space e) ∘L pack.symm.toContinuousLinearMap
  let second := snd ℝ (Space n) (Space e) ∘L pack.symm.toContinuousLinearMap
  let first' := fst ℝ (Space n') (Space e) ∘L pack'.symm.toContinuousLinearMap
  let second' := snd ℝ (Space n') (Space e) ∘L pack'.symm.toContinuousLinearMap
  let D := fderiv ℝ ψ (sourceBlock z)
  let J := pack'.toContinuousLinearMap ∘L (D ∘L first).prod second
  let Jinv := pack.toContinuousLinearMap ∘L (D.inverse ∘L first').prod second'
  have src : (fun x : Space (n+e) => sourceBlock x) = first := by
    funext x i
    rfl
  have unk : (fun x : Space (n+e) => unknownBlock x) = second := by
    funext x i
    rfl
  have form : appendMap (e := e) ψ = fun x => pack' (ψ (first x), second x) := by
    funext x
    change Fin.append (ψ (sourceBlock x)) (unknownBlock x) = Fin.append (ψ (first x)) (second x)
    rw [show sourceBlock x = first x from congrFun src x, show unknownBlock x = second x from congrFun unk x]
  have hder : HasFDerivAt (appendMap (e := e) ψ) J z := by
    rw [form]
    have hψ : HasFDerivAt ψ D (first z) := by
      change HasFDerivAt ψ (fderiv ℝ ψ (sourceBlock z)) (first z)
      rw [show sourceBlock z = first z from congrFun src z]
      exact (show DifferentiableAt ℝ ψ (first z) from (congrFun src z) ▸ dψ).hasFDerivAt
    exact pack'.toContinuousLinearMap.hasFDerivAt.comp z
      ((hψ.comp z first.hasFDerivAt).prodMk second.hasFDerivAt)
  have left : ∀ x, Jinv (J x) = x := by
    intro x
    change pack (D.inverse (first' (pack' (D (first x), second x))), second' (pack' (D (first x), second x))) = x
    have e₁ : first' (pack' (D (first x), second x)) = D (first x) := by
      change (pack'.symm (pack' (D (first x), second x))).1 = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
    have e₂ : second' (pack' (D (first x), second x)) = second x := by
      change (pack'.symm (pack' (D (first x), second x))).2 = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
    rw [e₁, e₂, iψ.inverse_apply_self]
    change pack ((pack.symm x).1, (pack.symm x).2) = x
    rw [Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]
  have right : ∀ y, J (Jinv y) = y := by
    intro y
    change pack' (D (first (pack (D.inverse (first' y), second' y))), second (pack (D.inverse (first' y), second' y))) = y
    have e₁ : first (pack (D.inverse (first' y), second' y)) = D.inverse (first' y) := by
      change (pack.symm (pack (D.inverse (first' y), second' y))).1 = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
    have e₂ : second (pack (D.inverse (first' y), second' y)) = second' y := by
      change (pack.symm (pack (D.inverse (first' y), second' y))).2 = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
    rw [e₁, e₂, iψ.self_apply_inverse]
    change pack' ((pack'.symm y).1, (pack'.symm y).2) = y
    rw [Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]
  let equiv : Space (n+e) ≃L[ℝ] Space (n'+e) := ContinuousLinearEquiv.equivOfInverse J Jinv left right
  have invJ : J.IsInvertible := ⟨equiv, rfl⟩
  have inverseEq : J.inverse = Jinv := by
    rw [show J = (equiv : Space (n+e) →L[ℝ] Space (n'+e)) from rfl, ContinuousLinearMap.inverse_equiv]
    rfl
  refine ⟨hder.differentiableAt, ?_⟩
  rw [hder.fderiv]
  refine ⟨invJ, ?_⟩
  rw [inverseEq]
  refine opNorm_le_bound _ (add_nonneg (norm_nonneg _) zero_le_one) fun y => ?_
  have whole' : ‖y‖ = max ‖first' y‖ ‖second' y‖ := by
    have eq := (appendCoordinates n' e).symm.norm_map y
    rw [Prod.norm_def] at eq
    exact eq.symm
  change ‖appendCoordinates n e (D.inverse (first' y), second' y)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map, Prod.norm_def]
  have hy₁ : ‖first' y‖ ≤ ‖y‖ := whole' ▸ le_max_left _ _
  have hy₂ : ‖second' y‖ ≤ ‖y‖ := whole' ▸ le_max_right _ _
  apply max_le
  · calc ‖D.inverse (first' y)‖ ≤ ‖D.inverse‖ * ‖first' y‖ := D.inverse.le_opNorm _
      _ ≤ ‖D.inverse‖ * ‖y‖ := mul_le_mul_of_nonneg_left hy₁ (norm_nonneg _)
      _ ≤ (‖D.inverse‖ + 1) * ‖y‖ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  · calc ‖second' y‖ ≤ ‖y‖ := hy₂
      _ ≤ (‖D.inverse‖ + 1) * ‖y‖ := le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_left (norm_nonneg _))

#print axioms inverse_of_composed_invertible
#print axioms inverse_of_local_composition
#print axioms appendIdentity_inverse
#print axioms eventual_inverse_of_composition
#print axioms eventual_appendIdentity_inverse
#print axioms inverse_of_composition_between
#print axioms inverse_of_local_composition_between
#print axioms appendMap_inverse

end Hilbert16.CleanRoom
