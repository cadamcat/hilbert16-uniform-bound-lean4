import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Taylor coefficients of homogeneous functions -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Scaling the small arguments of a set `S` of slots by `c`. -/
def slotScale {p : ℕ} (S : Finset (Fin p)) (c : ℂ) (v : Fin p → ℂ) : Fin p → ℂ :=
  fun t => if t ∈ S then c * v t else v t

private lemma slotScale_add {p : ℕ} (S : Finset (Fin p)) (c : ℂ) (v w : Fin p → ℂ) :
    slotScale S c (v + w) = slotScale S c v + slotScale S c w := by
  funext t
  simp only [slotScale, Pi.add_apply]
  split_ifs <;> ring

private lemma slotScale_smul {p : ℕ} (S : Finset (Fin p)) (c r : ℂ) (v : Fin p → ℂ) :
    slotScale S c (r • v) = r • slotScale S c v := by
  funext t
  simp only [slotScale, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma slotScale_inv_comp {p : ℕ} (S : Finset (Fin p)) (v : Fin p → ℂ) :
    slotScale S 2⁻¹ (slotScale S 2 v) = v := by
  funext t
  by_cases h : t ∈ S <;> simp [slotScale, h]

private lemma slotScale_comp_inv {p : ℕ} (S : Finset (Fin p)) (v : Fin p → ℂ) :
    slotScale S 2 (slotScale S 2⁻¹ v) = v := by
  funext t
  by_cases h : t ∈ S <;> simp [slotScale, h]

private lemma slotScale_eq_self {p : ℕ} (S : Finset (Fin p)) (c : ℂ) (v : Fin p → ℂ)
    (hv : ∀ t ∈ S, v t = 0) : slotScale S c v = v := by
  funext t
  by_cases h : t ∈ S
  · simp [slotScale, h, hv t h]
  · simp [slotScale, h]

private lemma slotScale_single {p : ℕ} (S : Finset (Fin p)) (t : Fin p) :
    slotScale S 2 (Pi.single t 1) = (if t ∈ S then (2 : ℂ) else 1) • Pi.single t 1 := by
  funext s
  by_cases hs : s = t
  · rw [hs]
    by_cases h : t ∈ S <;> simp [slotScale, h]
  · simp [slotScale, hs]

/-- Scaling the slots of `S` by `2` is a continuous linear automorphism of the small-argument
space. -/
private lemma exists_slotScale_equiv {p : ℕ} (S : Finset (Fin p)) :
    ∃ L : ((Fin p → ℂ) × (ℂ × ComplexSpace n)) ≃L[ℂ] ((Fin p → ℂ) × (ℂ × ComplexSpace n)),
      ∀ x, L x = (slotScale S 2 x.1, x.2) := by
  let e : ((Fin p → ℂ) × (ℂ × ComplexSpace n)) ≃ₗ[ℂ] ((Fin p → ℂ) × (ℂ × ComplexSpace n)) :=
    { toFun := fun x => (slotScale S 2 x.1, x.2)
      invFun := fun x => (slotScale S 2⁻¹ x.1, x.2)
      map_add' := fun x y => by simp [slotScale_add]
      map_smul' := fun c x => by simp [slotScale_smul]
      left_inv := fun x => by simp [slotScale_inv_comp]
      right_inv := fun x => by simp [slotScale_comp_inv] }
  exact ⟨e.toContinuousLinearEquiv, fun x => rfl⟩

/-- The product of the scaling factors over the directions of a multi-index is `2` raised to the
total weight of the slots of `S`. -/
private lemma prod_slot_multiIndexList {p : ℕ} (S : Finset (Fin p)) (β : Fin p → ℕ) :
    ∏ i : Fin (multiIndexList β).length,
      (if (multiIndexList β).get i ∈ S then (2 : ℂ) else 1) = (2 : ℂ) ^ (∑ t ∈ S, β t) := by
  have hlist : ∏ i : Fin (multiIndexList β).length,
      (if (multiIndexList β).get i ∈ S then (2 : ℂ) else 1) =
        ((multiIndexList β).map (fun t => if t ∈ S then (2 : ℂ) else 1)).prod := by
    rw [← Fin.prod_ofFn]
    congr 1
    conv_rhs => rw [← List.ofFn_get (multiIndexList β)]
    rw [List.map_ofFn]
    rfl
  rw [hlist]
  simp only [multiIndexList, List.flatMap, List.map_flatten, List.prod_flatten, List.map_map,
    Function.comp_def, List.map_replicate, List.prod_replicate]
  rw [← Fin.prod_univ_def]
  have hpow : ∀ a : Fin p, (if a ∈ S then (2 : ℂ) else 1) ^ β a =
      (2 : ℂ) ^ (if a ∈ S then β a else 0) := by
    intro a
    split_ifs <;> simp
  rw [Finset.prod_congr rfl (fun a _ => hpow a), Finset.prod_pow_eq_pow_sum, Finset.sum_ite_mem,
    Finset.univ_inter]

/-- A function homogeneous of degree `d` in the slots of `S` has vanishing Taylor coefficients in
the slots at a point where the slots of `S` vanish, except in the total `S`-degree `d`.

Proof sketch: the map `L : y ↦ (slotScale S 2 y.1, y.2)` is continuous linear and fixes `y₀`
(`y₀.1 t = 0` on `S`). From `hom 2`, `f ∘ L = (2 : ℂ) ^ d • f` as functions, so
`iteratedFDeriv ℂ r (f ∘ L) y₀ = 2 ^ d • iteratedFDeriv ℂ r f y₀` (`iteratedFDeriv_const_smul_apply`).
On the other hand `iteratedFDeriv ℂ r (f ∘ L) y₀ = (iteratedFDeriv ℂ r f (L y₀)).compContinuousLinearMap
(fun _ => L)` (`ContinuousLinearMap.iteratedFDeriv_comp_right` with `ContDiffAt` from `hf`, or its
`Within` version on a neighbourhood with `IsOpen.uniqueDiffOn`). Evaluated at the directions
`(Pi.single (multiIndexList β).get i 1, 0)` of `smallTaylorCoeffParam` (`PrefixShifts.lean:1936`), each
`L`-image is the direction times `2` if its slot lies in `S` and itself otherwise; by multilinearity
(`ContinuousMultilinearMap.map_smul_univ` or `map_smul` one argument at a time) the value is multiplied
by `2 ^ (Σ_{t ∈ S} β t)` (the number of directions in `S`: `multiIndexList` counts each `t` with
multiplicity `β t`, `List.count`/`List.flatMap` lemmas). So `2 ^ (Σ_S β) · c = 2 ^ d · c` with `c` the
iterated derivative value, hence `c = 0` (`pow_right_injective₀` for `2 ≠ 1`), and the coefficient
vanishes. Source: `07-regular.tex:436–447`. -/
theorem smallTaylorCoeffParam_eq_zero_of_homogeneous {p : ℕ}
    (f : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ) (S : Finset (Fin p)) (d : ℕ)
    (hom : ∀ (c : ℂ) (y : (Fin p → ℂ) × (ℂ × ComplexSpace n)),
      f (slotScale S c y.1, y.2) = c ^ d * f y)
    (y₀ : (Fin p → ℂ) × (ℂ × ComplexSpace n)) (hy₀ : ∀ t ∈ S, y₀.1 t = 0)
    (hf : AnalyticAt ℂ f y₀) (β : Fin p → ℕ) (hβ : ∑ t ∈ S, β t ≠ d) :
    smallTaylorCoeffParam f y₀ β = 0 := by
  obtain ⟨L, hL⟩ := exists_slotScale_equiv S
  have hLy₀ : L y₀ = y₀ := by
    rw [hL]
    exact Prod.ext (slotScale_eq_self S 2 y₀.1 hy₀) rfl
  have hfL : (fun y => f (L y)) = fun y => (2 : ℂ) ^ d • f y := by
    funext y
    rw [hL, smul_eq_mul]
    exact hom 2 y
  have hcomp := L.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (L y₀))
    (multiIndexList β).length
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at hcomp
  rw [hLy₀] at hcomp
  have hL1 : iteratedFDeriv ℂ (multiIndexList β).length (fun y => f (L y)) y₀ =
      (iteratedFDeriv ℂ (multiIndexList β).length f y₀).compContinuousLinearMap
        fun _ => (L : ((Fin p → ℂ) × (ℂ × ComplexSpace n)) →L[ℂ]
          ((Fin p → ℂ) × (ℂ × ComplexSpace n))) :=
    hcomp
  have hL2 : iteratedFDeriv ℂ (multiIndexList β).length (fun y => f (L y)) y₀ =
      (2 : ℂ) ^ d • iteratedFDeriv ℂ (multiIndexList β).length f y₀ := by
    rw [hfL]
    exact iteratedFDeriv_const_smul_apply' hf.contDiffAt
  set M := iteratedFDeriv ℂ (multiIndexList β).length f y₀
  set v : Fin (multiIndexList β).length → (Fin p → ℂ) × (ℂ × ComplexSpace n) :=
    fun i => ((Pi.single ((multiIndexList β).get i) 1 : Fin p → ℂ), (0 : ℂ × ComplexSpace n)) with hv
  set c : Fin (multiIndexList β).length → ℂ :=
    fun i => if (multiIndexList β).get i ∈ S then (2 : ℂ) else 1 with hc
  have hLv : ∀ i, L (v i) = c i • v i := by
    intro i
    simp only [hv, hc, hL, slotScale_single, Prod.smul_mk, smul_zero]
  have hsm : (2 : ℂ) ^ d • M v = (∏ i, c i) • M v := by
    calc (2 : ℂ) ^ d • M v
        = iteratedFDeriv ℂ (multiIndexList β).length (fun y => f (L y)) y₀ v := by
          rw [hL2]; rfl
      _ = M (fun i => L (v i)) := by rw [hL1]; rfl
      _ = M (fun i => c i • v i) := by simp only [hLv]
      _ = (∏ i, c i) • M v := ContinuousMultilinearMap.map_smul_univ M c v
  have hprod : ∏ i, c i = (2 : ℂ) ^ (∑ t ∈ S, β t) := prod_slot_multiIndexList S β
  rw [hprod, smul_eq_mul, smul_eq_mul] at hsm
  have hne : (2 : ℂ) ^ d - (2 : ℂ) ^ (∑ t ∈ S, β t) ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    apply hβ
    have h' : (2 : ℕ) ^ d = 2 ^ (∑ t ∈ S, β t) := by exact_mod_cast h
    exact (Nat.pow_right_injective le_rfl h').symm
  have hM0 : M v = 0 := by
    have h2 : ((2 : ℂ) ^ d - (2 : ℂ) ^ (∑ t ∈ S, β t)) * M v = 0 := by
      rw [sub_mul, hsm, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left hne
  unfold smallTaylorCoeffParam
  rw [div_eq_zero_iff]
  exact Or.inl hM0

end Hilbert16.AdditiveA
