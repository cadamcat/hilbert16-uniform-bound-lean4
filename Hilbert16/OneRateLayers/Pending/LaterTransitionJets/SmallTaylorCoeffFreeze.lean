import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Small Taylor coefficients after freezing undifferentiated arguments

Freezing the small arguments outside a set `S` at fixed values does not change
the small Taylor coefficients, at a point that already carries those values, of
orders supported in `S`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The point with the small arguments outside `S` replaced by the values `c`. -/
def freezeArgs {p n : ℕ} (S : Fin p → Prop) (c : Fin p → ℂ)
    (y : (Fin p → ℂ) × ComplexSpace n) : (Fin p → ℂ) × ComplexSpace n := by
  classical
  exact (fun t => if S t then y.1 t else c t, y.2)

/-- Iterated derivatives of an analytic function composed with an affine map. At a point
`y` whose image `L y + v` lies in the open set `U`, the `i`-th derivative of
`f ∘ (fun z => L z + v)` is the `i`-th derivative of `f` at `L y + v`, composed with the
linear part `L` in every argument. -/
private lemma iteratedFDeriv_comp_affine_of_analytic {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup G] [NormedSpace ℂ G] {f : E → G} {U : Set E}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (L : E →L[ℂ] E) (v y : E)
    (hy : L y + v ∈ U) (i : ℕ) :
    iteratedFDeriv ℂ i (f ∘ fun z => L z + v) y =
      (iteratedFDeriv ℂ i f (L y + v)).compContinuousLinearMap fun _ => L := by
  have hs : IsOpen ((fun w => w + v) ⁻¹' U) := hU.preimage (continuous_id.add continuous_const)
  have hLs : IsOpen (L ⁻¹' ((fun w => w + v) ⁻¹' U)) := hs.preimage L.continuous
  have hyS : L y ∈ (fun w => w + v) ⁻¹' U := hy
  have hyL : y ∈ L ⁻¹' ((fun w => w + v) ⁻¹' U) := hy
  have hF : ContDiffOn ℂ i (f ∘ fun w => w + v) ((fun w => w + v) ⁻¹' U) :=
    (hf.contDiffOn hU.uniqueDiffOn).comp (contDiff_id.add contDiff_const).contDiffOn
      (fun w hw => hw)
  have h1 := ContinuousLinearMap.iteratedFDerivWithin_comp_right (f := f ∘ fun w => w + v) L
    hF hs.uniqueDiffOn hLs.uniqueDiffOn (x := y) hyS (i := i) le_rfl
  have e1 : iteratedFDerivWithin ℂ i ((f ∘ fun w => w + v) ∘ L)
      (L ⁻¹' ((fun w => w + v) ⁻¹' U)) y = iteratedFDeriv ℂ i (f ∘ fun z => L z + v) y :=
    iteratedFDerivWithin_of_isOpen i hLs hyL
  have e2 : iteratedFDerivWithin ℂ i (f ∘ fun w => w + v) ((fun w => w + v) ⁻¹' U) (L y) =
      iteratedFDeriv ℂ i (f ∘ fun w => w + v) (L y) :=
    iteratedFDerivWithin_of_isOpen i hs hyS
  have e3 : iteratedFDeriv ℂ i (f ∘ fun w => w + v) (L y) = iteratedFDeriv ℂ i f (L y + v) :=
    iteratedFDeriv_comp_add_right i v (L y)
  rw [← e1, h1, e2, e3]

/-- Proof sketch. `freezeArgs S c = fun y => L y + v₀` with the continuous linear map
`L y := (fun t => if S t then y.1 t else 0, y.2)` and the constant `v₀ := (fun t => if S t then 0 else c t, 0)`;
`freezeArgs S c y = y` by `hyc`. On the open set `(freezeArgs S c) ⁻¹' U` (it contains `y`),
`iteratedFDeriv ℂ r (f ∘ freezeArgs S c) y = (iteratedFDeriv ℂ r f y).compContinuousLinearMap (fun _ => L)`
(`iteratedFDeriv_comp_add_right` for the translation, then
`ContinuousLinearMap.iteratedFDerivWithin_comp_right` on open sets, `iteratedFDerivWithin_of_isOpen`; or
induction on `r` with the chain rule). Every direction `(Pi.single t 1, 0)` used by `smallTaylorCoeff` has `β t ≠ 0`
(`t ∈ multiIndexList β`, `List.mem_flatMap`, `List.mem_replicate`), so `S t` by `hβ` and `L` fixes it; the
denominators `∏ β_t!` agree. -/
theorem smallTaylorCoeff_comp_freezeArgs {p n : ℕ} (S : Fin p → Prop) (c : Fin p → ℂ)
    {f : (Fin p → ℂ) × ComplexSpace n → ℂ} {U : Set ((Fin p → ℂ) × ComplexSpace n)}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) {y : (Fin p → ℂ) × ComplexSpace n} (hyU : y ∈ U)
    (hyc : ∀ t, ¬ S t → y.1 t = c t) (β : Fin p → ℕ) (hβ : ∀ t, β t ≠ 0 → S t) :
    smallTaylorCoeff (f ∘ freezeArgs S c) y β = smallTaylorCoeff f y β := by
  classical
  obtain ⟨L, hL⟩ : ∃ L : (Fin p → ℂ) × ComplexSpace n →L[ℂ] (Fin p → ℂ) × ComplexSpace n,
      ∀ z : (Fin p → ℂ) × ComplexSpace n, L z = (fun t => if S t then z.1 t else 0, z.2) := by
    refine ⟨(ContinuousLinearMap.pi (fun t : Fin p =>
      if S t then (ContinuousLinearMap.proj t : (Fin p → ℂ) →L[ℂ] ℂ) else 0)).prodMap
      (ContinuousLinearMap.id ℂ (ComplexSpace n)), fun z => ?_⟩
    obtain ⟨z1, z2⟩ := z
    refine Prod.ext (funext fun t => ?_) rfl
    by_cases h : S t <;> simp [h]
  obtain ⟨v0, hv0⟩ : ∃ v0 : (Fin p → ℂ) × ComplexSpace n,
      v0 = (fun t => if S t then 0 else c t, 0) := ⟨_, rfl⟩
  have hfa : ∀ z : (Fin p → ℂ) × ComplexSpace n,
      freezeArgs S c z = (fun t => if S t then z.1 t else c t, z.2) := fun z => rfl
  have hfz : ∀ z : (Fin p → ℂ) × ComplexSpace n, freezeArgs S c z = L z + v0 := by
    intro z
    obtain ⟨z1, z2⟩ := z
    rw [hL, hv0, hfa]
    refine Prod.ext (funext fun t => ?_) ?_
    · by_cases h : S t <;> simp [h]
    · simp
  have hfix : freezeArgs S c y = y := by
    rw [hfa]
    refine Prod.ext (funext fun t => ?_) rfl
    by_cases h : S t
    · simp [h]
    · simp [h, hyc t h]
  have hLy : L y + v0 = y := by
    rw [← hfz y, hfix]
  have hmem : ∀ t ∈ multiIndexList β, S t := by
    intro t ht
    unfold multiIndexList at ht
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.1 ht
    obtain ⟨hne, rfl⟩ := List.mem_replicate.1 ha
    exact hβ _ hne
  have hdir1 : ∀ t : Fin p, S t →
      L ((Pi.single t 1 : Fin p → ℂ), (0 : ComplexSpace n)) =
        ((Pi.single t 1 : Fin p → ℂ), (0 : ComplexSpace n)) := by
    intro t ht
    rw [hL]
    refine Prod.ext (funext fun u => ?_) rfl
    by_cases hu : u = t
    · subst hu
      simp [ht]
    · simp [hu]
  have hdir : ∀ r : Fin (multiIndexList β).length,
      L ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ComplexSpace n)) =
        ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ComplexSpace n)) :=
    fun r => hdir1 _ (hmem _ (List.get_mem _ r))
  have hcomp : f ∘ freezeArgs S c = f ∘ fun z => L z + v0 := by
    funext z
    exact congrArg f (hfz z)
  unfold smallTaylorCoeff
  rw [hcomp, iteratedFDeriv_comp_affine_of_analytic hU hf L v0 y
    (by rw [hLy]; exact hyU) (multiIndexList β).length, hLy]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  congr 1
  funext r
  exact hdir r

end Hilbert16.OneRateLayers
