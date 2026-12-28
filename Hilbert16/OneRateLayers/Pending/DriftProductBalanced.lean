import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerComposition
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerDriftProduct
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalEquations
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalPolynomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerImbalance
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRightCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.FormalBasics
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
import Hilbert16.OneRateLayers.Pending.OneRateBoxOpen
/-!
# The drift product vanishes on balanced indices
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

private theorem layerFormalPolynomial_coeff {S : LayerSpec} (c : LayerFormalArray S)
    (d : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (a : Fin (layerFastDimension S + 1) →₀ ℕ) :
    (layerFormalPolynomial S c d x).coeff a =
      if ∑ i, a i ≤ d then c (a (Fin.last _)) (fun i => a (Fin.castSucc i)) x else 0 := by
  unfold layerFormalPolynomial
  rw [finiteFastPolynomial_coeff]
  rfl

private theorem layerImbalance_add_of_add {S : LayerSpec}
    {μ₁ μ₂ μ : LayerFastIndex S} (h : ∀ i, μ₁ i + μ₂ i = μ i) :
    layerImbalance S μ₁ + layerImbalance S μ₂ = layerImbalance S μ := by
  have hleft : layerLeftCharge S μ = layerLeftCharge S μ₁ + layerLeftCharge S μ₂ := by
    unfold layerLeftCharge
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← h (Fin.castAdd S.right.count i), Nat.mul_add]
  have hright : layerRightCharge S μ = layerRightCharge S μ₁ + layerRightCharge S μ₂ := by
    unfold layerRightCharge
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← h (Fin.natAdd S.left.count i), Nat.mul_add]
  unfold layerImbalance
  rw [hleft, hright]
  push_cast
  ring

/- Proof sketch. Unfold `layerDriftProduct` and expand the coefficient of the product (`MvPolynomial.coeff_mul`: sum over `Finset.antidiagonal m`, `m = Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ)`); show every term is zero. Coefficients of `layerFormalPolynomial` by `finiteFastPolynomial_coeff`. For a pair `(β, γ)` with `β + γ = m`: if `N.drift (γ last) γ' x ≠ 0` (`γ'` the fast part `fun i => γ (Fin.castAdd 1 i)`), then by `N.equations.drift_support` `layerImbalance S γ' = 0`; the fast parts add up to `μ` (`layerFormalIndex`, `Fin.append_left`), and `layerImbalance` is additive (`Finset.sum_add_distrib`, `mul_add`, `push_cast`), so `layerImbalance S β' = 0`. Then `N.equations.transform_balanced` makes `z ↦ N.transform (β last) β' (x.1, z, x.2.2)` vanish on the open set `{z | (x.1, z, x.2.2) ∈ box}` containing `x.2.1` (`oneRateBox_isOpen`, preimage under the continuous `z ↦ (x.1, z, x.2.2)`), so its derivative at `x.2.1` is `0` (`Filter.EventuallyEq.deriv_eq` with the constant `0`, `deriv_const`). Each product term is therefore `0`. -/
/-- On the normalization box the drift product of the canonical coefficients vanishes at every balanced fast index: a drift monomial is balanced, so the complementary transform monomial is balanced and its transform coefficient vanishes identically. -/
theorem layerDriftProduct_eq_zero_of_balanced {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius)
      (4 * N.stateRadius) (4 * N.parameterRadius))
    (j : ℕ) {μ : LayerFastIndex S} (hμ : layerImbalance S μ = 0) :
    layerDriftProduct S N.transform N.drift j μ x = 0 := by
  classical
  let m := Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ)
  unfold layerDriftProduct
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rcases p with ⟨a, b⟩
  rw [Finset.mem_antidiagonal] at hp
  have hsum (i : Fin (layerFastDimension S + 1)) :
      a i + b i = layerFormalIndex S j μ i := by
    rw [← Finsupp.add_apply, hp]
    rfl
  have hfast (i : Fin (layerFastDimension S)) :
      a (Fin.castSucc i) + b (Fin.castSucc i) = μ i := by
    calc
      a (Fin.castSucc i) + b (Fin.castSucc i) =
          layerFormalIndex S j μ (Fin.castSucc i) := hsum (Fin.castSucc i)
      _ = μ i := by
        change Fin.append μ (fun _ : Fin 1 => j) (Fin.castSucc i) = μ i
        exact Fin.append_left _ _ _
  simp only [layerFormalPolynomial_coeff]
  split_ifs with ha hb
  · let α : LayerFastIndex S := fun i => a (Fin.castSucc i)
    let β : LayerFastIndex S := fun i => b (Fin.castSucc i)
    apply mul_eq_zero.mpr
    by_cases hC : N.drift (b (Fin.last _)) β x = 0
    · exact Or.inr (by simpa [β] using hC)
    · have hβ : layerImbalance S β = 0 := by
        by_contra hβ
        exact hC (N.equations.drift_support (b (Fin.last _)) β x hx (Or.inr hβ))
      have hα : layerImbalance S α = 0 := by
        have hadd := layerImbalance_add_of_add (μ₁ := α) (μ₂ := β) (μ := μ)
          (fun i => hfast i)
        rw [hβ, hμ] at hadd
        simpa using hadd
      have hopen : IsOpen {z : ℂ | (x.1, z, x.2.2) ∈
          oneRateBox S.base.stateCenter S.base.parameterCenter
            (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius)} :=
        (oneRateBox_isOpen _ _ _ _ _).preimage
          (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      let V : Set ℂ := {z | (x.1, z, x.2.2) ∈
        oneRateBox S.base.stateCenter S.base.parameterCenter
          (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius)}
      have hopenV : IsOpen V := by simpa [V] using hopen
      have hxV : x.2.1 ∈ V := by
        change (x.1, x.2.1, x.2.2) ∈
          oneRateBox S.base.stateCenter S.base.parameterCenter
            (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius)
        exact hx
      have hev : (fun z => N.transform (a (Fin.last _)) α (x.1, z, x.2.2))
          =ᶠ[𝓝 x.2.1] fun _ => 0 := by
        exact Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨V, hopenV.mem_nhds hxV, fun z hz =>
            N.equations.transform_balanced (a (Fin.last _)) α
              (x.1, z, x.2.2) hz hα⟩
      have hderiv : deriv (fun z => N.transform (a (Fin.last _)) α (x.1, z, x.2.2)) x.2.1 = 0 := by
        rw [hev.deriv_eq, deriv_const]
      exact Or.inl (by simpa [α] using hderiv)
  · simp
  · simp
  · simp

end Hilbert16.OneRateLayers
