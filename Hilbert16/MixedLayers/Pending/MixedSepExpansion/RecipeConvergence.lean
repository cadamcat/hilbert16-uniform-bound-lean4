import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.CoefficientSums
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.Support
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedRecipe
/-! # Absolute convergence of all terms of one separated charge -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def residueIndexTerm {S : MixedSpec} (c₀ ν : ℝ) (x : MixedCoefficientPoint S) (L H : ℂ)
    (p : ℚ × ℕ × ℤ) : ℂ :=
  mixedTreeSeparatedSum c₀ ν p.1 p.2.1 p.2.2 x *
    Complex.exp (-(ν : ℂ) * L - (p.1 : ℂ) * H) * L ^ p.2.1 * (H / L) ^ p.2.2

theorem summable_norm_of_finite_outer {I J : Type*} (f : I → J → ℂ) (s : Finset I)
    (hzero : ∀ i ∉ s, ∀ j, f i j = 0)
    (hs : ∀ i, Summable (fun j => ‖f i j‖)) :
    Summable (fun p : I × J => ‖f p.1 p.2‖) := by
  classical
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨hs, summable_of_hasFiniteSupport ?_⟩
  apply s.finite_toSet.subset
  intro i hi
  by_contra h
  exact hi (by simp only [hzero i h, norm_zero, tsum_zero])

theorem treeSeparatedSum_zero_of_outside {S : MixedSpec} (c₀ ν : ℝ) (Bs : Finset ℚ) (c : ℕ)
    (hsupp : ∀ (T : OrderedMixedTree S) (B : ℚ) (l : ℕ) (e : ℤ),
      mixedSeparatedCoefficient T.cost c₀ ν B l e ≠ 0 → B ∈ Bs ∧ l < c)
    (B : ℚ) (l : ℕ) (e : ℤ) (x : MixedCoefficientPoint S) (hout : B ∉ Bs ∨ c ≤ l) :
    mixedTreeSeparatedSum c₀ ν B l e x = 0 := by
  classical
  unfold mixedTreeSeparatedSum
  trans ∑' _T : OrderedMixedTree S, (0 : ℂ)
  · apply tsum_congr
    intro T
    have hz : mixedSeparatedCoefficient T.cost c₀ ν B l e = 0 := by
      by_contra h
      obtain ⟨hB, hl⟩ := hsupp T B l e h
      rcases hout with h | h
      · exact h hB
      · exact not_lt_of_ge h hl
    simp only [hz, mul_zero, ite_self]
  · exact tsum_zero

theorem residueIndexTerm_fixed_summable {S : MixedSpec} (c₀ ν : ℝ)
    (B : ℚ) (l : ℕ) (x : MixedCoefficientPoint S) (L H : ℂ)
    (hs : Summable (fun p : OrderedMixedTree S × ℤ =>
      ‖if ν ∈ mixedMainCharges p.1.cost c₀ then
        p.1.weight x * mixedSeparatedCoefficient p.1.cost c₀ ν B l p.2 * (H / L) ^ p.2 else 0‖)) :
    Summable (fun e : ℤ => ‖residueIndexTerm c₀ ν x L H (B, l, e)‖) := by
  classical
  let f : OrderedMixedTree S → ℤ → ℂ := fun T e =>
    if ν ∈ mixedMainCharges T.cost c₀ then
      T.weight x * mixedSeparatedCoefficient T.cost c₀ ν B l e * (H / L) ^ e else 0
  have hs' : Summable (fun p : OrderedMixedTree S × ℤ => ‖f p.1 p.2‖) := hs
  have heq (e : ℤ) : mixedTreeSeparatedSum c₀ ν B l e x * (H / L) ^ e = ∑' T, f T e := by
    unfold mixedTreeSeparatedSum
    rw [← tsum_mul_right]
    apply tsum_congr
    intro T
    by_cases hT : ν ∈ mixedMainCharges T.cost c₀
    · simp only [f, if_pos hT]
    · simp only [f, if_neg hT, zero_mul]
  have he : Summable (fun e : ℤ => ‖mixedTreeSeparatedSum c₀ ν B l e x * (H / L) ^ e‖) := by
    apply hs'.prod_symm.prod.of_nonneg_of_le (fun e => norm_nonneg _)
    intro e
    rw [heq e]
    exact norm_tsum_le_tsum_norm (hs'.prod_symm.prod_factor e)
  convert he.mul_right ‖Complex.exp (-(ν : ℂ) * L - (B : ℂ) * H) * L ^ l‖ using 1
  funext e
  dsimp [residueIndexTerm]
  simp only [norm_mul]
  ring

theorem exists_residue_index_radius {S : MixedSpec} (G : MixedTreeCoefficients S)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (x : MixedCoefficientPoint S),
      x ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
        (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius) →
      ∀ (L H : ℂ), H / L ≠ 0 → ‖H / L‖ < ρ →
        Summable (fun p : ℚ × ℕ × ℤ => ‖residueIndexTerm c₀ ν x L H p‖) := by
  classical
  obtain ⟨ρ, hρ, hsum⟩ := exists_normal_laurent_radius G hc₀ hrates hfast ν hν
  obtain ⟨Bs, hsupp⟩ := coefficient_uniform_support hc₀ hrates hfast ν
  let c := ⌊2 * ν / S.fastLower⌋₊ + 1
  have hsupp' : ∀ (T : OrderedMixedTree S) (B : ℚ) (l : ℕ) (e : ℤ),
      mixedSeparatedCoefficient T.cost c₀ ν B l e ≠ 0 → B ∈ Bs ∧ l < c :=
    fun T B l e h => ⟨(hsupp T B l e h).1, (hsupp T B l e h).2.1⟩
  refine ⟨ρ, hρ, ?_⟩
  intro x hx L H hz hzρ
  apply summable_norm_of_finite_outer (fun B p => residueIndexTerm c₀ ν x L H (B, p)) Bs
  · intro B hB p
    simp only [residueIndexTerm,
      treeSeparatedSum_zero_of_outside c₀ ν Bs c hsupp' B p.1 p.2 x (Or.inl hB), zero_mul]
  · intro B
    apply summable_norm_of_finite_outer
      (fun l e => residueIndexTerm c₀ ν x L H (B, l, e)) (Finset.range c)
    · intro l hl e
      have hl' : c ≤ l := le_of_not_gt (by simpa only [Finset.mem_range] using hl)
      simp only [residueIndexTerm,
        treeSeparatedSum_zero_of_outside c₀ ν Bs c hsupp' B l e x (Or.inr hl'), zero_mul]
    · intro l
      exact residueIndexTerm_fixed_summable c₀ ν B l x L H (hsum B l x hx (H / L) hz hzρ)

end Hilbert16.MixedLayers.MixedSepExpansion
