import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.Monomials
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Reindexing the separated recipe by its mathematical indices -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem numbering_injective (S : MixedSpec) [Countable (OrderedMixedTree S)] (c₀ : ℝ) :
    Function.Injective (mixedSeparatedNumbering S c₀) :=
  (Countable.exists_injective_nat (MixedSeparatedIndex S c₀)).choose_spec

def indexCoefficient {S : MixedSpec} (c₀ : ℝ) (x : MixedCoefficientPoint S) :
    MixedSeparatedIndex S c₀ → ℂ
  | none => x.2.2.1
  | some (ν, B, l, e) => mixedTreeSeparatedSum c₀ (ν : ℝ) B l e x

theorem coefficient_at_number {S : MixedSpec} [Countable (OrderedMixedTree S)] (c₀ : ℝ)
    (i : MixedSeparatedIndex S c₀) (x : MixedCoefficientPoint S) (oL oW : ℂ) :
    (mixedSeparatedComplexRecipe S c₀).coefficient (mixedSeparatedNumbering S c₀ i) x oL oW =
      indexCoefficient c₀ x i := by
  classical
  have h : ∃ j, mixedSeparatedNumbering S c₀ j = mixedSeparatedNumbering S c₀ i := ⟨i, rfl⟩
  have hi : h.choose = i := numbering_injective S c₀ h.choose_spec
  simp only [mixedSeparatedComplexRecipe, dif_pos h, hi]
  cases i with
  | none => rfl
  | some i => rcases i with ⟨ν, B, l, e⟩; rfl

theorem monomial_at_number {S : MixedSpec} [Countable (OrderedMixedTree S)] (c₀ : ℝ)
    (i : MixedSeparatedIndex S c₀) :
    (mixedSeparatedComplexRecipe S c₀).monomial (mixedSeparatedNumbering S c₀ i) =
      mixedSeparatedMonomial c₀ i := by
  classical
  have h : ∃ j, mixedSeparatedNumbering S c₀ j = mixedSeparatedNumbering S c₀ i := ⟨i, rfl⟩
  have hi : h.choose = i := numbering_injective S c₀ h.choose_spec
  simp only [mixedSeparatedComplexRecipe, dif_pos h, hi]

theorem coefficient_off_range {S : MixedSpec} [Countable (OrderedMixedTree S)] (c₀ : ℝ)
    (p : ℕ) (hp : p ∉ Set.range (mixedSeparatedNumbering S c₀))
    (x : MixedCoefficientPoint S) (oL oW : ℂ) :
    (mixedSeparatedComplexRecipe S c₀).coefficient p x oL oW = 0 := by
  classical
  simp only [Set.mem_range] at hp
  simp only [mixedSeparatedComplexRecipe, dif_neg hp]

def monomialValue (c₀ : ℝ) (L W : ℂ) (μ : MixedMonomial) : ℂ :=
  Complex.exp (-(μ.rate 0 : ℂ) * L - (μ.rate 1 : ℂ) * W) *
    L ^ μ.clockPower 0 * (L⁻¹) ^ μ.inversePower 0 *
    (W - (c₀ : ℂ) * L) ^ μ.detuningPower *
    ((W - (c₀ : ℂ) * L)⁻¹) ^ μ.inverseDetuningPower

def indexChargeTerm {S : MixedSpec} (c₀ ν : ℝ) (q : (ℂ × ℂ) × MixedCoefficientPoint S)
    (i : MixedSeparatedIndex S c₀) : ℂ := by
  classical
  let μ := mixedSeparatedMonomial c₀ i
  exact if μ.rate 0 + c₀ * μ.rate 1 = ν ∧ μ.clockPower 1 = 0 ∧ μ.inversePower 1 = 0 then
    indexCoefficient c₀ q.2 i * monomialValue c₀ q.1.1 q.1.2 μ else 0

theorem chargeFunction_eq_index_tsum {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (c₀ ν : ℝ) (q : (ℂ × ℂ) × MixedCoefficientPoint S) :
    mixedSepChargeFunction (mixedSeparatedComplexRecipe S c₀) c₀ ν q =
      ∑' i : MixedSeparatedIndex S c₀, indexChargeTerm c₀ ν q i := by
  classical
  let R := mixedSeparatedComplexRecipe S c₀
  let f : ℕ → ℂ := fun p =>
    if (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν ∧
        (R.monomial p).clockPower 1 = 0 ∧ (R.monomial p).inversePower 1 = 0 then
      R.coefficient p q.2 0 0 * monomialValue c₀ q.1.1 q.1.2 (R.monomial p) else 0
  have hf : Function.support f ⊆ Set.range (mixedSeparatedNumbering S c₀) := by
    intro p hp
    by_contra h
    have hz := coefficient_off_range c₀ p h q.2 0 0
    have hfzero : f p = 0 := by dsimp [f, R]; split_ifs <;> simp only [hz, zero_mul]
    exact hp hfzero
  have heq := (numbering_injective S c₀).tsum_eq hf
  have hindex : ∀ i, f (mixedSeparatedNumbering S c₀ i) = indexChargeTerm c₀ ν q i := by
    intro i
    dsimp [f, R]
    rw [monomial_at_number, coefficient_at_number]
    rfl
  have hraw : mixedSepChargeFunction R c₀ ν q = ∑' p : ℕ, f p := by
    unfold mixedSepChargeFunction
    apply tsum_congr
    intro p
    dsimp [f]
    split_ifs
    · dsimp [monomialValue]
      ring
    · rfl
  exact hraw.trans (heq.symm.trans (tsum_congr hindex))

theorem indexChargeTerm_some {S : MixedSpec} (c₀ ν : ℝ)
    (q : (ℂ × ℂ) × MixedCoefficientPoint S) (μ : mixedTreeChargeSet S c₀)
    (B : ℚ) (l : ℕ) (e : ℤ) (hL : q.1.1 ≠ 0) (hH : q.1.2 - (c₀ : ℂ) * q.1.1 ≠ 0) :
    indexChargeTerm c₀ ν q (some (μ, B, l, e)) =
      if (μ : ℝ) = ν then mixedTreeSeparatedSum c₀ (μ : ℝ) B l e q.2 *
        Complex.exp (-((μ : ℝ) : ℂ) * q.1.1 - (B : ℂ) * (q.1.2 - (c₀ : ℂ) * q.1.1)) *
          q.1.1 ^ l * ((q.1.2 - (c₀ : ℂ) * q.1.1) / q.1.1) ^ e else 0 := by
  classical
  have hc := separated_monomial_charge c₀ μ B l e
  dsimp only at hc
  unfold indexChargeTerm
  dsimp only
  rw [hc.1, hc.2.1, hc.2.2]
  simp only [and_self, and_true]
  split_ifs
  · rw [show monomialValue c₀ q.1.1 q.1.2 (mixedSeparatedMonomial c₀ (some (μ, B, l, e))) = _ from
      separated_monomial_value c₀ μ B l e q.1.1 q.1.2 hL hH]
    simp only [indexCoefficient, mul_assoc]
  · rfl

theorem indexChargeTerm_none {S : MixedSpec} (c₀ ν : ℝ)
    (q : (ℂ × ℂ) × MixedCoefficientPoint S) :
    indexChargeTerm c₀ ν q none =
      if (if S.damped then c₀ else 0) = ν then mixedFreeOutput S q.1.2 q.2 else 0 := by
  classical
  cases h : S.damped <;> simp [indexChargeTerm, indexCoefficient, mixedSeparatedMonomial,
    monomialValue, mixedFreeOutput, h, mul_comm]

end Hilbert16.MixedLayers.MixedSepExpansion
