import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Reindexing the comparable charge functions -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem numbering_injective {S : MixedSpec} [Countable (OrderedMixedTree S)] (c₀ : ℝ) :
    Function.Injective (mixedComparableNumbering S c₀) := by
  unfold mixedComparableNumbering
  haveI := (mixedTreeChargeSet_countable S c₀).to_subtype
  exact (Countable.exists_injective_nat (MixedComparableIndex S c₀)).choose_spec

theorem coefficient_numbering {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (c₀ : ℝ) (i : MixedComparableIndex S c₀) :
    (mixedComparableComplexRecipe S c₀).coefficient (mixedComparableNumbering S c₀ i) =
      (match i with
        | none => fun x _ _ => x.2.2.1
        | some ⟨ν, a, q⟩ => fun x oL oW => mixedTreeClusterSum c₀ (ν : ℝ) a q x (oW - (c₀ : ℂ) * oL)) := by
  have hex : ∃ j, mixedComparableNumbering S c₀ j = mixedComparableNumbering S c₀ i := ⟨i, rfl⟩
  have hch : hex.choose = i := numbering_injective c₀ hex.choose_spec
  unfold mixedComparableComplexRecipe
  simp only [dif_pos hex, hch]
  cases i <;> rfl

theorem monomial_numbering {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (c₀ : ℝ) (i : MixedComparableIndex S c₀) :
    (mixedComparableComplexRecipe S c₀).monomial (mixedComparableNumbering S c₀ i) =
      mixedComparableMonomial c₀ i := by
  have hex : ∃ j, mixedComparableNumbering S c₀ j = mixedComparableNumbering S c₀ i := ⟨i, rfl⟩
  have hch : hex.choose = i := numbering_injective c₀ hex.choose_spec
  unfold mixedComparableComplexRecipe
  simp only [dif_pos hex, hch]

def chargeTerm {S : MixedSpec} (R : MixedComplexRecipe S) (c₀ ν : ℝ)
    (x : (ℂ × ℂ) × MixedCoefficientPoint S) (p : ℕ) : ℂ := by
  classical
  exact if (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν ∧ (R.monomial p).clockPower 1 = 0 ∧
      (R.monomial p).inversePower 1 = 0 ∧ (R.monomial p).detuningPower = 0 ∧
      (R.monomial p).inverseDetuningPower = 0 then
    R.coefficient p x.2 0 (x.1.2 - (c₀ : ℂ) * x.1.1) *
      Complex.exp (-((R.monomial p).rate 1 : ℂ) * (x.1.2 - (c₀ : ℂ) * x.1.1)) *
      Complex.exp (-(ν : ℂ) * x.1.1) * x.1.1 ^ (R.monomial p).clockPower 0 * x.1.1⁻¹ ^ (R.monomial p).inversePower 0
    else 0

def baseIndexTerm {S : MixedSpec} (c₀ ν : ℝ)
    (x : (ℂ × ℂ) × MixedCoefficientPoint S) : MixedComparableIndex S c₀ → ℂ
  | none => if (if S.damped then c₀ else 0) = ν then
      x.2.2.2.1 * Complex.exp (-((if S.damped then 1 else 0 : ℝ) : ℂ) *
        (x.1.2 - (c₀ : ℂ) * x.1.1)) * Complex.exp (-(ν : ℂ) * x.1.1) else 0
  | some ⟨ν', a, q⟩ => if (ν' : ℝ) = ν then
      mixedTreeClusterSum c₀ (ν' : ℝ) a q x.2 (x.1.2 - (c₀ : ℂ) * x.1.1) *
        Complex.exp (-(ν : ℂ) * x.1.1) * x.1.1 ^ a * x.1.1⁻¹ ^ q else 0

theorem base_chargeTerm_numbering {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (c₀ ν : ℝ) (x : (ℂ × ℂ) × MixedCoefficientPoint S) (i : MixedComparableIndex S c₀) :
    chargeTerm (mixedComparableComplexRecipe S c₀) c₀ ν x (mixedComparableNumbering S c₀ i) =
      baseIndexTerm c₀ ν x i := by
  classical
  unfold chargeTerm
  rw [coefficient_numbering, monomial_numbering]
  cases i with
  | none => cases hd : S.damped <;> simp [baseIndexTerm, mixedComparableMonomial, hd]
  | some i => rcases i with ⟨ν', a, q⟩; simp [baseIndexTerm, mixedComparableMonomial]

theorem base_charge_index_sum {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (c₀ ν : ℝ) (x : (ℂ × ℂ) × MixedCoefficientPoint S) :
    mixedChargeFunction (mixedComparableComplexRecipe S c₀) c₀ ν x =
      ∑' i : MixedComparableIndex S c₀, baseIndexTerm c₀ ν x i := by
  classical
  have hsupport : Function.support (chargeTerm (mixedComparableComplexRecipe S c₀) c₀ ν x) ⊆
      Set.range (mixedComparableNumbering S c₀) := by
    intro p hp
    by_contra hn
    have hn' : ¬ ∃ i, mixedComparableNumbering S c₀ i = p := hn
    have hc : (mixedComparableComplexRecipe S c₀).coefficient p = fun _ _ _ => 0 := by
      unfold mixedComparableComplexRecipe
      simp only [dif_neg hn']
    apply hp
    unfold chargeTerm
    simp only [hc, zero_mul, ite_self]
  change (∑' p : ℕ, chargeTerm (mixedComparableComplexRecipe S c₀) c₀ ν x p) = _
  rw [← (numbering_injective c₀).tsum_eq hsupport]
  exact tsum_congr (base_chargeTerm_numbering c₀ ν x)

end Hilbert16.MixedLayers.MixedChargeExpansion
