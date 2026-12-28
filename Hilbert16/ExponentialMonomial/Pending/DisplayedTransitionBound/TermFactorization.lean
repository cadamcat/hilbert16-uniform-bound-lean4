import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.WeightedFactorMultiplier
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Exact extraction of a term across adjacent bands -/

noncomputable section

open Classical
open scoped BigOperators

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Split the current rate from the retained tail and collect the remaining
background and scale differences into one exponential. -/
theorem TaylorTerm.value_band_factorization {m : ℕ} (j : Fin m)
    (τ : TaylorTerm m j.val) (v : TermValuation m j.val)
    (V : TermValuation m (j.val + 1)) :
    τ.value v =
      (TaylorSeries.weight (v.scale j) (τ.rate j) * (BandExpansion.baseTerm τ).value V) *
        (τ.factors.map v.factor).prod *
        Complex.exp ((∑ l, (τ.background l : ℂ) * (v.background l - V.background l)) -
          ∑ l ∈ Finset.univ.filter (j < ·),
            (τ.rate l : ℂ) * (v.scale l - V.scale l)) := by
  have hsplit : Finset.univ.filter (fun l : Fin m => j.val ≤ l.val) =
      insert j (Finset.univ.filter (j < ·)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases he : l = j
      · exact Or.inl he
      · apply Or.inr
        change j.val < l.val
        have hn : j.val ≠ l.val := fun heq => he (Fin.ext heq.symm)
        omega
    · rintro (rfl | h)
      · exact le_rfl
      · exact h.le
  have htail : (∑ l ∈ Finset.univ.filter (fun l : Fin m => j.val ≤ l.val),
      (τ.rate l : ℂ) * v.scale l) =
      (τ.rate j : ℂ) * v.scale j +
        ∑ l ∈ Finset.univ.filter (j < ·), (τ.rate l : ℂ) * v.scale l := by
    rw [hsplit, Finset.sum_insert (by simp)]
  have hfilter : Finset.univ.filter (fun l : Fin m => j.val + 1 ≤ l.val) =
      Finset.univ.filter (j < ·) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hbase : (BandExpansion.baseTerm τ).value V = τ.coeff *
      Complex.exp (∑ l, (τ.background l : ℂ) * V.background l) *
        Complex.exp (-∑ l ∈ Finset.univ.filter (j < ·), (τ.rate l : ℂ) * V.scale l) := by
    have hrate : (∑ l ∈ Finset.univ.filter (fun l : Fin m => j.val + 1 ≤ l.val),
        ((BandExpansion.baseTerm τ).rate l : ℂ) * V.scale l) =
        ∑ l ∈ Finset.univ.filter (j < ·), (τ.rate l : ℂ) * V.scale l := by
      rw [hfilter]
      apply Finset.sum_congr rfl
      intro l hl
      simp only [BandExpansion.baseTerm, BandExpansion.laterRate,
        ite_eq_left (show j.val < l.val from (Finset.mem_filter.mp hl).2)]
    change τ.coeff * (List.map V.factor ([] : List (Fin m × Space (j.val + 1)))).prod *
      Complex.exp (∑ l, (τ.background l : ℂ) * V.background l) *
      Complex.exp (-∑ l ∈ Finset.univ.filter (fun l : Fin m => j.val + 1 ≤ l.val),
        ((BandExpansion.baseTerm τ).rate l : ℂ) * V.scale l) = _
    rw [hrate]
    simp only [List.map_nil, List.prod_nil, _root_.mul_one]
  symm
  calc
    _ = (τ.coeff * (τ.factors.map v.factor).prod) *
        (Complex.exp (-(τ.rate j : ℂ) * v.scale j) *
          Complex.exp (∑ l, (τ.background l : ℂ) * V.background l) *
          Complex.exp (-∑ l ∈ Finset.univ.filter (j < ·), (τ.rate l : ℂ) * V.scale l) *
          Complex.exp ((∑ l, (τ.background l : ℂ) * (v.background l - V.background l)) -
            ∑ l ∈ Finset.univ.filter (j < ·), (τ.rate l : ℂ) * (v.scale l - V.scale l))) := by
      rw [hbase]
      simp only [TaylorSeries.weight]
      ring
    _ = (τ.coeff * (τ.factors.map v.factor).prod) *
        Complex.exp ((∑ l, (τ.background l : ℂ) * v.background l) -
          ∑ l ∈ Finset.univ.filter (fun l : Fin m => j.val ≤ l.val), (τ.rate l : ℂ) * v.scale l) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [htail]
      ring
    _ = τ.value v := by
      rw [Complex.exp_sub]
      simp only [TaylorTerm.value, Complex.exp_neg]
      ring

/-- The factorization at the actual representatives of two adjacent rooms. -/
theorem taylorRoom_term_band_factorization
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m} (hnext : j.val + 1 < m)
    {terms : List (TaylorTerm m j.val)} (R : TaylorRoom C sign j terms)
    {nextTerms : List (TaylorTerm m (j.val + 1))}
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩ nextTerms)
    (τ : TaylorTerm m j.val) (x : ComplexSpace (n + k)) :
    τ.value (R.valuation x) =
      (TaylorSeries.weight (R.room.scaleValue j x) (τ.rate j) *
        (BandExpansion.baseTerm τ).value (S.valuation x)) *
        (τ.factors.map (R.valuation x).factor).prod *
        Complex.exp (positiveRoomExponent hnext τ R.room S.room x) := by
  exact TaylorTerm.value_band_factorization j τ (R.valuation x) (S.valuation x)

end Hilbert16.ExponentialMonomial
