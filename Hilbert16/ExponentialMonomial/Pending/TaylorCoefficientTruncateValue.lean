import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesCoefficientValues
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
/-! # Equal coefficients give equal truncated values -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

/-- Regroup both truncated lists by the finite UNION of their exponent sets,
using value_eq_coeffAt_sum. Below M use the given coefficient equality; at
other exponents both filtered coefficient sums vanish. Missing exponents
contribute zero. List multiplicities are retained, including cancellations.
Source: 04-calculus.tex:245–277,299–313,315–346. -/
private theorem coefficientValue_zero_of_not_mem_support {m d : ℕ}
    (v : TermValuation m d) (c : ℝ) (x : TaylorSeries m d)
    (h : c ∉ (x.map Prod.fst).toFinset) :
    TaylorSeries.coefficientValue v c x = 0 := by
  unfold TaylorSeries.coefficientValue TaylorSeries.coeffAt
  have hfilter : x.filter (fun p => decide (p.1 = c)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp hpc
    apply h
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨p, hp, of_decide_eq_true hpc⟩
  rw [hfilter]
  rfl

private theorem exponent_lt_of_mem_truncate_support {m d : ℕ}
    (M : ℝ) (x : TaylorSeries m d) {c : ℝ}
    (hc : c ∈ ((TaylorSeries.truncate M x).map Prod.fst).toFinset) :
    c < M := by
  have hc' : c ∈ (TaylorSeries.truncate M x).map Prod.fst :=
    List.mem_toFinset.mp hc
  obtain ⟨p, hp, hpc⟩ := List.mem_map.mp hc'
  have hpM : p.1 < M := by
    have hp' : p ∈ x.filter (fun q => decide (q.1 < M)) := by
      simpa only [TaylorSeries.truncate] using hp
    have hmem := List.mem_filter.mp hp'
    exact of_decide_eq_true hmem.2
  simpa [hpc] using hpM

theorem TaylorSeries.CoefficientsEqBelow.truncate_value {m d : ℕ}
    (v : TermValuation m d) (Z : ℂ) (M : ℝ) (x y : TaylorSeries m d)
    (hxy : TaylorSeries.CoefficientsEqBelow v M x y) :
    TaylorSeries.value v Z (TaylorSeries.truncate M x) =
      TaylorSeries.value v Z (TaylorSeries.truncate M y) := by
  classical
  let sx := ((TaylorSeries.truncate M x).map Prod.fst).toFinset
  let sy := ((TaylorSeries.truncate M y).map Prod.fst).toFinset
  let S := sx ∪ sy
  have hcoeff (c : ℝ) (hc : c ∈ S) :
      TaylorSeries.coefficientValue v c (TaylorSeries.truncate M x) =
        TaylorSeries.coefficientValue v c (TaylorSeries.truncate M y) := by
    have hcM : c < M := by
      rcases Finset.mem_union.mp (show c ∈ sx ∪ sy by simpa [S] using hc) with hcx | hcy
      · exact exponent_lt_of_mem_truncate_support M x (by simpa [sx] using hcx)
      · exact exponent_lt_of_mem_truncate_support M y (by simpa [sy] using hcy)
    have hxyc := hxy c hcM
    change ((TaylorSeries.coeffAt c x).map fun τ => TaylorTerm.value v τ).sum =
      ((TaylorSeries.coeffAt c y).map fun τ => TaylorTerm.value v τ).sum at hxyc
    change ((TaylorSeries.coeffAt c (TaylorSeries.truncate M x)).map
        fun τ => TaylorTerm.value v τ).sum =
      ((TaylorSeries.coeffAt c (TaylorSeries.truncate M y)).map
        fun τ => TaylorTerm.value v τ).sum
    rw [TaylorSeries.coeffAt_truncate hcM, TaylorSeries.coeffAt_truncate hcM]
    exact hxyc
  have hsumx :
      (∑ c ∈ sx, TaylorSeries.weight Z c *
        TaylorSeries.coefficientValue v c (TaylorSeries.truncate M x)) =
      ∑ c ∈ S, TaylorSeries.weight Z c *
        TaylorSeries.coefficientValue v c (TaylorSeries.truncate M x) := by
    refine Finset.sum_subset Finset.subset_union_left ?_
    intro c hcS hcx
    have hz := coefficientValue_zero_of_not_mem_support v c
      (TaylorSeries.truncate M x) (by simpa [sx] using hcx)
    simp [hz]
  have hsumy :
      (∑ c ∈ sy, TaylorSeries.weight Z c *
        TaylorSeries.coefficientValue v c (TaylorSeries.truncate M y)) =
      ∑ c ∈ S, TaylorSeries.weight Z c *
        TaylorSeries.coefficientValue v c (TaylorSeries.truncate M y) := by
    refine Finset.sum_subset Finset.subset_union_right ?_
    intro c hcS hcy
    have hz := coefficientValue_zero_of_not_mem_support v c
      (TaylorSeries.truncate M y) (by simpa [sy] using hcy)
    simp [hz]
  have hsum :
      (∑ c ∈ S, TaylorSeries.weight Z c *
        TaylorSeries.coefficientValue v c (TaylorSeries.truncate M x)) =
      ∑ c ∈ S, TaylorSeries.weight Z c *
        TaylorSeries.coefficientValue v c (TaylorSeries.truncate M y) := by
    apply Finset.sum_congr rfl
    intro c hc
    rw [hcoeff c (by simpa [S] using hc)]
  calc
    TaylorSeries.value v Z (TaylorSeries.truncate M x) =
        ∑ c ∈ sx, TaylorSeries.weight Z c *
          TaylorSeries.coefficientValue v c (TaylorSeries.truncate M x) := by
      simpa [sx, TaylorSeries.coefficientValue] using
        TaylorSeries.value_eq_coeffAt_sum v Z (TaylorSeries.truncate M x)
    _ = ∑ c ∈ S, TaylorSeries.weight Z c *
          TaylorSeries.coefficientValue v c (TaylorSeries.truncate M x) := hsumx
    _ = ∑ c ∈ S, TaylorSeries.weight Z c *
          TaylorSeries.coefficientValue v c (TaylorSeries.truncate M y) := hsum
    _ = ∑ c ∈ sy, TaylorSeries.weight Z c *
          TaylorSeries.coefficientValue v c (TaylorSeries.truncate M y) := hsumy.symm
    _ = TaylorSeries.value v Z (TaylorSeries.truncate M y) := by
      symm
      simpa [sy, TaylorSeries.coefficientValue] using
        TaylorSeries.value_eq_coeffAt_sum v Z (TaylorSeries.truncate M y)

end Hilbert16.ExponentialMonomial
