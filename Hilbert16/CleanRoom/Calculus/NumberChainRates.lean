import Hilbert16.CleanRoom.Calculus.NumberChildCoupling
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.Separation.ChildRequest
/-! # Positivity and monotonicity of the rates of the chain

The precision of the isolation estimate (`isolationRate`) and the source precision of the next coupling
(`childCouplingRate`) are positive for positive inputs and increase with every input, so lower bounds of the inputs give
a lower bound of the rate. Source: `03-separation.tex:1065–1116,1336–1427`. -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Hilbert16.Separation

/-- The budget of a child lies one above its exponent and above zero. -/
theorem childBudget_sub_pos (a : ℝ) : 0 < childBudget a - a := by
  unfold childBudget
  linarith [le_max_left a 0]

/-- The isolation rate is positive. -/
theorem isolationRate_pos {a ε δ κ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hκ : 0 < κ) :
    0 < isolationRate a ε δ κ := by
  unfold isolationRate
  have h1 : 0 < (childBudget a - a) * (Real.exp (-((1 : ℝ) / 100)) * ε / 2) :=
    mul_pos (childBudget_sub_pos a) (by positivity)
  exact lt_min h1 (lt_min (by positivity) hκ)

/-- The isolation rate increases with the angle, the gap and the earlier precision. -/
theorem isolationRate_mono {a ε δ κ ε' δ' κ' : ℝ} (hε0 : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hε : ε ≤ ε') (hδ : δ ≤ δ')
    (hκ : κ ≤ κ') : isolationRate a ε δ κ ≤ isolationRate a ε' δ' κ' := by
  unfold isolationRate
  have hb := (childBudget_sub_pos a).le
  have he : 0 < Real.exp (-((1 : ℝ) / 100)) := Real.exp_pos _
  apply min_le_min
  · apply mul_le_mul_of_nonneg_left _ hb
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left hε he.le
  · apply min_le_min _ hκ
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul hε hδ hδ0 (hε0.trans hε)

/-- The source precision of the next coupling is positive. -/
theorem childCouplingRate_pos {σ ρs ρj ι : ℝ} (hσ : 0 < σ) (hρs : 0 < ρs) (hρj : 0 < ρj) (hι : 0 < ι) :
    0 < childCouplingRate σ ρs ρj ι := by
  unfold childCouplingRate
  have hβ : 0 < min (min σ ρj / 4) ι := lt_min (div_pos (lt_min hσ hρj) (by norm_num)) hι
  exact lt_min (lt_min (half_pos hρs) (lt_min (half_pos hβ) one_pos)) hβ

/-- The source precision of the next coupling increases with every input. -/
theorem childCouplingRate_mono {σ ρs ρj ι σ' ρs' ρj' ι' : ℝ} (hσ : σ ≤ σ') (hρs : ρs ≤ ρs') (hρj : ρj ≤ ρj')
    (hι : ι ≤ ι') : childCouplingRate σ ρs ρj ι ≤ childCouplingRate σ' ρs' ρj' ι' := by
  unfold childCouplingRate
  have hβ : min (min σ ρj / 4) ι ≤ min (min σ' ρj' / 4) ι' :=
    min_le_min (div_le_div_of_nonneg_right (min_le_min hσ hρj) (by norm_num)) hι
  exact min_le_min (min_le_min (div_le_div_of_nonneg_right hρs (by norm_num))
    (min_le_min (div_le_div_of_nonneg_right hβ (by norm_num)) le_rfl)) hβ

#print axioms childBudget_sub_pos
#print axioms isolationRate_pos
#print axioms isolationRate_mono
#print axioms childCouplingRate_pos
#print axioms childCouplingRate_mono

end Hilbert16.CleanRoom
