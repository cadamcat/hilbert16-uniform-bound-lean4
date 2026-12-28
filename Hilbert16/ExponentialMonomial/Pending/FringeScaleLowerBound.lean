import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ExponentialMonomial.ScaleModulus
/-! # A public lower bound for the actual owning-fringe scale -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m}

/-- The inward buffer and nonnegative later real scales give
exp(f)/(constant*f^(sidePower+1));
reference_positive gives f>1 and sidePower_upper gives exponent<=5.
Enlarge the positive geometry constant to c and keep the SAME actual scale.
Source: 04-calculus.tex:299–304,317–329. -/
theorem fringe_scale_lower_bound
    {P : FreePath F} (G : AngularGeometry P) {z : ℂ}
    (hz : z ∈ (G.room sign j).fringe) {c : ℝ} (hc : G.constant ≤ c) :
    Real.exp (P.referenceLog j z.re) / (c * P.referenceLog j z.re ^ 5) ≤
      ((G.determination sign j).scale j z).re := by
  have hdom : z ∈ (G.room sign j).domain := hz.1
  have hbuf := G.inward_buffer sign j z hdom hz.2.2
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·),
      ((G.determination sign j).scale i z).re :=
    Finset.sum_nonneg fun i hi =>
      (G.scale_re_positive (le_of_lt (Finset.mem_filter.mp hi).2) hdom).le
  have hW : 0 ≤ G.sideWeight * ∑ i ∈ Finset.univ.filter (j < ·),
      ((G.determination sign j).scale i z).re := mul_nonneg G.sideWeight_positive.le hsum
  set f := P.referenceLog j z.re with hfdef
  have hf1 : 1 < f := G.reference_positive sign j j z.re hdom.1
  have hf0 : 0 < f := lt_trans zero_lt_one hf1
  have hc0 := G.constant_positive
  have hcpos : 0 < c := lt_of_lt_of_le hc0 hc
  have hrpow : Real.rpow f (G.sidePower + 1) ≤ f ^ 5 := by
    have h5 : Real.rpow f (5 : ℝ) = f ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num]
      exact Real.rpow_natCast f 5
    rw [← h5]
    exact Real.rpow_le_rpow_of_exponent_le hf1.le (by linarith [G.sidePower_upper])
  have hrpow_pos : 0 < Real.rpow f (G.sidePower + 1) := Real.rpow_pos_of_pos hf0 _
  have hscale : P.scale j z.re = Real.exp f := rfl
  rw [hscale] at hbuf
  have hmain : Real.exp f / (G.constant * Real.rpow f (G.sidePower + 1)) ≤
      ((G.determination sign j).scale j z).re := by linarith
  exact (div_le_div_of_nonneg_left (Real.exp_pos f).le (mul_pos hc0 hrpow_pos)
    (mul_le_mul hc hrpow hrpow_pos.le hcpos.le)).trans hmain

end Hilbert16.ExponentialMonomial
