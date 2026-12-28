import Mathlib.Algebra.Polynomial.Derivative
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterLine
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.EliminationCharts.TaylorDerivatives
/-! # The finite jet of the bounded transverse Taylor polynomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.VisibleCenter
open Filter Set Polynomial Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

/-- Differentiating the polynomial shifts its lower coefficients and
removes the same number of powers from its nonzero highest term. -/
theorem polynomial_derivative_shift (m q : ℕ) (hq : q ≤ m-1) (g b : ℝ) (γ : ℕ → ℝ) :
    (Polynomial.derivative^[q]) (polynomial m g b γ) =
      C (b^q) * polynomial (m-q) g b (fun i => γ (i+q)) := by
  ext i
  rw [coeff_iterate_derivative,coeff_C_mul,coefficient,coefficient,nsmul_eq_mul]
  have low : i+q < m-1 ↔ i < m-q-1 := by omega
  have high : i+q = m ↔ i = m-q := by omega
  have fact : ((i+q).descFactorial q : ℝ) * (i.factorial : ℝ) = ((i+q).factorial : ℝ) := by
    have e := Nat.factorial_mul_descFactorial (Nat.le_add_left q i)
    rw [Nat.add_sub_cancel] at e
    rw [mul_comm] at e
    exact_mod_cast e
  have cancel (a : ℝ) : ((i+q).descFactorial q : ℝ) * (a * b^(i+q) / ((i+q).factorial : ℝ)) =
      b^q * (a * b^i / (i.factorial : ℝ)) := by
    have eq : ((i+q).descFactorial q : ℝ) / ((i+q).factorial : ℝ) = 1 / (i.factorial : ℝ) := by
      exact (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mpr (by rw [one_mul]; exact fact)
    calc
      _ = ((i+q).descFactorial q : ℝ) / ((i+q).factorial : ℝ) * (a * b^(i+q)) := by ring
      _ = _ := by rw [eq,pow_add]; ring
  by_cases lo : i+q < m-1
  · rw [if_pos lo,if_pos (low.mp lo),if_neg (by omega : i+q ≠ m),
      if_neg (by omega : i ≠ m-q),add_zero,add_zero]
    exact cancel (γ (i+q))
  · rw [if_neg lo,if_neg ((not_congr low).mp lo),zero_add,zero_add]
    by_cases hi : i+q = m
    · rw [if_pos hi,if_pos (high.mp hi),← hi,Nat.add_sub_cancel]
      exact cancel g
    · rw [if_neg hi,if_neg ((not_congr high).mp hi),mul_zero,mul_zero]

variable {d : ℕ} (f : Space d → ℝ) (j : Fin d)

/-- Every normalized directional derivative below the original order
has the corresponding differentiated Taylor limit. The derivatives
are still in the original ordinary line, with the factor converting
the derivative coordinate to the original direction. -/
theorem line_jet_limit {m q : ℕ} (hm : 1 < m) (hq : q < m)
    (x : ℕ → Space d) (h s : ℕ → ℝ) {g u K : ℝ} {γ : ℕ → ℝ}
    (room : Set (Space d)) (op : IsOpen room) (analytic : AnalyticOnNhd ℝ f room)
    (segment : ∀ a, ∀ t ∈ uIcc (0 : ℝ) (h a), coordinateLine j (x a) 1 t ∈ room)
    (bound : ∀ᶠ a in atTop, ∀ t ∈ uIcc (0 : ℝ) (h a),
      |ambientJet (List.replicate (m+1) j) f (coordinateLine j (x a) 1 t)| ≤ K)
    (gap : ∀ a, ambientJet (List.replicate (m-1) j) f (x a) = 0)
    (small : Tendsto h atTop (𝓝 0))
    (input : Tendsto (fun a => ambientJet (List.replicate (m-1) j) f
      (coordinateLine j (x a) 1 (h a)) / s a) atTop (𝓝 u))
    (nonzero : g ≠ 0)
    (top : Tendsto (fun a => ambientJet (List.replicate m j) f (x a)) atTop (𝓝 g))
    (lower : ∀ i < m-1, Tendsto (fun a => ambientJet (List.replicate i j) f (x a) /
      s a^(m-i)) atTop (𝓝 (γ i))) :
    Tendsto (fun a => (g⁻¹)^q * ambientJet (List.replicate q j) f
        (coordinateLine j (x a) 1 (h a)) / s a^(m-q)) atTop
      (𝓝 (((Polynomial.derivative^[q]) (polynomial m g g⁻¹ γ)).eval u)) := by
  have shift : ((Polynomial.derivative^[q]) (polynomial m g g⁻¹ γ)).eval u =
      (g⁻¹)^q * (polynomial (m-q) g g⁻¹ (fun i => γ (i+q))).eval u := by
    rw [polynomial_derivative_shift m q (by omega),eval_C_mul]
  rw [shift]
  by_cases pen : q = m-1
  · have one : m-q = 1 := by omega
    have value : (polynomial (m-q) g g⁻¹ (fun i => γ (i+q))).eval u = u := by
      rw [one]
      simp [polynomial,mul_inv_cancel₀ nonzero]
    rw [value,one,pen]
    simpa only [pow_one,mul_div_assoc] using input.const_mul ((g⁻¹)^(m-1))
  let F := ambientJet (List.replicate q j) f
  have diff (i : ℕ) : ambientJet (List.replicate i j) F = ambientJet (List.replicate (i+q) j) f := by
    rw [List.replicate_add,ambientJet_append]
  have hbound : ∀ᶠ a in atTop, ∀ t ∈ uIcc (0 : ℝ) (h a),
      |ambientJet (List.replicate (m-q+1) j) F (coordinateLine j (x a) 1 t)| ≤ K := by
    rw [diff,show m-q+1+q = m+1 by omega]
    exact bound
  have hgap (a : ℕ) : ambientJet (List.replicate (m-q-1) j) F (x a) = 0 := by
    rw [diff,show m-q-1+q = m-1 by omega]
    exact gap a
  have hinput : Tendsto (fun a => ambientJet (List.replicate (m-q-1) j) F
      (coordinateLine j (x a) 1 (h a)) / s a) atTop (𝓝 u) := by
    simp only [diff,show m-q-1+q = m-1 by omega]
    exact input
  have htop : Tendsto (fun a => ambientJet (List.replicate (m-q) j) F (x a)) atTop (𝓝 g) := by
    simp only [diff,show m-q+q = m by omega]
    exact top
  have hlow (i : ℕ) (hi : i < m-q-1) : Tendsto (fun a => ambientJet (List.replicate i j) F (x a) /
        s a^(m-q-i)) atTop (𝓝 (γ (i+q))) := by
    simp only [diff,show m-q-i = m-(i+q) by omega]
    exact lower (i+q) (by omega)
  have lim := line_limit F j (show 1 < m-q by omega) x h s room op
    (fun a ha => analyticAt_ambientJet (analytic a ha) _) segment hbound hgap small hinput nonzero htop hlow
  exact (lim.const_mul ((g⁻¹)^q)).congr fun a => by rw [mul_div_assoc]

#print axioms polynomial_derivative_shift
#print axioms line_jet_limit

end Hilbert16.CleanRoom.VisibleCenter
