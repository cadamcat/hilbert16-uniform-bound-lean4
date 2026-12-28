import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-!
# Propagation of background differences through triangular exponentials

Two determinations of the same triangular system whose backgrounds differ by
at most `β` stay within `2 β f √f` of each other at every node, provided the
real parts are controlled by `f`, the exponentials of the children of a node
are at most a fixed multiple of its value, and the children are much smaller
than their parent.
-/

noncomputable section

namespace Hilbert16.PackageProofs.UniformContours

open Real

/-- Lipschitz bound for the complex exponential at small distances. -/
theorem norm_exp_sub_exp_le {a b : ℂ} (h : ‖a - b‖ ≤ 1) :
    ‖Complex.exp a - Complex.exp b‖ ≤ 2 * Real.exp b.re * ‖a - b‖ := by
  have hfac : Complex.exp a - Complex.exp b = Complex.exp b * (Complex.exp (a - b) - 1) := by
    rw [mul_sub, ← Complex.exp_add, add_sub_cancel, mul_one]
  rw [hfac, norm_mul, Complex.norm_exp]
  have := Complex.norm_exp_sub_one_le h
  have he := Real.exp_pos b.re
  nlinarith

/-- The weight `x √x`. -/
def wt (x : ℝ) : ℝ := x * Real.sqrt x

theorem wt_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ wt x := mul_nonneg hx (Real.sqrt_nonneg x)

theorem one_le_wt {x : ℝ} (hx : 1 ≤ x) : 1 ≤ wt x := by
  unfold wt
  have : 1 ≤ Real.sqrt x := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hx
  nlinarith

/-- Propagation through the triangular system, by downward induction. -/
theorem triangular_propagation {m : ℕ} (c : Fin m → Fin m → ℝ)
    (tri : ∀ i j, j ≤ i → c i j = 0) (isFree : Fin m → Prop)
    (L L' b b' : Fin m → ℂ) (f : Fin m → ℝ) (j0 : Fin m) (β A : ℝ)
    (hfree : ∀ i, j0 ≤ i → isFree i → L i = L' i)
    (hdep : ∀ i, j0 ≤ i → ¬ isFree i →
      L i = ∑ l, (c i l : ℂ) * Complex.exp (L l) + b i ∧
      L' i = ∑ l, (c i l : ℂ) * Complex.exp (L' l) + b' i)
    (hb : ∀ i, j0 ≤ i → ¬ isFree i → ‖b i - b' i‖ ≤ β)
    (hre : ∀ i, j0 ≤ i → (L' i).re ≤ f i + 1)
    (hrow : ∀ i, j0 ≤ i → ¬ isFree i → ∀ l, c i l ≠ 0 →
      Real.exp (f l + 1) * (∑ l', |c i l'|) ≤ A * f i ∧ 4 * A * wt (f l) ≤ Real.sqrt (f i))
    (hf1 : ∀ i, 1 ≤ f i) (hβ : 0 ≤ β) (hA : 0 ≤ A)
    (hsmall : ∀ i, j0 ≤ i → 2 * β * wt (f i) ≤ 1) :
    ∀ i, j0 ≤ i → ‖L i - L' i‖ ≤ 2 * β * wt (f i) := by
  -- strong induction on the distance to the last node
  suffices key : ∀ n : ℕ, ∀ i : Fin m, m - i.val ≤ n → j0 ≤ i →
      ‖L i - L' i‖ ≤ 2 * β * wt (f i) by
    intro i hi; exact key (m - i.val) i le_rfl hi
  intro n
  induction n with
  | zero => intro i hi; have := i.isLt; omega
  | succ n ih =>
    intro i hin hi
    by_cases hfr : isFree i
    · rw [hfree i hi hfr, sub_self, norm_zero]
      have := wt_nonneg (le_trans zero_le_one (hf1 i)); positivity
    obtain ⟨h1, h2⟩ := hdep i hi hfr
    -- children are later nodes
    have hchild : ∀ l, c i l ≠ 0 → i < l := by
      intro l hl
      by_contra h
      exact hl (tri i l (not_lt.1 h))
    have hIH : ∀ l, c i l ≠ 0 → ‖L l - L' l‖ ≤ 2 * β * wt (f l) := fun l hl =>
      ih l (by have := Fin.lt_def.1 (hchild l hl); have := l.isLt; omega)
        (le_trans hi (hchild l hl).le)
    have hdiff : L i - L' i = ∑ l, (c i l : ℂ) * (Complex.exp (L l) - Complex.exp (L' l)) +
        (b i - b' i) := by
      rw [h1, h2]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    set S := ∑ l', |c i l'| with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hfi := hf1 i
    have hsq : 0 ≤ Real.sqrt (f i) := Real.sqrt_nonneg _
    -- each term
    have hterm : ∀ l, ‖(c i l : ℂ) * (Complex.exp (L l) - Complex.exp (L' l))‖ * S ≤
        |c i l| * (4 * β) * (wt (f i) / 4) := by
      intro l
      by_cases hcl : c i l = 0
      · simp [hcl]
      have hl := hIH l hcl
      have hl1 : ‖L l - L' l‖ ≤ 1 :=
        hl.trans (hsmall l (le_trans hi (hchild l hcl).le))
      have hexp := norm_exp_sub_exp_le hl1
      have hre' := hre l (le_trans hi (hchild l hcl).le)
      obtain ⟨hr1, hr2⟩ := hrow i hi hfr l hcl
      have hfl := hf1 l
      have hwl := wt_nonneg (le_trans zero_le_one hfl)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h3 : ‖Complex.exp (L l) - Complex.exp (L' l)‖ ≤
          2 * Real.exp (f l + 1) * (2 * β * wt (f l)) := by
        refine hexp.trans ?_
        apply mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hre') (by norm_num)) hl
          (norm_nonneg _) (by positivity)
      have h4 : |c i l| * ‖Complex.exp (L l) - Complex.exp (L' l)‖ * S ≤
          |c i l| * (2 * Real.exp (f l + 1) * (2 * β * wt (f l))) * S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) hS0
      refine h4.trans ?_
      have h5 : Real.exp (f l + 1) * S * wt (f l) ≤ A * f i * wt (f l) :=
        mul_le_mul_of_nonneg_right hr1 hwl
      have h6 : A * f i * wt (f l) ≤ f i * (Real.sqrt (f i) / 4) := by
        have : A * wt (f l) ≤ Real.sqrt (f i) / 4 := by linarith
        nlinarith
      have h7 : wt (f i) / 4 = f i * (Real.sqrt (f i) / 4) := by unfold wt; ring
      have hca := abs_nonneg (c i l)
      calc |c i l| * (2 * Real.exp (f l + 1) * (2 * β * wt (f l))) * S
          = |c i l| * (4 * β) * (Real.exp (f l + 1) * S * wt (f l)) := by ring
        _ ≤ |c i l| * (4 * β) * (A * f i * wt (f l)) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ ≤ |c i l| * (4 * β) * (f i * (Real.sqrt (f i) / 4)) :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = |c i l| * (4 * β) * (wt (f i) / 4) := by rw [h7]
    -- the sum
    have hsum : ‖∑ l, (c i l : ℂ) * (Complex.exp (L l) - Complex.exp (L' l))‖ ≤
        β * wt (f i) := by
      have hn := norm_sum_le Finset.univ (fun l => (c i l : ℂ) * (Complex.exp (L l) -
        Complex.exp (L' l)))
      rcases hS0.lt_or_eq with hSpos | hSz
      · have hsS : (∑ l, ‖(c i l : ℂ) * (Complex.exp (L l) - Complex.exp (L' l))‖) * S ≤
            S * (4 * β) * (wt (f i) / 4) := by
          rw [Finset.sum_mul]
          calc ∑ l, ‖(c i l : ℂ) * (Complex.exp (L l) - Complex.exp (L' l))‖ * S
              ≤ ∑ l, |c i l| * (4 * β) * (wt (f i) / 4) := Finset.sum_le_sum fun l _ => hterm l
            _ = S * (4 * β) * (wt (f i) / 4) := by rw [hS, Finset.sum_mul, Finset.sum_mul]
        have : (∑ l, ‖(c i l : ℂ) * (Complex.exp (L l) - Complex.exp (L' l))‖) ≤
            (4 * β) * (wt (f i) / 4) := by
          rw [← mul_le_mul_iff_of_pos_right hSpos]; linarith
        linarith
      · -- all coefficients vanish
        have hc0 : ∀ l, c i l = 0 := by
          intro l
          have h := Finset.single_le_sum (f := fun l' => |c i l'|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ l)
          have h' : |c i l| ≤ S := by rw [hS]; exact h
          have : |c i l| = 0 := le_antisymm (by linarith) (abs_nonneg _)
          exact abs_eq_zero.1 this
        simp only [hc0, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, norm_zero]
        exact mul_nonneg hβ (wt_nonneg (by linarith))
    have hbi := hb i hi hfr
    have hw1 := one_le_wt hfi
    rw [hdiff]
    calc ‖∑ l, (c i l : ℂ) * (Complex.exp (L l) - Complex.exp (L' l)) + (b i - b' i)‖
        ≤ ‖∑ l, (c i l : ℂ) * (Complex.exp (L l) - Complex.exp (L' l))‖ + ‖b i - b' i‖ :=
          norm_add_le _ _
      _ ≤ β * wt (f i) + β := add_le_add hsum hbi
      _ ≤ 2 * β * wt (f i) := by nlinarith

end Hilbert16.PackageProofs.UniformContours
