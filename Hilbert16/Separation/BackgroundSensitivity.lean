import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Hilbert16.Separation.ComplexFlags
import Hilbert16.Separation.FlagEvaluation
import Hilbert16.Separation.Flags
/-!
Quantitative propagation of background errors through exact triangular flags.
The exponential difference estimate and a finite nonnegative influence
recursion give the analytic comparison used in §2, lines 753–764.
Comparison of this influence with real path rates requires separate estimates.
-/

open Set Filter
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- The exponential is Lipschitz with constant exp R on the left half-plane
Re z ≤ R. Endpoint real-part bounds therefore suffice. -/
theorem norm_exp_sub_exp_le_of_re_le {x y : ℂ} {R : ℝ}
    (hx : x.re ≤ R) (hy : y.re ≤ R) :
    ‖Complex.exp x - Complex.exp y‖ ≤ Real.exp R * ‖x - y‖ := by
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := {z : ℂ | z.re ≤ R})
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => by simpa only [Complex.norm_exp] using Real.exp_le_exp.mpr hz)
    (convex_halfSpace_re_le R) hy hx

universe u
variable {ι : Type u} {l : Filter ι} {m : ℕ}

namespace LogarithmicFlag

/-- Finite-depth influence of uniformly bounded background errors. -/
noncomputable def backgroundInfluenceApprox (F : LogarithmicFlag l m)
    (R : Fin m → ℝ) : ℕ → Fin m → ℝ
  | 0, _ => 0
  | n + 1, i => match F.node i with
    | none => 0
    | some r => 1 + ∑ j, |r.coefficient j| * Real.exp (R j) *
        backgroundInfluenceApprox F R n j

/-- Every finite-depth influence is nonnegative. -/
theorem backgroundInfluenceApprox_nonneg (F : LogarithmicFlag l m)
    (R : Fin m → ℝ) (n : ℕ) (i : Fin m) : 0 ≤ F.backgroundInfluenceApprox R n i := by
  induction n generalizing i with
  | zero => exact le_rfl
  | succ n ih =>
    cases hnode : F.node i with
    | none => simp only [backgroundInfluenceApprox, hnode, le_refl]
    | some r =>
      rw [backgroundInfluenceApprox, hnode]
      dsimp only
      exact add_nonneg zero_le_one (Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) (ih j))

/-- The triangular influence stabilizes at the same finite depth as evaluation. -/
theorem backgroundInfluenceApprox_succ_eq (F : LogarithmicFlag l m)
    (R : Fin m → ℝ) (n : ℕ) (i : Fin m) (hi : m - i.val ≤ n) :
    F.backgroundInfluenceApprox R (n + 1) i = F.backgroundInfluenceApprox R n i := by
  induction n generalizing i with
  | zero =>
    have hilt := i.isLt
    omega
  | succ n ih =>
    cases hnode : F.node i with
    | none => simp only [backgroundInfluenceApprox, hnode]
    | some r =>
      rw [backgroundInfluenceApprox, backgroundInfluenceApprox, hnode]
      dsimp only
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i < j
      · have hj : m - j.val ≤ n := by
          have hjlt := j.isLt
          have hij' : i.val < j.val := hij
          omega
        rw [ih j hj]
      · simp [r.coefficient_eq_zero_of_le (le_of_not_gt hij)]

/-- The explicit finite influence factor for a complete flag. -/
noncomputable def backgroundInfluence (F : LogarithmicFlag l m)
    (R : Fin m → ℝ) : Fin m → ℝ := F.backgroundInfluenceApprox R m

theorem backgroundInfluence_nonneg (F : LogarithmicFlag l m) (R : Fin m → ℝ)
    (i : Fin m) : 0 ≤ F.backgroundInfluence R i :=
  F.backgroundInfluenceApprox_nonneg R m i

/-- A free logarithm has zero background influence. -/
theorem backgroundInfluence_free (F : LogarithmicFlag l m) (R : Fin m → ℝ)
    {i : Fin m} (hi : F.IsFree i) : F.backgroundInfluence R i = 0 := by
  have hnode : F.node i = none := hi
  calc
    _ = F.backgroundInfluenceApprox R (m + 1) i :=
      (F.backgroundInfluenceApprox_succ_eq R m i (Nat.sub_le _ _)).symm
    _ = 0 := by simp only [backgroundInfluenceApprox, hnode]

/-- A dependent influence is computed from actual later influence factors. -/
theorem backgroundInfluence_dependent (F : LogarithmicFlag l m) (R : Fin m → ℝ)
    {i : Fin m} {r : TriangularRelation m i} (hr : F.node i = some r) :
    F.backgroundInfluence R i = 1 +
      ∑ j, |r.coefficient j| * Real.exp (R j) * F.backgroundInfluence R j := by
  calc
    _ = F.backgroundInfluenceApprox R (m + 1) i :=
      (F.backgroundInfluenceApprox_succ_eq R m i (Nat.sub_le _ _)).symm
    _ = _ := by simp only [backgroundInfluenceApprox, hr, backgroundInfluence]

/-- Background perturbations propagate according to the explicit influence.
The compared free logarithms agree exactly. Only real-part bounds on the
compared logarithms are needed for this algebraic analytic estimate. -/
theorem IsComplexRealization.norm_sub_le_backgroundInfluence
    (F : LogarithmicFlag l m) {f g b c : Fin m → ℂ}
    (hf : F.IsComplexRealization f b) (hg : F.IsComplexRealization g c)
    (hfree : ∀ i, F.IsFree i → f i = g i) {R : Fin m → ℝ} {ε : ℝ}
    (hfR : ∀ i, (f i).re ≤ R i) (hgR : ∀ i, (g i).re ≤ R i)
    (hbackground : ∀ i, F.IsDependent i → ‖b i - c i‖ ≤ ε) (i : Fin m) :
    ‖f i - g i‖ ≤ F.backgroundInfluence R i * ε := by
  have h : ∀ n : ℕ, ∀ k : Fin m, m - k.val = n →
      ‖f k - g k‖ ≤ F.backgroundInfluence R k * ε := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k hk
      cases hnode : F.node k with
      | none => simp [hfree k hnode, F.backgroundInfluence_free R hnode]
      | some r =>
        have hterm : ∀ j : Fin m,
            ‖(r.coefficient j : ℂ) * (Complex.exp (f j) - Complex.exp (g j))‖ ≤
              |r.coefficient j| * Real.exp (R j) * F.backgroundInfluence R j * ε := by
          intro j
          by_cases hkj : k < j
          · have hj : m - j.val < n := by
              have hjlt := j.isLt
              have hkj' : k.val < j.val := hkj
              omega
            have hdiff := ih (m - j.val) hj j rfl
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc
              _ ≤ |r.coefficient j| * (Real.exp (R j) * ‖f j - g j‖) :=
                mul_le_mul_of_nonneg_left
                  (norm_exp_sub_exp_le_of_re_le (hfR j) (hgR j)) (abs_nonneg _)
              _ ≤ |r.coefficient j| * (Real.exp (R j) *
                  (F.backgroundInfluence R j * ε)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hdiff (Real.exp_nonneg _)) (abs_nonneg _)
              _ = _ := by ring
          · simp [r.coefficient_eq_zero_of_le (le_of_not_gt hkj)]
        have heq : f k - g k =
            (∑ j, (r.coefficient j : ℂ) * (Complex.exp (f j) - Complex.exp (g j))) +
              (b k - c k) := by
          rw [hf k r hnode, hg k r hnode]
          simp only [mul_sub, Finset.sum_sub_distrib]
          ring
        calc
          _ = ‖(∑ j, (r.coefficient j : ℂ) *
              (Complex.exp (f j) - Complex.exp (g j))) + (b k - c k)‖ := congrArg norm heq
          _ ≤ ‖∑ j, (r.coefficient j : ℂ) *
              (Complex.exp (f j) - Complex.exp (g j))‖ + ‖b k - c k‖ := norm_add_le _ _
          _ ≤ (∑ j, |r.coefficient j| * Real.exp (R j) * F.backgroundInfluence R j * ε) + ε :=
            add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm j))
              (hbackground k ⟨r, hnode⟩)
          _ = _ := by rw [F.backgroundInfluence_dependent R hnode,
            add_mul, one_mul, Finset.sum_mul]; ring
  exact h (m - i.val) i rfl

/-- The quantitative bound applies to the actual finite evaluator. -/
theorem norm_complexLog_sub_le_backgroundInfluence (F : LogarithmicFlag l m)
    (free b c : Fin m → ℂ) {R : Fin m → ℝ} {ε : ℝ}
    (hbR : ∀ i, (F.complexLog free b i).re ≤ R i)
    (hcR : ∀ i, (F.complexLog free c i).re ≤ R i)
    (hbackground : ∀ i, F.IsDependent i → ‖b i - c i‖ ≤ ε) (i : Fin m) :
    ‖F.complexLog free b i - F.complexLog free c i‖ ≤ F.backgroundInfluence R i * ε :=
  IsComplexRealization.norm_sub_le_backgroundInfluence F
    (F.complexLog_isRealization free b) (F.complexLog_isRealization free c)
    (fun j hj => by rw [F.complexLog_free free b hj, F.complexLog_free free c hj])
    hbR hcR hbackground i

end LogarithmicFlag
end Hilbert16.Separation

#print axioms Hilbert16.Separation.norm_exp_sub_exp_le_of_re_le
#print axioms Hilbert16.Separation.LogarithmicFlag.backgroundInfluence_nonneg
#print axioms Hilbert16.Separation.LogarithmicFlag.backgroundInfluence_dependent
#print axioms Hilbert16.Separation.LogarithmicFlag.IsComplexRealization.norm_sub_le_backgroundInfluence
#print axioms Hilbert16.Separation.LogarithmicFlag.norm_complexLog_sub_le_backgroundInfluence
