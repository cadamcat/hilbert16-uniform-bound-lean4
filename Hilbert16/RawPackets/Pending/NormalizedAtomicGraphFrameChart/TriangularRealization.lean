import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LogarithmicGraph
/-! # Real analytic realization of triangular logarithmic relations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- Finite substitution of the triangular exponential relations. After as
many substitutions as there are nodes, every coordinate is determined.
Source: 02-flags.tex:25–49,109–133. -/
def linearFlagIterate {m k n : ℕ} (F : FlagSignature m k)
    (B : Space n →L[ℝ] Space m) : ℕ → Space (n + k) → Space m
  | 0 => fun _ => 0
  | r + 1 => fun x i =>
      if hi : (∃ j : Fin k, F.freeNode j = i) then x (Fin.natAdd n (Classical.choose hi))
      else Real.exp ((∑ j, F.coefficient i j * linearFlagIterate F B r x j) +
        B (fun j => x (Fin.castAdd k j)) i)

theorem linearFlagIterate_succ {m k n : ℕ} (F : FlagSignature m k)
    (B : Space n →L[ℝ] Space m) (r : ℕ) (x : Space (n + k)) (i : Fin m) :
    linearFlagIterate F B (r + 1) x i =
      if hi : ∃ j : Fin k, F.freeNode j = i then x (Fin.natAdd n (Classical.choose hi))
      else Real.exp ((∑ j, F.coefficient i j * linearFlagIterate F B r x j) +
        B (fun j => x (Fin.castAdd k j)) i) := rfl

/-- Later coordinates stabilize first, so finite substitution terminates. -/
theorem linearFlagIterate_stable {m k n : ℕ} (F : FlagSignature m k)
    (B : Space n →L[ℝ] Space m) (r : ℕ) (x : Space (n + k))
    (i : Fin m) (hr : m ≤ r + i.val) :
    linearFlagIterate F B (r + 1) x i = linearFlagIterate F B r x i := by
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    by_cases hi : (∃ j : Fin k, F.freeNode j = i)
    · simp only [linearFlagIterate, dite_eq_left hi]
    · simp only [linearFlagIterate, dite_eq_right hi]
      congr 1
      apply congrArg (fun a => a + B (fun j => x (Fin.castAdd k j)) i)
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : j ≤ i
      · rw [F.triangular i j hij, zero_mul, zero_mul]
      · exact congrArg (fun a => F.coefficient i j * a)
          (ih j (by have hji := Fin.lt_def.mp (lt_of_not_ge hij); omega))

/-- The exact real scales associated to the independent ordinary and free
inputs. Source: 02-flags.tex:25–49,109–133. -/
def linearFlagRealization {m k n : ℕ} (F : FlagSignature m k)
    (B : Space n →L[ℝ] Space m) : Space (n + k) → Space m :=
  linearFlagIterate F B m

theorem linearFlagRealization_equation {m k n : ℕ} (F : FlagSignature m k)
    (B : Space n →L[ℝ] Space m) (x : Space (n + k)) (i : Fin m) :
    linearFlagRealization F B x i =
      if hi : (∃ j : Fin k, F.freeNode j = i) then x (Fin.natAdd n (Classical.choose hi))
      else Real.exp ((∑ j, F.coefficient i j * linearFlagRealization F B x j) +
        B (fun j => x (Fin.castAdd k j)) i) := by
  exact (linearFlagIterate_stable F B m x i (by omega)).symm

theorem linearFlagRealization_free {m k n : ℕ} (F : FlagSignature m k)
    (B : Space n →L[ℝ] Space m) (x : Space (n + k)) (j : Fin k) :
    linearFlagRealization F B x (F.freeNode j) = x (Fin.natAdd n j) := by
  have hi : (∃ a : Fin k, F.freeNode a = F.freeNode j) := ⟨j, rfl⟩
  rw [linearFlagRealization_equation, dite_eq_left hi]
  have hchoose : Classical.choose hi = j := F.freeNode.injective (Classical.choose_spec hi)
  rw [hchoose]

theorem linearFlagRealization_positive {m k n : ℕ} (F : FlagSignature m k)
    (B : Space n →L[ℝ] Space m) (x : Space (n + k))
    (hfree : ∀ j, 0 < x (Fin.natAdd n j)) (i : Fin m) :
    0 < linearFlagRealization F B x i := by
  rw [linearFlagRealization_equation]
  split_ifs
  · exact hfree _
  · exact Real.exp_pos _

theorem linearFlagRealization_dependency {m k n : ℕ} (F : FlagSignature m k)
    (B : Space n →L[ℝ] Space m) (x : Space (n + k))
    (i : Fin m) (hi : i ∉ range F.freeNode) :
    Real.log (linearFlagRealization F B x i) =
      (∑ j, F.coefficient i j * linearFlagRealization F B x j) +
        B (fun j => x (Fin.castAdd k j)) i := by
  have hnot : ¬ ∃ j : Fin k, F.freeNode j = i := hi
  conv_lhs => rw [linearFlagRealization_equation, dite_eq_right hnot]
  exact Real.log_exp _

/-- The triangular logarithmic graph has a unique positive scale tuple for
each ordinary and free tuple. Source: 02-flags.tex:25–49,109–133. -/
theorem linearFlagRealization_unique {m k n : ℕ} (F : FlagSignature m k)
    (B : Space n →L[ℝ] Space m) (x : Space (n + k)) (z : Space m)
    (hpositive : ∀ i, 0 < z i)
    (hfree : ∀ j, z (F.freeNode j) = x (Fin.natAdd n j))
    (hdependency : ∀ i, i ∉ range F.freeNode →
      Real.log (z i) = (∑ j, F.coefficient i j * z j) +
        B (fun j => x (Fin.castAdd k j)) i) :
    z = linearFlagRealization F B x := by
  have h : ∀ r i, m ≤ r + i.val → z i = linearFlagIterate F B r x i := by
    intro r
    induction r with
    | zero => intro i hi; omega
    | succ r ih =>
      intro i hr
      by_cases hi : (∃ j : Fin k, F.freeNode j = i)
      · rw [linearFlagIterate_succ, dite_eq_left hi]
        exact (congrArg z (Classical.choose_spec hi)).symm.trans (hfree _)
      · rw [linearFlagIterate_succ, dite_eq_right hi]
        conv_lhs => rw [← Real.exp_log (hpositive i), hdependency i hi]
        congr 1
        apply congrArg (fun a => a + B (fun j => x (Fin.castAdd k j)) i)
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : j ≤ i
        · rw [F.triangular i j hij, zero_mul, zero_mul]
        · exact congrArg (fun a => F.coefficient i j * a)
            (ih j (by have hji := Fin.lt_def.mp (lt_of_not_ge hij); omega))
  funext i
  exact h m i (by omega)

/-- Every finite substitution is real analytic on the whole coordinate
space. Source: 02-flags.tex:25–49,109–133. -/
theorem linearFlagIterate_analytic {m k n : ℕ} (F : FlagSignature m k)
    (B : Space n →L[ℝ] Space m) (r : ℕ) :
    AnalyticOnNhd ℝ (linearFlagIterate F B r) univ := by
  induction r with
  | zero => exact analyticOnNhd_const
  | succ r ih =>
    intro x _
    apply analyticAt_pi_iff.mpr
    intro i
    by_cases hi : (∃ j : Fin k, F.freeNode j = i)
    · simp only [linearFlagIterate, dite_eq_left hi]
      exact (ContinuousLinearMap.proj (Fin.natAdd n (Classical.choose hi)) :
        Space (n + k) →L[ℝ] ℝ).analyticAt x
    · simp only [linearFlagIterate, dite_eq_right hi]
      have hsum : AnalyticAt ℝ
          (fun y => ∑ j, F.coefficient i j * linearFlagIterate F B r y j) x := by
        apply Finset.analyticAt_fun_sum
        intro j _
        exact analyticAt_const.mul ((analyticAt_pi_iff.mp (ih x (mem_univ x))) j)
      have hB : AnalyticAt ℝ (fun y : Space (n + k) =>
          B (fun j => y (Fin.castAdd k j)) i) x := by
        apply ((ContinuousLinearMap.proj i).comp B).analyticAt _ |>.comp
        apply analyticAt_pi_iff.mpr
        intro j
        exact (ContinuousLinearMap.proj (Fin.castAdd k j) :
          Space (n + k) →L[ℝ] ℝ).analyticAt x
      exact (hsum.add hB).rexp'

theorem linearFlagRealization_analytic {m k n : ℕ} (F : FlagSignature m k)
    (B : Space n →L[ℝ] Space m) :
    AnalyticOnNhd ℝ (linearFlagRealization F B) univ :=
  linearFlagIterate_analytic F B m

end Hilbert16.RawPackets
