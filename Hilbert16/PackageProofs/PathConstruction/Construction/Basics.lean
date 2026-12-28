import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
noncomputable section

namespace Hilbert16.PackageProofs.PathConstruction

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

theorem exists_leadingChild {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    ∃ j, LeadingChild F i j := by
  obtain ⟨j, hij, hpos, hzero⟩ := F.leading i hi
  exact ⟨j, hi, hij, hpos, hzero⟩

/-- The leading child of a dependent node. -/
def leadingOf (i : Fin m) (hi : i ∉ Set.range F.freeNode) : Fin m :=
  (exists_leadingChild hi).choose

theorem leadingChild_leadingOf {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    LeadingChild F i (leadingOf i hi) :=
  (exists_leadingChild hi).choose_spec

/-- The last node of a nonempty flag is free. -/
theorem last_mem_range {i : Fin m} (hi : i.val + 1 = m) : i ∈ Set.range F.freeNode := by
  by_contra h
  obtain ⟨j, hij, -, -⟩ := F.leading i h
  have := j.isLt
  simp only [Fin.lt_def] at hij
  omega

variable (A : FlagSequence F)

theorem eventually_scale_lt {i j : Fin m} (hij : i < j) :
    ∀ᶠ q in atTop, A.scale q j < A.scale q i := by
  filter_upwards [(A.hierarchy i j hij).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with q hq
  have := A.positive q i
  rwa [div_lt_one this] at hq

theorem eventually_scale_le {i j : Fin m} (hij : i ≤ j) :
    ∀ᶠ q in atTop, A.scale q j ≤ A.scale q i := by
  rcases lt_or_eq_of_le hij with hij | rfl
  · exact (eventually_scale_lt A hij).mono fun _ h => h.le
  · exact Eventually.of_forall fun _ => le_rfl

theorem sameHeight_symm {i j : Fin m} (h : SameHeight A i j) : SameHeight A j i := ⟨h.2, h.1⟩

/-- A convergent background sequence is eventually bounded in absolute value. -/
theorem eventually_abs_background_le (i : Fin m) :
    ∀ᶠ q in atTop, |A.background q i| ≤ |A.backgroundLimit i| + 1 := by
  have h : Tendsto (fun q => A.background q i) atTop (𝓝 (A.backgroundLimit i)) :=
    (continuous_apply i).continuousAt.tendsto.comp A.background_converges
  filter_upwards [h.eventually (Metric.ball_mem_nhds _ one_pos)] with q hq
  rw [Real.dist_eq] at hq
  have := abs_sub_abs_le_abs_sub (A.background q i) (A.backgroundLimit i)
  linarith

/-- The logarithm of a dependent scale is at most a fixed multiple of its
leading child scale. -/
theorem eventually_log_le_leading {d j : Fin m} (h : LeadingChild F d j) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ q in atTop, Real.log (A.scale q d) ≤ K * A.scale q j := by
  refine ⟨(∑ l, |F.coefficient d l|) + |A.backgroundLimit d| + 2, by positivity, ?_⟩
  have hle : ∀ l : Fin m, ∀ᶠ q in atTop, j ≤ l → A.scale q l ≤ A.scale q j := by
    intro l
    by_cases hjl : j ≤ l
    · exact (eventually_scale_le A hjl).mono fun _ hq _ => hq
    · exact Eventually.of_forall fun _ h' => absurd h' hjl
  have hall : ∀ᶠ q in atTop, ∀ l : Fin m, j ≤ l → A.scale q l ≤ A.scale q j :=
    eventually_all.2 hle
  have hone : ∀ᶠ q in atTop, 1 ≤ A.scale q j :=
    (A.diverges j).eventually (eventually_ge_atTop 1)
  filter_upwards [hall, hone, eventually_abs_background_le A d] with q hq h1 hb
  rw [A.exact_dependency q d h.1]
  have hterm : ∀ l, F.coefficient d l * A.scale q l ≤ |F.coefficient d l| * A.scale q j := by
    intro l
    by_cases hjl : j ≤ l
    · calc F.coefficient d l * A.scale q l ≤ |F.coefficient d l| * A.scale q l :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (A.positive q l).le
        _ ≤ |F.coefficient d l| * A.scale q j :=
            mul_le_mul_of_nonneg_left (hq l hjl) (abs_nonneg _)
    · push Not at hjl
      rw [h.2.2.2 l hjl, zero_mul]
      exact mul_nonneg (abs_nonneg _) (A.positive q j).le
  have hsum := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => hterm l)
  rw [← Finset.sum_mul] at hsum
  have hbq : A.background q d ≤ (|A.backgroundLimit d| + 2) * A.scale q j := by
    have := le_abs_self (A.background q d)
    have h2 : (|A.backgroundLimit d| + 2) * 1 ≤ (|A.backgroundLimit d| + 2) * A.scale q j :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  linarith

variable {A}

/-- The logarithmic gap of two scales at a selected index. -/
def gapAt (A : FlagSequence F) (q : ℕ) (i j : Fin m) : ℝ :=
  Real.log (A.scale q i) - Real.log (A.scale q j)

/-- The iterated leading descendants of a node. -/
def descendant (n : Fin m) : ℕ → Fin m
  | 0 => n
  | s + 1 =>
    if h : descendant n s ∈ Set.range F.freeNode then descendant n s
    else leadingOf (descendant n s) h

def succNode (i : Fin m) (h : i.val + 1 < m) : Fin m := ⟨i.val + 1, h⟩

theorem succNode_lt (i : Fin m) (h : i.val + 1 < m) : i < succNode i h := by
  simp [succNode, Fin.lt_def]

def expGap (x₀ a : ℝ) (t : ℝ) : ℝ := x₀ * Real.exp (t - a)

theorem expGap_pos {x₀ : ℝ} (hx : 0 < x₀) (a t : ℝ) : 0 < expGap x₀ a t :=
  mul_pos hx (Real.exp_pos _)

/-- The entire cap of an exponential gap by a cap value. -/
def capFun (x₀ a τ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  τ * Real.exp (f t) * (1 - Real.exp (-(expGap x₀ a t / (τ * Real.exp (f t)))))

theorem one_sub_exp_neg_pos {r : ℝ} (hr : 0 < r) : 0 < 1 - Real.exp (-r) := by
  have : Real.exp (-r) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  linarith

variable {x₀ a τ : ℝ} {f : ℝ → ℝ}

theorem capValue_pos (hτ : 0 < τ) (t : ℝ) : 0 < τ * Real.exp (f t) := mul_pos hτ (Real.exp_pos _)

theorem capFun_pos (hx : 0 < x₀) (hτ : 0 < τ) (t : ℝ) : 0 < capFun x₀ a τ f t := by
  unfold capFun
  have hy := capValue_pos (f := f) hτ t
  exact mul_pos hy (one_sub_exp_neg_pos (div_pos (expGap_pos hx a t) hy))

def towerFun (ℓ : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((Real.exp^[ℓ - 1]) (Real.exp (f t) ^ 2)) ^ 2

theorem complex_exp_iterate_ofReal (n : ℕ) (x : ℝ) :
    (Complex.exp^[n]) (x : ℂ) = ((Real.exp^[n]) x : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, Complex.ofReal_exp]

end Hilbert16.PackageProofs.PathConstruction
