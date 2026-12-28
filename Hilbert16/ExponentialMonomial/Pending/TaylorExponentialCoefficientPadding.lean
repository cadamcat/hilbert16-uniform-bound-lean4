import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.TaylorDegreeGap
import Hilbert16.ExponentialMonomial.Pending.TaylorPowerMinExponentBound
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem coefficientValue_smul
    (v : TermValuation m d) (c : ℝ) (a : ℂ) (x : TaylorSeries m d) :
    TaylorSeries.coefficientValue v c (TaylorSeries.smul a x) =
      a * TaylorSeries.coefficientValue v c x := by
  have hcoeff : TaylorSeries.coeffAt c (TaylorSeries.smul a x) =
      (TaylorSeries.coeffAt c x).map (TaylorTerm.smul a) := by
    simp [TaylorSeries.coeffAt, TaylorSeries.smul, List.filter_map,
      List.map_map, Function.comp_def]
  have hterm (τ : TaylorTerm m d) :
      (TaylorTerm.smul a τ).value v = a * τ.value v := by
    cases τ with
    | mk coeff factors background rate =>
      simp [TaylorTerm.smul, TaylorTerm.value]
      ring
  rw [TaylorSeries.coefficientValue, hcoeff]
  simp only [List.map_map, Function.comp_def]
  have hsum (l : List (TaylorTerm m d)) :
      (l.map fun τ => (TaylorTerm.smul a τ).value v).sum =
        a * (l.map fun τ => τ.value v).sum := by
    induction l with
    | nil => simp
    | cons τ l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [hterm τ, ih]
      ring
  exact hsum (TaylorSeries.coeffAt c x)

private theorem coefficientValue_append
    (v : TermValuation m d) (c : ℝ) (x y : TaylorSeries m d) :
    TaylorSeries.coefficientValue v c (x ++ y) =
      TaylorSeries.coefficientValue v c x + TaylorSeries.coefficientValue v c y := by
  simp [TaylorSeries.coefficientValue, TaylorSeries.coeffAt, List.filter_append,
    List.map_append, List.sum_append]

private theorem coefficientValue_flatMap
    (v : TermValuation m d) (c : ℝ) {α : Type} (l : List α)
    (f : α → TaylorSeries m d) :
    TaylorSeries.coefficientValue v c (l.flatMap f) =
      (l.map fun a => TaylorSeries.coefficientValue v c (f a)).sum := by
  induction l with
  | nil => simp [TaylorSeries.coefficientValue, TaylorSeries.coeffAt]
  | cons a l ih =>
    rw [List.flatMap_cons, coefficientValue_append, ih]
    simp

private theorem coefficientValue_eq_zero_of_lowerBound
    (v : TermValuation m d) {c L : ℝ} {x : TaylorSeries m d}
    (hL : TaylorSeries.LowerBound L x) (hc : c < L) :
    TaylorSeries.coefficientValue v c x = 0 := by
  have hfilter : List.filter (fun p : ℝ × TaylorTerm m d => decide (p.1 = c)) x = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    simp only [decide_eq_true_eq]
    intro hpc
    have hpL := hL p hp
    rw [hpc] at hpL
    linarith
  have hcoeff : TaylorSeries.coeffAt c x = [] := by
    unfold TaylorSeries.coeffAt
    rw [hfilter]
    rfl
  simp [TaylorSeries.coefficientValue, hcoeff]

private theorem minExponent_lowerBound_local (x : TaylorSeries m d) :
    TaylorSeries.LowerBound (TaylorSeries.minExponent x) x := by
  intro p hp
  unfold TaylorSeries.minExponent at *
  induction x with
  | nil => cases hp
  | cons q xs ih =>
    simp only [List.map_cons, List.foldr_cons] at *
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hmem)

private theorem minExponent_pos_local (x : TaylorSeries m d)
    (hx : TaylorSeries.Positive x) : 0 < TaylorSeries.minExponent x := by
  unfold TaylorSeries.minExponent
  induction x with
  | nil => norm_num
  | cons p xs ih =>
    simp only [List.map_cons, List.foldr_cons]
    apply lt_min
    · exact hx p List.mem_cons_self
    · apply ih
      intro q hq
      exact hx q (List.mem_cons_of_mem _ hq)

private theorem cutoff_lt_degree_minExponent_local
    (M : ℝ) (x : TaylorSeries m d) (hx : TaylorSeries.Positive x) :
    M < (TaylorSeries.taylorDegree M x : ℝ) * TaylorSeries.minExponent x := by
  have hδ := minExponent_pos_local x hx
  have hceil : M / TaylorSeries.minExponent x ≤
      (Nat.ceil (M / TaylorSeries.minExponent x) : ℝ) := by
    exact_mod_cast (Nat.le_ceil (M / TaylorSeries.minExponent x))
  have hM : M ≤
      (Nat.ceil (M / TaylorSeries.minExponent x) : ℝ) * TaylorSeries.minExponent x := by
    have := (div_le_iff₀ hδ).mp hceil
    simpa [mul_comm] using this
  rw [TaylorSeries.taylorDegree]
  push_cast
  nlinarith

private theorem powTrunc_minExponent_lowerBound_local
    (M : ℝ) (x : TaylorSeries m d) (r : ℕ) :
    TaylorSeries.LowerBound ((r : ℝ) * TaylorSeries.minExponent x)
      (TaylorSeries.powTrunc M x r) := by
  induction r with
  | zero =>
    simpa [TaylorSeries.powTrunc] using (TaylorSeries.lowerBound_one :
      TaylorSeries.LowerBound 0 (TaylorSeries.one : TaylorSeries m d))
  | succ r ih =>
    have h := TaylorSeries.lowerBound_mulTrunc (M := M) ih
      (minExponent_lowerBound_local x)
    simpa [TaylorSeries.powTrunc, Nat.cast_add, add_mul, one_mul,
      add_comm, add_left_comm, add_assoc] using h

private theorem sum_map_range_eq_of_tail_zero
    (D N : ℕ) (f : ℕ → ℂ) (hDN : D ≤ N)
    (hz : ∀ r, D ≤ r → f r = 0) :
    ((List.range N).map f).sum = ((List.range D).map f).sum := by
  induction N generalizing D with
  | zero =>
    have hD : D = 0 := by omega
    subst D
    rfl
  | succ N ih =>
    by_cases h : D ≤ N
    · rw [List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, ih D h hz, hz N h]
      simp
    · have hD : D = N + 1 := by omega
      subst D
      rfl

/- Source: 04-calculus.tex:245–277,315–346.
Distribute coefficientValue through expSubOne's flatMap and scalar factors.
For any added degree r>=taylorDegree, cutoff_lt_degree_minExponent and
powTrunc_minExponent_lowerBound put all exponents strictly above c, so the
coefficient is zero. Pad the actual finite range to N without assuming two
Taylor degrees or two minima are equal.
-/
/-- expSubOne coefficient padded.
Source: 04-calculus.tex:245–277,315–346. -/
theorem TaylorSeries.expSubOne_coefficient_padded
    (v : TermValuation m d) (M c : ℝ) (x : TaylorSeries m d)
    (hx : TaylorSeries.Positive x) (hc : c < M) (N : ℕ)
    (hN : TaylorSeries.taylorDegree M x ≤ N) :
    TaylorSeries.coefficientValue v c (TaylorSeries.expSubOne M x) =
      ((List.range N).map fun r => ((Nat.factorial (r + 1) : ℂ)⁻¹) *
        TaylorSeries.coefficientValue v c (TaylorSeries.powTrunc M x (r + 1))).sum := by
  let D := TaylorSeries.taylorDegree M x
  have hmain : TaylorSeries.coefficientValue v c (TaylorSeries.expSubOne M x) =
      ((List.range D).map fun r =>
        ((Nat.factorial (r + 1) : ℂ)⁻¹) *
          TaylorSeries.coefficientValue v c (TaylorSeries.powTrunc M x (r + 1))).sum := by
    simp [D, TaylorSeries.expSubOne, coefficientValue_flatMap, coefficientValue_smul]
  have htail : ∀ r, D ≤ r →
      ((Nat.factorial (r + 1) : ℂ)⁻¹) *
        TaylorSeries.coefficientValue v c (TaylorSeries.powTrunc M x (r + 1)) = 0 := by
    intro r hr
    have hδ := minExponent_pos_local x hx
    have hgap := cutoff_lt_degree_minExponent_local M x hx
    have hrNat : D ≤ r + 1 := hr.trans (Nat.le_succ r)
    have hpow := powTrunc_minExponent_lowerBound_local M x (r + 1)
    have hbound : (D : ℝ) * TaylorSeries.minExponent x ≤
        ((r + 1 : ℕ) : ℝ) * TaylorSeries.minExponent x :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrNat) hδ.le
    have hc : c < ((r + 1 : ℕ) : ℝ) * TaylorSeries.minExponent x :=
      lt_of_lt_of_le (lt_trans hc hgap) hbound
    have hcoeff := coefficientValue_eq_zero_of_lowerBound v hpow hc
    simp [hcoeff]
  simpa [D] using
    (calc
      TaylorSeries.coefficientValue v c (TaylorSeries.expSubOne M x) =
          ((List.range D).map fun r =>
            ((Nat.factorial (r + 1) : ℂ)⁻¹) *
              TaylorSeries.coefficientValue v c (TaylorSeries.powTrunc M x (r + 1))).sum := hmain
      _ = ((List.range N).map fun r =>
            ((Nat.factorial (r + 1) : ℂ)⁻¹) *
              TaylorSeries.coefficientValue v c (TaylorSeries.powTrunc M x (r + 1))).sum := by
        symm
        exact sum_map_range_eq_of_tail_zero D N _ hN htail)

end Hilbert16.ExponentialMonomial
