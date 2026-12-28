import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowProduct
import Hilbert16.ExponentialMonomial.Pending.TaylorTermValueMul
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

/- Source: 04-calculus.tex:245–277,315–346.
Induct on the factor list, generalizing the coefficient cutoff. Derive the
tail products' exponent bounds by finite lowerBound_mul induction. Compare a
head and tail product with the exact finite coefficient convolution, grouping
each original list by its exponent support. Repeated factors remain separate
original list occurrences.
-/
/-- foldr mul coefficients eq.
Source: 04-calculus.tex:245–277,315–346. -/
private theorem coeffAtAppend {m d : ℕ} (c : ℝ) (x y : TaylorSeries m d) :
    TaylorSeries.coeffAt c (x ++ y) = TaylorSeries.coeffAt c x ++ TaylorSeries.coeffAt c y := by
  simp [TaylorSeries.coeffAt, List.filter_append, List.map_append]

private theorem coeffAtHead {m d : ℕ} (p : ℝ × TaylorTerm m d)
    (y : TaylorSeries m d) (c : ℝ) :
    TaylorSeries.coeffAt c (y.map fun r => (p.1 + r.1, p.2.mul r.2)) =
      (TaylorSeries.coeffAt (c - p.1) y).map (fun r => p.2.mul r) := by
  unfold TaylorSeries.coeffAt
  rw [List.filter_map]
  simp only [List.map_map, Function.comp_def]
  congr 1
  apply List.filter_congr
  intro r hr
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor <;> intro h <;> linarith

private theorem coefficientValueMulFormula {m d : ℕ} (v : TermValuation m d)
    (x y : TaylorSeries m d) (c : ℝ) :
    TaylorSeries.coefficientValue v c (TaylorSeries.mul x y) =
      (x.map fun p => TaylorSeries.coefficientValue v (c - p.1) y * p.2.value v).sum := by
  induction x with
  | nil =>
      simp [TaylorSeries.coefficientValue, TaylorSeries.mul, TaylorSeries.coeffAt]
  | cons p xs ih =>
      have hmul : TaylorSeries.mul (p :: xs) y =
          y.map (fun r => (p.1 + r.1, p.2.mul r.2)) ++ TaylorSeries.mul xs y := by
        rfl
      change ((TaylorSeries.coeffAt c (TaylorSeries.mul (p :: xs) y)).map
          (fun τ => TaylorTerm.value v τ)).sum =
        ((p :: xs).map fun p => TaylorSeries.coefficientValue v (c - p.1) y * p.2.value v).sum
      rw [hmul, coeffAtAppend, List.map_append, List.sum_append, coeffAtHead]
      simp only [List.map_map, Function.comp_def]
      have hhead0 :
          ((TaylorSeries.coeffAt (c - p.1) y).map
            (fun r => (p.2.mul r).value v)).sum =
            p.2.value v * TaylorSeries.coefficientValue v (c - p.1) y := by
        simpa [TaylorSeries.coefficientValue, TaylorTerm.value_mul] using
          (List.sum_map_mul_left (TaylorSeries.coeffAt (c - p.1) y)
            (fun r => r.value v) (p.2.value v))
      have hhead :
          ((TaylorSeries.coeffAt (c - p.1) y).map
            (fun r => (p.2.mul r).value v)).sum =
            TaylorSeries.coefficientValue v (c - p.1) y * p.2.value v := by
        rw [hhead0, mul_comm]
      change ((TaylorSeries.coeffAt c (TaylorSeries.mul xs y)).map
        (fun τ => TaylorTerm.value v τ)).sum = _ at ih
      rw [hhead, ih]
      simp [List.map_cons, List.sum_cons]

private theorem coefficientValue_zero_of_lt_lowerBound {m d : ℕ}
    (v : TermValuation m d) {L c : ℝ} (x : TaylorSeries m d)
    (hx : TaylorSeries.LowerBound L x) (hc : c < L) :
    TaylorSeries.coefficientValue v c x = 0 := by
  have hfilter : x.filter (fun p => decide (p.1 = c)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    simp only [decide_eq_true_eq]
    intro heq
    have hbound := hx p hp
    rw [heq] at hbound
    exact (not_le_of_gt hc hbound)
  simp [TaylorSeries.coefficientValue, TaylorSeries.coeffAt, hfilter]

private theorem coefficientValueCons {m d : ℕ} (v : TermValuation m d)
    (c : ℝ) (p : ℝ × TaylorTerm m d) (xs : TaylorSeries m d) :
    TaylorSeries.coefficientValue v c (p :: xs) =
      if c = p.1 then p.2.value v + TaylorSeries.coefficientValue v c xs
      else TaylorSeries.coefficientValue v c xs := by
  by_cases hc : c = p.1
  · subst c
    simp [TaylorSeries.coefficientValue, TaylorSeries.coeffAt]
  · have hne : p.1 ≠ c := fun h => hc h.symm
    simp [TaylorSeries.coefficientValue, TaylorSeries.coeffAt, hc, hne]

private theorem coefficientValueZeroOfNotMemSupport {m d : ℕ}
    (v : TermValuation m d) (x : TaylorSeries m d) (c : ℝ)
    (hc : c ∉ (x.map Prod.fst).toFinset) :
    TaylorSeries.coefficientValue v c x = 0 := by
  have hfilter : x.filter (fun p => decide (p.1 = c)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    simp only [decide_eq_true_eq]
    intro heq
    have hmem : p.1 ∈ (x.map Prod.fst).toFinset := by
      apply List.mem_toFinset.mpr
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    have hmemc : c ∈ (x.map Prod.fst).toFinset := by simpa [heq] using hmem
    exact hc hmemc
  simp [TaylorSeries.coefficientValue, TaylorSeries.coeffAt, hfilter]

private theorem weightedValueEqCoefficients {m d : ℕ} (v : TermValuation m d)
    (f : ℝ → ℂ) (x : TaylorSeries m d) :
    (x.map fun p => f p.1 * p.2.value v).sum =
      ∑ c ∈ (x.map Prod.fst).toFinset, f c * TaylorSeries.coefficientValue v c x := by
  induction x with
  | nil => simp [TaylorSeries.coefficientValue]
  | cons p xs ih =>
      let s := (xs.map Prod.fst).toFinset
      have hs : ((p :: xs).map Prod.fst).toFinset = insert p.1 s := by simp [s]
      have hcoef (c : ℝ) : TaylorSeries.coefficientValue v c (p :: xs) =
          TaylorSeries.coefficientValue v c xs + (if c = p.1 then p.2.value v else 0) := by
        by_cases hc : c = p.1
        · subst c
          simp [coefficientValueCons]
          ring
        · simp [coefficientValueCons, hc]
      by_cases hp : p.1 ∈ s
      · rw [List.map_cons, List.sum_cons, hs, Finset.insert_eq_of_mem hp]
        have hpoint (c : ℝ) : f c * TaylorSeries.coefficientValue v c (p :: xs) =
            f c * TaylorSeries.coefficientValue v c xs +
              (if c = p.1 then f c * p.2.value v else 0) := by
          rw [hcoef c]
          by_cases h : c = p.1 <;> simp [h, mul_add]
        have hsum :
            (∑ c ∈ s, f c * TaylorSeries.coefficientValue v c (p :: xs)) =
              (∑ c ∈ s, f c * TaylorSeries.coefficientValue v c xs) +
                f p.1 * p.2.value v := by
          simp_rw [hpoint]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp [hp]
        calc
          f p.1 * p.2.value v + (xs.map fun q => f q.1 * q.2.value v).sum =
              f p.1 * p.2.value v +
                ∑ c ∈ s, f c * TaylorSeries.coefficientValue v c xs := by rw [ih]
          _ = (∑ c ∈ s, f c * TaylorSeries.coefficientValue v c xs) +
                f p.1 * p.2.value v := by ac_rfl
          _ = ∑ c ∈ s, f c * TaylorSeries.coefficientValue v c (p :: xs) := hsum.symm
      · rw [List.map_cons, List.sum_cons, hs, Finset.sum_insert hp]
        have hzero : TaylorSeries.coefficientValue v p.1 xs = 0 :=
          coefficientValueZeroOfNotMemSupport v xs p.1 hp
        have htail : (∑ c ∈ s, f c * TaylorSeries.coefficientValue v c (p :: xs)) =
            ∑ c ∈ s, f c * TaylorSeries.coefficientValue v c xs := by
          apply Finset.sum_congr rfl
          intro c hc
          have hne : c ≠ p.1 := by
            intro h
            exact hp (by simpa [h] using hc)
          simp [hcoef c, hne]
        calc
          f p.1 * p.2.value v + (xs.map fun q => f q.1 * q.2.value v).sum =
              f p.1 * p.2.value v +
                ∑ c ∈ s, f c * TaylorSeries.coefficientValue v c xs := by rw [ih]
          _ = f p.1 * TaylorSeries.coefficientValue v p.1 (p :: xs) +
                ∑ c ∈ s, f c * TaylorSeries.coefficientValue v c (p :: xs) := by
              rw [hcoef p.1, hzero, htail]
              simp
          _ = _ := by rfl

private theorem coefficientsEqBelowMul {m d : ℕ} (v : TermValuation m d)
    (M Lx Ly : ℝ) (x x' y y' : TaylorSeries m d)
    (hx : TaylorSeries.LowerBound Lx x) (hx' : TaylorSeries.LowerBound Lx x')
    (hy : TaylorSeries.LowerBound Ly y) (hy' : TaylorSeries.LowerBound Ly y')
    (hxx : TaylorSeries.CoefficientsEqBelow v (M - Ly) x x')
    (hyy : TaylorSeries.CoefficientsEqBelow v (M - Lx) y y') :
    TaylorSeries.CoefficientsEqBelow v M (TaylorSeries.mul x y) (TaylorSeries.mul x' y') := by
  intro c hc
  let sx := (x.map Prod.fst).toFinset
  let sx' := (x'.map Prod.fst).toFinset
  let support := sx ∪ sx'
  let left (a : ℝ) := TaylorSeries.coefficientValue v (c - a) y *
    TaylorSeries.coefficientValue v a x
  let right (a : ℝ) := TaylorSeries.coefficientValue v (c - a) y' *
    TaylorSeries.coefficientValue v a x'
  have hleft : TaylorSeries.coefficientValue v c (TaylorSeries.mul x y) =
      ∑ a ∈ sx, left a := by
    rw [coefficientValueMulFormula]
    simpa [left, sx] using
      (weightedValueEqCoefficients v (fun a => TaylorSeries.coefficientValue v (c - a) y) x)
  have hright : TaylorSeries.coefficientValue v c (TaylorSeries.mul x' y') =
      ∑ a ∈ sx', right a := by
    rw [coefficientValueMulFormula]
    simpa [right, sx'] using
      (weightedValueEqCoefficients v (fun a => TaylorSeries.coefficientValue v (c - a) y') x')
  have hleftExt : (∑ a ∈ sx, left a) = ∑ a ∈ support, left a := by
    apply Finset.sum_subset (by simp [support])
    intro a ha hnot
    simp [left, coefficientValueZeroOfNotMemSupport v x a hnot]
  have hrightExt : (∑ a ∈ sx', right a) = ∑ a ∈ support, right a := by
    apply Finset.sum_subset (by simp [support])
    intro a ha hnot
    simp [right, coefficientValueZeroOfNotMemSupport v x' a hnot]
  have hpoint : ∀ a ∈ support, left a = right a := by
    intro a ha
    have hxa : Lx ≤ a := by
      rcases Finset.mem_union.mp ha with h | h
      · have h' : a ∈ x.map Prod.fst := List.mem_toFinset.mp h
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h'
        exact hx p hp
      · have h' : a ∈ x'.map Prod.fst := List.mem_toFinset.mp h
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h'
        exact hx' p hp
    by_cases hcut : a < M - Ly
    · have hcoeffx := hxx a hcut
      have hcuty : c - a < M - Lx := by linarith
      have hcoeffy := hyy (c - a) hcuty
      simp [left, right, hcoeffx, hcoeffy]
    · have hcuty : c - a < Ly := by linarith
      have hzeroY := coefficientValue_zero_of_lt_lowerBound v y hy hcuty
      have hzeroY' := coefficientValue_zero_of_lt_lowerBound v y' hy' hcuty
      simp [left, right, hzeroY, hzeroY']
  calc
    TaylorSeries.coefficientValue v c (TaylorSeries.mul x y) =
        ∑ a ∈ sx, left a := hleft
    _ = ∑ a ∈ support, left a := hleftExt
    _ = ∑ a ∈ support, right a := by
      apply Finset.sum_congr rfl
      exact hpoint
    _ = ∑ a ∈ sx', right a := hrightExt.symm
    _ = TaylorSeries.coefficientValue v c (TaylorSeries.mul x' y') := hright.symm

private theorem foldrLowerBound {α : Type} (L : α → ℝ)
    (x : α → TaylorSeries m d) (a : List α)
    (hx : ∀ q ∈ a, TaylorSeries.LowerBound (L q) (x q)) :
    TaylorSeries.LowerBound ((a.map L).sum)
      (a.foldr (fun q acc => TaylorSeries.mul (x q) acc) TaylorSeries.one) := by
  induction a with
  | nil =>
      simpa using (TaylorSeries.lowerBound_one :
        TaylorSeries.LowerBound 0 (TaylorSeries.one : TaylorSeries m d))
  | cons q a ih =>
      have hq : TaylorSeries.LowerBound (L q) (x q) := hx q (by simp)
      have htail : ∀ r ∈ a, TaylorSeries.LowerBound (L r) (x r) := by
        intro r hr
        exact hx r (by simp [hr])
      have hmul := TaylorSeries.lowerBound_mul hq (ih htail)
      simpa only [List.map_cons, List.sum_cons, List.foldr_cons] using hmul

theorem TaylorSeries.foldr_mul_coefficients_eq
    {α : Type} (v : TermValuation m d) (a : List α) (L : α → ℝ)
    (x y : α → TaylorSeries m d) (M : ℝ)
    (hL : ∀ q ∈ a, L q ≤ 0)
    (hx : ∀ q ∈ a, TaylorSeries.LowerBound (L q) (x q))
    (hy : ∀ q ∈ a, TaylorSeries.LowerBound (L q) (y q))
    (hxy : ∀ q ∈ a, TaylorSeries.CoefficientsEqBelow v (M - (a.map L).sum) (x q) (y q)) :
    TaylorSeries.CoefficientsEqBelow v M
      (a.foldr (fun q acc => TaylorSeries.mul (x q) acc) TaylorSeries.one)
      (a.foldr (fun q acc => TaylorSeries.mul (y q) acc) TaylorSeries.one) := by
  revert M hL hx hy hxy
  induction a with
  | nil =>
      intro M hL hx hy hxy c hc
      rfl
  | cons q a ih =>
      intro M hL hx hy hxy
      let tailBound := (a.map L).sum
      have hTailL : ∀ r ∈ a, L r ≤ 0 := by
        intro r hr
        exact hL r (by simp [hr])
      have hTailX : ∀ r ∈ a, TaylorSeries.LowerBound (L r) (x r) := by
        intro r hr
        exact hx r (by simp [hr])
      have hTailY : ∀ r ∈ a, TaylorSeries.LowerBound (L r) (y r) := by
        intro r hr
        exact hy r (by simp [hr])
      have hTailXBound := foldrLowerBound L x a hTailX
      have hTailYBound := foldrLowerBound L y a hTailY
      have hHeadEq0 := hxy q (by simp)
      have hHeadEq : TaylorSeries.CoefficientsEqBelow v
          (M - (L q + tailBound)) (x q) (y q) := by
        simpa [tailBound, List.map_cons, List.sum_cons] using hHeadEq0
      have hHeadCut : M - tailBound ≤ M - (L q + tailBound) := by
        have hq := hL q (by simp)
        linarith
      have hHeadEq' : TaylorSeries.CoefficientsEqBelow v (M - tailBound) (x q) (y q) := by
        intro c hc
        exact hHeadEq c (lt_of_lt_of_le hc hHeadCut)
      have hTailEq : ∀ r ∈ a,
          TaylorSeries.CoefficientsEqBelow v ((M - L q) - tailBound) (x r) (y r) := by
        intro r hr
        have h := hxy r (by simp [hr])
        have h' : TaylorSeries.CoefficientsEqBelow v
            (M - (L q + tailBound)) (x r) (y r) := by
          simpa [tailBound, List.map_cons, List.sum_cons] using h
        have hcut : (M - L q) - tailBound = M - (L q + tailBound) := by ring
        rw [hcut]
        exact h'
      have hTailEq' := ih (M - L q) hTailL hTailX hTailY hTailEq
      change TaylorSeries.CoefficientsEqBelow v M
        (TaylorSeries.mul (x q)
          (a.foldr (fun r acc => TaylorSeries.mul (x r) acc) TaylorSeries.one))
        (TaylorSeries.mul (y q)
          (a.foldr (fun r acc => TaylorSeries.mul (y r) acc) TaylorSeries.one))
      exact coefficientsEqBelowMul v M (L q) tailBound
        (x q) (y q)
        (a.foldr (fun r acc => TaylorSeries.mul (x r) acc) TaylorSeries.one)
        (a.foldr (fun r acc => TaylorSeries.mul (y r) acc) TaylorSeries.one)
        (hx q (by simp)) (hy q (by simp)) hTailXBound hTailYBound
        hHeadEq' hTailEq'

end Hilbert16.ExponentialMonomial
