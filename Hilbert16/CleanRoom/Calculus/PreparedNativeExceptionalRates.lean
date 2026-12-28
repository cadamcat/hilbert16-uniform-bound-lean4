import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.PreparedAdjacentFreeExceptional
import Hilbert16.CleanRoom.Calculus.PreparedMarkedExceptional
import Hilbert16.CleanRoom.Calculus.PreparedNativeLineJets
import Hilbert16.CleanRoom.Calculus.PreparedReferenceFloor
/-! # The exceptional-rate bounds of the selected native flag -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

/-- The nonfree and boundary contributions to the incoming rate
use the actual prepared scales. Adjacent free contributions may be
paid by the uniform cap runs of the original family.
Source: `02-flags.tex:289–336,409–493,793–835`. -/
theorem nativeExceptionalRates_of_freeRates (F : FlagSignature m k) {C : ℝ} (Cnonnegative : 0 ≤ C)
    (power : ℕ) :
    ∃ K p : ℝ, 0 ≤ K ∧ 0 ≤ p ∧
      ∀ (P : FreePath F) (t : ℝ),
        (∀ i, i ∉ range F.freeNode → P.uncappedAnchor i = none) →
        (∀ i, 1 ≤ P.referenceLog i t ∧ 1 ≤ P.rate i t) →
        (∀ i j, i ≤ j → P.referenceLog j t ≤ P.referenceLog i t) →
        (∀ i, P.rate i t ≤ C * P.referenceLog i t * (1 + Real.log (P.referenceLog i t)) ^ power) →
        (∀ i j, j.val = i.val + 1 → PreparedExceptionalRateSource P i j t) →
        (∀ i j, j.val = i.val + 1 → i ∈ range F.freeNode → j ∈ range F.freeNode →
          let offset := (P.uncappedAnchor i).getD 0 * Real.exp (t - P.anchor)
          offset ≤ P.rate i t ∧ P.rate i t ≤
            2 * Real.exp ((C + 1 + (power : ℝ) + 1) * P.referenceLog j t) + offset) →
        ∀ i j, j.val = i.val + 1 →
          let offset := (P.uncappedAnchor i).getD 0 * Real.exp (t - P.anchor)
          offset ≤ P.rate i t ∧ P.rate i t ≤ K * Real.exp (p * P.referenceLog j t) + offset := by
  let p := C + 1 + (power : ℝ) + 1
  let mass := 1 + ∑ i, ∑ j, |F.coefficient i j|
  let K := 2 + 3 * mass / 2
  have pLarge : 1 ≤ p := by dsimp only [p]; have := Nat.cast_nonneg (α := ℝ) power; linarith
  have massNonnegative : 0 ≤ mass := by dsimp only [mass]; positivity
  have KLarge : 2 ≤ K := by dsimp only [K]; linarith only [massNonnegative]
  refine ⟨K, p, zero_le_two.trans KLarge, zero_le_one.trans pLarge, ?_⟩
  intro P t dependent floors order rates source freeRate i j step offset
  have exponential (l : Fin m) := (rates l).trans (polylogJet_le_exp (floors l).1 Cnonnegative power)
  rcases source i j step with ⟨dep, c, jBefore, child, rate⟩ | ⟨freeI, freeJ⟩ | ⟨x₀, mark, xPositive, low, high⟩
  · have off : offset = 0 := by simp [offset, dependent i dep]
    rw [off, add_zero]
    have coefficient : F.coefficient i c ≤ mass := calc
      _ ≤ |F.coefficient i c| := le_abs_self _
      _ ≤ ∑ l, |F.coefficient i l| := Finset.single_le_sum (f := fun l => |F.coefficient i l|)
        (fun l _ => abs_nonneg (F.coefficient i l)) (Finset.mem_univ c)
      _ ≤ ∑ j, ∑ l, |F.coefficient j l| := Finset.single_le_sum
        (f := fun j => ∑ l, |F.coefficient j l|)
        (fun j _ => Finset.sum_nonneg fun l _ => abs_nonneg (F.coefficient j l)) (Finset.mem_univ i)
      _ ≤ _ := by dsimp only [mass]; linarith
    have nonnegative := child.2.2.1.le
    have factor : 3 * F.coefficient i c / 2 ≤ K := by dsimp only [K]; linarith only [coefficient]
    have nextExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (order j c jBefore)
      (zero_le_one.trans pLarge))
    have payment : P.scale c t * P.rate c t ≤ Real.exp (p * P.referenceLog c t) := by
      unfold FreePath.scale
      rw [show p * P.referenceLog c t = P.referenceLog c t +
        (C + 1 + (power : ℝ)) * P.referenceLog c t by dsimp only [p]; ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (exponential c) (Real.exp_pos _).le
    have use := mul_le_mul (factor) (payment.trans nextExp)
      (mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (floors c).2)) (zero_le_two.trans KLarge)
    refine ⟨zero_le_one.trans (floors i).2, ?_⟩
    linarith only [rate, use]
  · have ordinary := freeRate i j step freeI freeJ
    refine ⟨ordinary.1, ordinary.2.trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right KLarge (Real.exp_pos _).le) le_rfl
  · have actual : offset = x₀ * Real.exp (t - P.anchor) := by simp [offset, mark]
    rw [actual]
    have payment : Real.exp (P.referenceLog j t / 2) ≤ Real.exp (p * P.referenceLog j t) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right pLarge (zero_le_one.trans (floors j).1), (floors j).1]
    exact ⟨low, high.trans (add_le_add (mul_le_mul KLarge payment (Real.exp_pos _).le
      (zero_le_two.trans KLarge)) le_rfl)⟩

/-- Separate the actual uncapped offset from the native entering rate.
Every other part is bounded exponentially in the succeeding real
logarithm. Source: `02-flags.tex:289–336,409–467,793–835`. -/
theorem nativeExceptionalRates (F : FlagSignature m k) {C : ℝ} (Cnonnegative : 0 ≤ C) (power : ℕ) :
    ∃ K p : ℝ, 0 ≤ K ∧ 0 ≤ p ∧
      ∀ (P : FreePath F) (A : FlagSequence F) (q : ℕ) (B : ℝ) (η : Fin k → ℝ),
        (∀ l, GlobalFreeNodeRule A q P B η l) → (∀ l, η l ≤ 1) →
        (∀ i, i ∉ range F.freeNode → P.uncappedAnchor i = none) →
        ∀ t : ℝ, P.start < t →
          (∀ i, 1 ≤ P.referenceLog i t ∧ 1 ≤ P.rate i t) →
          (∀ i j, i ≤ j → P.referenceLog j t ≤ P.referenceLog i t ∧ P.rate j t ≤ P.rate i t) →
          (∀ i, P.rate i t ≤ C * P.referenceLog i t * (1 + Real.log (P.referenceLog i t)) ^ power) →
          (∀ i j, j.val = i.val + 1 → PreparedExceptionalRateSource P i j t) →
          ∀ i j, j.val = i.val + 1 →
            let offset := (P.uncappedAnchor i).getD 0 * Real.exp (t - P.anchor)
            offset ≤ P.rate i t ∧ P.rate i t ≤ K * Real.exp (p * P.referenceLog j t) + offset := by
  obtain ⟨K, p, kPositive, pPositive, rate⟩ :=
    nativeExceptionalRates_of_freeRates F Cnonnegative power
  refine ⟨K, p, kPositive, pPositive, ?_⟩
  intro P A q B η rules tuningSmall dependent t started floors order rates source
  refine rate P t dependent floors (fun i j ord => (order i j ord).1) rates source ?_
  intro i j step freeI freeJ
  obtain ⟨l, rfl⟩ := freeI
  obtain ⟨next, rfl⟩ := freeJ
  have exponential := (rates (F.freeNode next)).trans
    (polylogJet_le_exp (floors (F.freeNode next)).1 Cnonnegative power)
  exact FreePath.adjacentFree_markedRates P A q B η rules tuningSmall step started
    (show 0 ≤ C + 1 + (power : ℝ) by positivity) (floors _).1 exponential
    (fun l => (floors _).2) (fun l later => (order _ _ later).2) (fun l later => (order _ _ later).1)

/-- On the selected native ray the source bounds the exceptional
entry cost and, when its mark is large, the incoming real speed.
Source: `02-flags.tex:793–835`. -/
theorem nativeExceptionalEstimates (F : FlagSignature m k) {C anchorFloor : ℝ}
    (Cnonnegative : 0 ≤ C) (anchorNonnegative : 0 ≤ anchorFloor) (power : ℕ) :
    ∃ (K : ℝ) (error : ℕ → VanishingModulus), 2 ≤ K ∧
        ∀ (P : FreePath F) (A : FlagSequence F) (q : ℕ) (B : ℝ) (η : Fin k → ℝ),
          (∀ l, GlobalFreeNodeRule A q P B η l) → (∀ l, η l ≤ 1) →
          (∀ i, i ∉ range F.freeNode → P.uncappedAnchor i = none) → -anchorFloor ≤ P.anchor →
          ∀ t : ℝ, P.start < t →
            (∀ i, 1 ≤ P.referenceLog i t ∧ 1 ≤ P.rate i t) →
            (∀ i j, i ≤ j → P.referenceLog j t ≤ P.referenceLog i t ∧ P.rate j t ≤ P.rate i t) →
            (∀ i, P.rate i t ≤ C * P.referenceLog i t * (1 + Real.log (P.referenceLog i t)) ^ power) →
            (∀ i j, j.val = i.val + 1 → PreparedExceptionalRateSource P i j t) →
            ∀ (j : Fin m) (pos : 0 < j.val),
              let i : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
              (∀ N : ℕ, Real.log (2 + P.rate i t) ≤ K * P.enteringExceptional j +
                (error N).value t * P.scale j t / (1 + P.referenceLog j t) ^ N) ∧
              (K < P.enteringExceptional j →
                Real.exp (P.enteringExceptional j) * Real.exp (t - P.anchor) / K ≤ P.rate i t) := by
  obtain ⟨A₀, p, A₀Nonnegative, pNonnegative, rates⟩ := nativeExceptionalRates F Cnonnegative power
  obtain ⟨K, error, KLarge, pay⟩ :=
    nativeExceptionalEstimates_of_markedRates F A₀Nonnegative pNonnegative anchorNonnegative
  refine ⟨K, error, KLarge, ?_⟩
  intro P A q B η rules tuningSmall dependent anchor t past floors order upper source j jPositive i
  have succ : j.val = i.val + 1 := by dsimp only [i]; omega
  have gap := rates P A q B η rules tuningSmall dependent t past
    floors order upper source i j succ
  have terminal : j ≤ P.smallestNode := Fin.le_def.mpr (by have := P.smallest_last; have := j.isLt; omega)
  have clock : Real.exp t ≤ P.referenceLog j t := (P.smallest_log t past).symm.le.trans (order _ _ terminal).1
  exact pay P t j jPositive anchor (floors j).1 clock (zero_le_one.trans (floors i).2) gap

#print axioms nativeExceptionalRates_of_freeRates
#print axioms nativeExceptionalRates
#print axioms nativeExceptionalEstimates

end Hilbert16.CleanRoom
