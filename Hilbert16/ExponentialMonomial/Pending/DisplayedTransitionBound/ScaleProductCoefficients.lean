import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Coefficients built from atlas raws and legal dependent scales -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

/-- A coefficient made only from atlas factors, dependent scales retained
at its band, scalar multiplication and multiplication. -/
inductive TaylorTerm.ScaleProduct {m k : ℕ} (F : FlagSignature m k) (d : ℕ) : TaylorTerm m (d + 1) → Prop
  | one : ScaleProduct F d TaylorTerm.one
  | factor (l : Fin m) (α : Space (d + 1)) : ScaleProduct F d (TaylorTerm.factor l α)
  | dependent (l : Fin m) (hd : d < l.val) (hl : l ∉ Set.range F.freeNode) :
      ScaleProduct F d (BandExpansion.dependentScale F l)
  | smul (c : ℂ) {τ : TaylorTerm m (d + 1)} : ScaleProduct F d τ → ScaleProduct F d (τ.smul c)
  | mul {τ σ : TaylorTerm m (d + 1)} : ScaleProduct F d τ → ScaleProduct F d σ →
      ScaleProduct F d (τ.mul σ)

/-- Every original coefficient occurrence has the scale product form. -/
def TaylorSeries.ScaleProducts {m k d : ℕ} (F : FlagSignature m k) (P : TaylorSeries m (d + 1)) : Prop :=
  ∀ p ∈ P, TaylorTerm.ScaleProduct F d p.2

variable {m k d : ℕ} {F : FlagSignature m k}

namespace TaylorSeries.ScaleProducts

protected theorem one : ScaleProducts F (TaylorSeries.one : TaylorSeries m (d + 1)) := by
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact TaylorTerm.ScaleProduct.one

theorem append {P Q : TaylorSeries m (d + 1)} (hP : ScaleProducts F P) (hQ : ScaleProducts F Q) :
    ScaleProducts F (P ++ Q) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hP p hp
  · exact hQ p hp

theorem smul (c : ℂ) {P : TaylorSeries m (d + 1)} (hP : ScaleProducts F P) :
    ScaleProducts F (TaylorSeries.smul c P) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact TaylorTerm.ScaleProduct.smul c (hP q hq)

theorem mul {P Q : TaylorSeries m (d + 1)} (hP : ScaleProducts F P) (hQ : ScaleProducts F Q) :
    ScaleProducts F (TaylorSeries.mul P Q) := by
  intro p hp
  obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  exact TaylorTerm.ScaleProduct.mul (hP q hq) (hQ r hr)

theorem truncate (M : ℝ) {P : TaylorSeries m (d + 1)} (hP : ScaleProducts F P) :
    ScaleProducts F (TaylorSeries.truncate M P) := fun p hp => hP p (List.mem_filter.mp hp).1

theorem powTrunc (M : ℝ) {P : TaylorSeries m (d + 1)} (hP : ScaleProducts F P) (N : ℕ) :
    ScaleProducts F (TaylorSeries.powTrunc M P N) := by
  induction N with
  | zero => exact ScaleProducts.one
  | succ N ih => exact (ih.mul hP).truncate M

theorem expSubOne (M : ℝ) {P : TaylorSeries m (d + 1)} (hP : ScaleProducts F P) :
    ScaleProducts F (TaylorSeries.expSubOne M P) := by
  intro p hp
  obtain ⟨N, _, hN⟩ := List.mem_flatMap.mp hp
  exact ((hP.powTrunc M (N + 1)).smul _) p hN

theorem expTrunc (M : ℝ) {P : TaylorSeries m (d + 1)} (hP : ScaleProducts F P) :
    ScaleProducts F (TaylorSeries.expTrunc M P) := ScaleProducts.one.append (hP.expSubOne M)

end TaylorSeries.ScaleProducts

/-- Every positive background seed is a single atlas raw. -/
theorem BandExpansion.backgroundIncrement_scaleProducts (K : BandChildren m d) (l : Fin m) :
    TaylorSeries.ScaleProducts F (backgroundIncrement K l) := by
  intro p hp
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
  exact TaylorTerm.ScaleProduct.factor l _

/-- The descending rate expansion uses only legal later dependent scales. -/
theorem BandExpansion.rateDifference_scaleProducts (F : FlagSignature m k)
    (K : BandChildren m d) (M : ℝ) (l : Fin m) (hdl : d < l.val) :
    TaylorSeries.ScaleProducts F (rateDifference F K M l) := by
  induction hdiff : m - l.val using Nat.strong_induction_on generalizing l with
  | _ r ih =>
    rw [rateDifference]
    split_ifs with hl
    · intro p hp; simp at hp
    · apply TaylorSeries.ScaleProducts.truncate
      apply TaylorSeries.ScaleProducts.mul
      · intro p hp
        obtain rfl := List.mem_singleton.mp hp
        exact TaylorTerm.ScaleProduct.dependent l (by omega) hl
      · apply TaylorSeries.ScaleProducts.expSubOne
        apply TaylorSeries.ScaleProducts.append
        · intro p hp
          obtain ⟨q, _, hp⟩ := List.mem_flatMap.mp hp
          split_ifs at hp with hq
          · exact (TaylorSeries.ScaleProducts.smul _
              (ih (m - q.1.val) (by omega) q.1 (by omega) rfl)) p hp
          · simp at hp
        · exact backgroundIncrement_scaleProducts K l

/-- The original background factor polynomial has this same coefficient form. -/
theorem BandExpansion.backgroundFactor_scaleProducts (K : BandChildren m d) (M : ℝ)
    (τ : TaylorTerm m d) (l : Fin m) : TaylorSeries.ScaleProducts F (backgroundFactor K M τ l) := by
  unfold backgroundFactor
  split
  · exact TaylorSeries.ScaleProducts.one
  · exact ((backgroundIncrement_scaleProducts K l).smul _).expTrunc M

/-- Both parts of the original positive expansion have scale product
coefficients, at every real cutoff and without a condition on the parent. -/
theorem BandExpansion.positiveExpansion_scaleProducts (F : FlagSignature m k)
    (K : BandChildren m d) (M : ℝ) (τ : TaylorTerm m d) :
    TaylorSeries.ScaleProducts F (positiveExpansion F K M τ) := by
  unfold positiveExpansion
  apply TaylorSeries.ScaleProducts.truncate
  apply TaylorSeries.ScaleProducts.mul
  · have hfold : ∀ ls : List (Fin m), TaylorSeries.ScaleProducts F
        (ls.foldr (fun l acc => TaylorSeries.mulTrunc M (backgroundFactor K M τ l) acc) TaylorSeries.one) := by
      intro ls
      induction ls with
      | nil => exact TaylorSeries.ScaleProducts.one
      | cons l ls ih => exact ((backgroundFactor_scaleProducts K M τ l).mul ih).truncate M
    exact hfold _
  · apply TaylorSeries.ScaleProducts.expTrunc
    intro p hp
    obtain ⟨l, _, hp⟩ := List.mem_flatMap.mp hp
    split_ifs at hp with hl
    · exact ((rateDifference_scaleProducts F K M l hl).smul _) p hp
    · simp at hp

end Hilbert16.ExponentialMonomial
