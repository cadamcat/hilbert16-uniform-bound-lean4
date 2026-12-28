import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeaf
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.WidthLowerOrder
import Hilbert16.Retest.PrefixSupport
/-! # The factors of the triangular logarithmic derivatives

An active row and its successors involve only later scale
indices. The leading nonzero component of the original
exponent therefore dominates either sign of the whole row.
One and the same power bound pays for both of them.
Source: `05-elimination.tex:69–82,118–131,156–173,419–423`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Factors

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m M k K : ℕ} {F : FlagSignature m k} {G : FlagSignature M K}
  {a : ℕ → Space m} {ρ : ℕ → ℝ} {ν γ : Space m} {j : Fin m}

theorem edge_le {i j : Fin m} (path : Relation.ReflTransGen (edge F) i j) : i ≤ j := by
  induction path with
  | refl => exact le_rfl
  | tail _ step ih =>
    exact ih.trans (le_of_lt (lt_of_not_ge (fun h => step.2 (F.triangular _ _ h))))

private theorem later (A : FlagSequence G) (same : m = M)
    (read : ∀ i j, a i j = A.scale i (Fin.cast same j))
    (nz : 0 < γ j) (first : ∀ i, i < j → γ i = 0) (vanish : ∀ i, i ≤ j → ν i = 0) :
    ∀ᶠ i in atTop, exponential γ (a i) ≤ exponential ν (a i) := by
  have pos : 0 < exponentOfCoordinates m (fun i => ((1 : ℕ) : ℝ) * γ i - ν i) := by
    rw [← exponentOfCoordinates_zero m]
    refine exponentOfCoordinates_lt_of_first_difference _ _ j (fun i h => ?_) ?_
    · simp [first i h, vanish i h.le]
    · simpa [vanish j le_rfl] using nz
  have test := exponential_le_one_at A same read pos.le
  filter_upwards [test] with i hi
  rw [← exponential_power_iff, pow_one] at hi
  exact hi

private theorem trailing (A : FlagSequence G) (same : m = M)
    (read : ∀ i j, a i j = A.scale i (Fin.cast same j)) (paid : moderate γ a ρ)
    (nz : 0 < γ j) (first : ∀ i, i < j → γ i = 0)
    (vanish : ∀ i, i ≤ j → ν i = 0) : moderate ν a ρ := by
  obtain ⟨N, both⟩ := paid
  have one := later A same read nz first vanish
  have two := later (ν := -ν) A same read nz first (fun i h => by simp [vanish i h])
  refine ⟨N, ?_⟩
  filter_upwards [one, two, both] with i hi hn hb
  rw [exponential_neg] at hn
  exact ⟨hb.1.trans hi, hb.1.trans hn⟩

theorem moderate.later (A : FlagSequence G) (same : m = M)
    (read : ∀ i j, a i j = A.scale i (Fin.cast same j)) (paid : moderate γ a ρ)
    (nz : γ j ≠ 0) (vanish : ∀ i, i ≤ j → ν i = 0) : moderate ν a ρ := by
  obtain ⟨l, hl, first⟩ := Set.exists_min_image {i | γ i ≠ 0} id (Set.toFinite _) ⟨j, nz⟩
  have small : l ≤ j := first _ nz
  have zero : ∀ i, i < l → γ i = 0 :=
    fun i hi => Classical.byContradiction fun h => hi.not_ge (first _ h)
  have tail : ∀ i, i ≤ l → ν i = 0 := fun i h => vanish i (h.trans small)
  rcases lt_or_gt_of_ne (show γ l ≠ 0 from hl) with neg | pos
  · exact trailing A same read paid.neg (neg_pos.mpr neg) (fun i h => by simp [zero i h]) tail
  · exact trailing A same read paid pos zero tail

theorem moderate.rows (A : FlagSequence G) (same : m = M)
    (read : ∀ i j, a i j = A.scale i (Fin.cast same j)) (paid : moderate γ a ρ)
    (seen : ν ∈ Factors.rows F γ) : moderate ν a ρ := by
  classical
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp seen
  obtain ⟨_, j, first, path⟩ := of_decide_eq_true (List.mem_filter.mp hi).2
  exact paid.later A same read first (fun l h => F.triangular _ _ (h.trans (edge_le path)))

#print axioms edge_le
#print axioms moderate.later
#print axioms moderate.rows

end Hilbert16.CleanRoom.Factors
