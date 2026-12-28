import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumberChildStep
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.UniformFamilies
/-! # Controls for the next selected child

At each finite prefix the rates, angles and clock values of the earlier
children determine one angle cap and one clock allowance for the next
child. Source: `03-separation.tex:91–112,1065–1116,1241–1255,1357–1365`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

/-- Finite earlier-child numbers determine the next cap, precision and
allowance before the actual selected children are read. -/
theorem exists_child_preparation_of_earlier_numbers (a : ℝ)
    (prior : ∀ t ∈ earlierChildSet C p ell a, EarlierUpgradeNumbers) :
    ∃ ε κ clock : ℝ, 0 < ε ∧ 0 < κ ∧ 0 ≤ clock ∧
      ∀ t (ht : t ∈ earlierChildSet C p ell a),
        2 * ε ≤ (prior t ht).angle ∧ 4 * (a - t) * ε ≤ (prior t ht).precision ∧
          κ ≤ (5 / 8) * (prior t ht).precision ∧ (prior t ht).clock ≤ clock := by
  classical
  let keys := earlierChildSet C p ell a
  have finite : keys.Finite := earlierChildSet_finite C p ell a
  let angle (t : ℝ) := if ht : t ∈ keys then (prior t ht).angle else 1
  let precision (t : ℝ) := if ht : t ∈ keys then (prior t ht).precision else 1
  let usedClock (t : ℝ) := if ht : t ∈ keys then (prior t ht).clock else 0
  obtain ⟨e, he, lowerAngle⟩ := exists_pos_le_on finite angle (fun t ht => by
    simpa [angle, ht] using (prior t ht).positive_angle)
  obtain ⟨r, hr, lowerRate⟩ := exists_pos_le_on finite precision (fun t ht => by
    simpa [precision, ht] using (prior t ht).positive_precision)
  obtain ⟨L, large⟩ := (finite.image fun t => a - t).bddAbove
  obtain ⟨v, bounded⟩ := (finite.image usedClock).bddAbove
  let Δ := max 1 L
  let ε := min 1 (min (e / 2) (r / (4 * Δ)))
  let κ := (5 / 8) * r
  let clock := max 0 v
  have hΔ : 0 < Δ := one_pos.trans_le (le_max_left _ _)
  have heps : 0 < ε := lt_min one_pos (lt_min (half_pos he) (div_pos hr (mul_pos (by norm_num) hΔ)))
  refine ⟨ε, κ, clock, heps, mul_pos (by norm_num) hr, le_max_left _ _, ?_⟩
  intro t ht
  have kept : t ∈ keys := ht
  have ae : e ≤ (prior t ht).angle := by
    simpa only [angle, dite_eq_left kept] using lowerAngle t ht
  have pr : r ≤ (prior t ht).precision := by
    simpa only [precision, dite_eq_left kept] using lowerRate t ht
  have gapBound : a - t ≤ Δ := (large ⟨t, ht, rfl⟩).trans (le_max_right _ _)
  have w : ε ≤ e / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have readAngle : 2 * ε ≤ e := by linarith
  have x : ε ≤ r / (4 * Δ) := (min_le_right _ _).trans (min_le_right _ _)
  have pay := (le_div_iff₀ (mul_pos (by norm_num) hΔ)).mp x
  have product : 4 * (a - t) * ε ≤ r := by
    have mul := mul_le_mul_of_nonneg_right gapBound heps.le
    nlinarith
  have time : (prior t ht).clock ≤ v := by
    have h : usedClock t ≤ v := bounded ⟨t, ht, rfl⟩
    simpa only [usedClock, dite_eq_left kept] using h
  exact ⟨readAngle.trans ae, product.trans pr, mul_le_mul_of_nonneg_left pr (by norm_num),
    time.trans (le_max_right _ _)⟩

/-- The cap of the next join reads only the finitely many earlier
children and their already fixed numerical estimates. -/
theorem exists_child_controls_of_earlier_numbers (a : ℝ)
    (prior : ∀ t ∈ earlierChildSet C p ell a, EarlierUpgradeNumbers) :
    ∃ ε κ clock : ℝ, 0 < ε ∧ 0 < κ ∧ 0 ≤ clock ∧
      ∀ (P : UniformPrefixFamily D p ell) (U : UniformEarlierUpgrades P a),
        (∀ t (ht : t ∈ earlierChildSet C p ell a), (prior t ht).Pays (U t ht)) →
        (∀ t (ht : t ∈ earlierChildSet C p ell a),
          2 * ε ≤ (U t ht).epsilon ∧ 4 * (a - t) * ε ≤ (U t ht).precision) ∧
        (∀ t (ht : t ∈ earlierChildSet C p ell a), κ ≤ (5 / 8) * (U t ht).precision) ∧
        (∀ t (ht : t ∈ earlierChildSet C p ell a), clockValue (U t ht).far ≤ clock) := by
  obtain ⟨ε, κ, clock, eps0, κ0, clock0, prepare⟩ := exists_child_preparation_of_earlier_numbers a prior
  refine ⟨ε, κ, clock, eps0, κ0, clock0, fun P U hU => ⟨?_, ?_, ?_⟩⟩
  · intro t ht
    obtain ⟨angle, precision, _, _⟩ := prepare t ht
    exact ⟨angle.trans (hU t ht).2.1, precision.trans (hU t ht).1⟩
  · intro t ht
    exact (prepare t ht).2.2.1.trans (mul_le_mul_of_nonneg_left (hU t ht).1 (by norm_num))
  · intro t ht
    exact (hU t ht).2.2.trans (prepare t ht).2.2.2

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.exists_child_preparation_of_earlier_numbers
#print axioms Hilbert16.CleanRoom.Cleanup.exists_child_controls_of_earlier_numbers
