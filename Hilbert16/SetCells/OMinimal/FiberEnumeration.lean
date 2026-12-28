import Mathlib.Data.Set.Card
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Data.Finset.Sort
import Hilbert16.Preparation.Statements
/-!
# Enumerating a finite set of reals by repeated minima

Removing the smallest element `j` times from a finite set of reals leaves
the elements of index at least `j` in increasing order. Its infimum is the
element of index `j`. Each removal step is a first-order condition: an
element survives when some surviving element lies below it.
-/

namespace Hilbert16.SetCells.OMinimal

open Set

/-- The elements left after removing the `j` smallest elements. -/
def dropLow (s : Set ℝ) : ℕ → Set ℝ
  | 0 => s
  | j + 1 => {t | t ∈ dropLow s j ∧ ∃ u, u ∈ dropLow s j ∧ u < t}

/-- The increasing enumeration of a finite set of reals. -/
noncomputable def enumFin (s : Set ℝ) (hs : s.Finite) : Fin s.ncard ↪o ℝ :=
  hs.toFinset.orderEmbOfFin (Set.ncard_eq_toFinset_card s hs).symm

theorem range_enumFin (s : Set ℝ) (hs : s.Finite) : range (enumFin s hs) = s := by
  unfold enumFin
  rw [Finset.range_orderEmbOfFin]
  exact hs.coe_toFinset

theorem enumFin_mem (s : Set ℝ) (hs : s.Finite) (i : Fin s.ncard) : enumFin s hs i ∈ s := by
  have h := mem_range_self (f := enumFin s hs) i
  rwa [range_enumFin s hs] at h

theorem dropLow_eq (s : Set ℝ) (hs : s.Finite) (j : ℕ) :
    dropLow s j = enumFin s hs '' {i | j ≤ i.val} := by
  induction j with
  | zero =>
      simp only [dropLow, Nat.zero_le, ofPred_true, image_univ]
      exact (range_enumFin s hs).symm
  | succ j ih =>
      ext t
      simp only [dropLow, ih, mem_ofPred_eq, mem_image]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, u, ⟨i', hi', rfl⟩, hlt⟩
        refine ⟨i, ?_, rfl⟩
        have hi'i : i' < i := (enumFin s hs).lt_iff_lt.mp hlt
        have : i'.val < i.val := hi'i
        omega
      · rintro ⟨i, hi, rfl⟩
        have hjk : j < s.ncard := by have := i.isLt; omega
        refine ⟨⟨i, by omega, rfl⟩, enumFin s hs ⟨j, hjk⟩, ⟨⟨j, hjk⟩, le_rfl, rfl⟩, ?_⟩
        apply (enumFin s hs).lt_iff_lt.mpr
        change j < i.val
        omega

theorem dropLow_subset (s : Set ℝ) (j : ℕ) : dropLow s j ⊆ s := by
  induction j with
  | zero => exact Subset.rfl
  | succ j ih => exact fun t ht => ih ht.1

theorem dropLow_succ_subset (s : Set ℝ) (j : ℕ) : dropLow s (j + 1) ⊆ dropLow s j :=
  fun _ ht => ht.1

theorem dropLow_nonempty_iff (s : Set ℝ) (hs : s.Finite) (j : ℕ) :
    (dropLow s j).Nonempty ↔ j < s.ncard := by
  rw [dropLow_eq s hs]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩⟩
    have := i.isLt
    change j ≤ i.val at hi
    omega
  · intro hj
    exact ⟨_, ⟨⟨j, hj⟩, (le_rfl : j ≤ j), rfl⟩⟩

theorem sInf_dropLow (s : Set ℝ) (hs : s.Finite) (j : ℕ) (hj : j < s.ncard) :
    sInf (dropLow s j) = enumFin s hs ⟨j, hj⟩ := by
  rw [dropLow_eq s hs]
  apply le_antisymm
  · apply csInf_le
    · refine ⟨enumFin s hs ⟨j, hj⟩, ?_⟩
      rintro _ ⟨i, hi, rfl⟩
      exact (enumFin s hs).le_iff_le.mpr (show j ≤ i.val from hi)
    · exact ⟨⟨j, hj⟩, (le_rfl : j ≤ j), rfl⟩
  · apply le_csInf
    · exact ⟨_, ⟨⟨j, hj⟩, (le_rfl : j ≤ j), rfl⟩⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact (enumFin s hs).le_iff_le.mpr (show j ≤ i.val from hi)

theorem sInf_dropLow_mem (s : Set ℝ) (hs : s.Finite) (j : ℕ) (hj : j < s.ncard) :
    sInf (dropLow s j) ∈ s := by
  rw [sInf_dropLow s hs j hj]
  exact enumFin_mem s hs _

/-- The repeated minima are strictly increasing while they exist. -/
theorem sInf_dropLow_lt (s : Set ℝ) (hs : s.Finite) (j : ℕ) (hj : j + 1 < s.ncard) :
    sInf (dropLow s j) < sInf (dropLow s (j + 1)) := by
  rw [sInf_dropLow s hs j (by omega), sInf_dropLow s hs (j + 1) hj]
  apply (enumFin s hs).lt_iff_lt.mpr
  change j < j + 1
  omega

/-- The repeated minima enumerate the set. -/
theorem mem_iff_exists_sInf_dropLow (s : Set ℝ) (hs : s.Finite) (t : ℝ) :
    t ∈ s ↔ ∃ j, j < s.ncard ∧ t = sInf (dropLow s j) := by
  constructor
  · intro ht
    rw [← range_enumFin s hs] at ht
    obtain ⟨i, rfl⟩ := ht
    exact ⟨i.val, i.isLt, (sInf_dropLow s hs i.val i.isLt).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact sInf_dropLow_mem s hs j hj

end Hilbert16.SetCells.OMinimal
