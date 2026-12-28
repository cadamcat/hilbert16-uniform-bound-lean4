import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestTaylorCutoffPerm
import Hilbert16.CleanRoom.Tools.RetestTaylorPositivePart
import Hilbert16.CleanRoom.Tools.RetestTaylorPruneAlgebra
import Hilbert16.ExponentialMonomial.Pending.TaylorMinExponentLowerBound
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # The common cutoff for a full Taylor expansion with negative factors -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial.TaylorSeries
open Set Classical Hilbert16.Blueprint
variable {m d : ℕ}

/-- The selected nonpositive lower bound of a finite series. -/
def minZero (X : TaylorSeries m d) : ℝ := min 0 (minExponent X)

theorem minZero_lower (X : TaylorSeries m d) : LowerBound (minZero X) X :=
  fun a ha => (min_le_right 0 _).trans (minExponent_lowerBound X a ha)

/-- A common lower bound survives the selected minimum whenever it is
nonpositive, including the empty list. -/
theorem le_minZero {X : TaylorSeries m d} {L : ℝ} (nonpos : L ≤ 0) (h : LowerBound L X) : L ≤ minZero X := by
  apply le_min nonpos
  unfold minExponent
  induction X with
  | nil => exact nonpos.trans zero_le_one
  | cons a xs ih =>
    change L ≤ min a.1 ((xs.map Prod.fst).foldr min 1)
    exact le_min (h a (List.mem_cons_self ..)) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem minZero_perm {X Y : TaylorSeries m d} (h : X.Perm Y) : minZero X = minZero Y := by
  apply le_antisymm
  · apply le_minZero (min_le_left 0 _)
    intro a ha
    exact minZero_lower X a (h.mem_iff.mpr ha)
  · apply le_minZero (min_le_left 0 _)
    intro a ha
    exact minZero_lower Y a (h.mem_iff.mp ha)

/-- Mapping one extracted factor list does not change its largest
nonpositive lower bound. Deleting syntactic zero factors only increases it. -/
theorem minZero_truncate_prune_lower (live : Fin m → Space d → Prop) (T : ℝ) (X : TaylorSeries m d) :
    minZero X ≤ minZero (truncate T (prune live X)) :=
  le_minZero (min_le_left 0 _) (lowerBound_truncate (prune_lower live (minZero_lower X)))

theorem truncate_mul_left_nonnegative (T : ℝ) (X Y : TaylorSeries m d) (hy : LowerBound 0 Y) :
    truncate T (mul (truncate T X) Y) = truncate T (mul X Y) := by
  exact by
    -- The literal truncation rule holds before comparison of multiplicities.
    induction X with
    | nil => rfl
    | cons a xs ih =>
      by_cases ha : a.1 < T
      · have head : truncate T (a::xs) = a::truncate T xs := by simp [truncate,ha]
        rw [head]
        change truncate T ((Y.map (fun q => (a.1+q.1,a.2.mul q.2))) ++ mul (truncate T xs) Y) =
          truncate T ((Y.map (fun q => (a.1+q.1,a.2.mul q.2))) ++ mul xs Y)
        simp only [truncate,List.filter_append] at *
        rw [ih]
      · have empty : truncate T (Y.map (fun q => (a.1+q.1,a.2.mul q.2))) = [] := by
          unfold truncate
          apply List.filter_eq_nil_iff.mpr
          intro q hq
          obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
          have bound := hy b hb
          have notLt : ¬ a.1+b.1 < T := by linarith
          simp [notLt]
        have tail : truncate T (a::xs) = truncate T xs := by simp [truncate,ha]
        rw [tail,ih]
        change truncate T (mul xs Y) = truncate T ((Y.map (fun q => (a.1+q.1,a.2.mul q.2))) ++ mul xs Y)
        have app : truncate T ((Y.map (fun q => (a.1+q.1,a.2.mul q.2))) ++ mul xs Y) =
            truncate T (Y.map (fun q => (a.1+q.1,a.2.mul q.2))) ++ truncate T (mul xs Y) := List.filter_append _ _
        rw [app,empty,List.nil_append]

/-- If the potentially contributing negative-factor lists agree, the
comparison of positive factors need only reach the cutoff shifted by
the common nonpositive minimum of those contributing factors. -/
theorem PermBelow.mul_positive_tail {T : ℝ} {X X' B B' : TaylorSeries m d}
    (factors : PermBelow T X X') (hb : LowerBound 0 B) (hb' : LowerBound 0 B')
    (positive : PermBelow (T-minZero (truncate T X)) B B') :
    PermBelow T (TaylorSeries.mul X B) (TaylorSeries.mul X' B') := by
  let L := minZero (truncate T X)
  have low : LowerBound L (truncate T X) := minZero_lower _
  have low' : LowerBound L (truncate T X') := fun a ha => low a (factors.mem_iff.mpr ha)
  have factorCut : PermBelow (T-0) (truncate T X) (truncate T X') := by
    unfold PermBelow
    rw [sub_zero,truncate_twice le_rfl,truncate_twice le_rfl]
    exact factors
  have common := PermBelow.mul low low' hb hb' factorCut positive
  unfold PermBelow at *
  rw [truncate_mul_left_nonnegative T X B hb,truncate_mul_left_nonnegative T X' B' hb'] at common
  exact common

/-- Translating the extracted exponent translates its truncation bound. -/
theorem truncate_shift (M e : ℝ) (X : TaylorSeries m d) : truncate M (shift e X) = shift e (truncate (M-e) X) := by
  unfold truncate shift
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro a _
  change decide (a.1+e < M) = decide (a.1 < M-e)
  have iff : a.1+e < M ↔ a.1 < M-e := by constructor <;> intro ha <;> linarith
  by_cases h : a.1 < M-e
  · simp [h,iff.mpr h]
  · simp [h,mt iff.mp h]

theorem PermBelow.shift {M e : ℝ} {X Y : TaylorSeries m d} (h : PermBelow (M-e) X Y) :
    PermBelow M (shift e X) (shift e Y) := by
  unfold PermBelow at *
  rw [truncate_shift,truncate_shift]
  exact h.map _

/-- Multiplication by one zero-exponent Taylor term is a literal list
map, and preserves comparison at the same cutoff. -/
theorem PermBelow.base {M : ℝ} {X Y : TaylorSeries m d} (h : PermBelow M X Y) (τ : TaylorTerm m d) :
    PermBelow M (TaylorSeries.mul [(0,τ)] X) (TaylorSeries.mul [(0,τ)] Y) := by
  unfold PermBelow TaylorSeries.mul truncate at *
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,zero_add,List.filter_map]
  exact h.map _

#print axioms minZero_perm
#print axioms PermBelow.mul_positive_tail
#print axioms PermBelow.shift
#print axioms PermBelow.base

end Hilbert16.ExponentialMonomial.TaylorSeries
