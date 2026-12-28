import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestMonomialDead
import Hilbert16.CleanRoom.Tools.RetestTaylorPruneAlgebra
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveSeedOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PowerBoundaryAlgebra
import Hilbert16.ExponentialMonomial.Pending.TaylorDegreeGap
import Hilbert16.ExponentialMonomial.Pending.TaylorPositiveMinExponent
import Hilbert16.ExponentialMonomial.Pending.TaylorPowerMinExponentBound
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Finite term equality below separate Taylor cutoffs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial.TaylorSeries
open Classical Hilbert16.Blueprint

variable {m d : ℕ}

/-- The actual lists, with their multiplicities, agree below the given cutoff. -/
def PermBelow (M : ℝ) (X Y : TaylorSeries m d) : Prop :=
  List.Perm (truncate M X) (truncate M Y)

theorem truncate_twice {M N : ℝ} (h : M ≤ N) (X : TaylorSeries m d) :
    truncate M (truncate N X) = truncate M X := by
  unfold truncate
  rw [List.filter_filter]
  congr 1
  funext p
  by_cases hp : p.1 < M
  · simp [hp,lt_of_lt_of_le hp h]
  · simp [hp]

theorem PermBelow.mono {M N : ℝ} {X Y : TaylorSeries m d} (h : PermBelow N X Y) (le : M ≤ N) : PermBelow M X Y := by
  unfold PermBelow at *
  have t := h.filter (fun p => decide (p.1 < M))
  change (truncate M (truncate N X)).Perm (truncate M (truncate N Y)) at t
  rw [truncate_twice le,truncate_twice le] at t
  exact t

theorem perm_mul {X X' Y Y' : TaylorSeries m d} (left : X.Perm X') (right : Y.Perm Y') :
    (mul X Y).Perm (mul X' Y') := by
  unfold mul
  exact left.flatMap (fun x _ => right.map (fun y => (x.1+y.1,x.2.mul y.2)))

private theorem truncate_append (M : ℝ) (X Y : TaylorSeries m d) :
    truncate M (X++Y) = truncate M X ++ truncate M Y := List.filter_append _ _

private theorem truncate_mul_left (M L : ℝ) (X Y : TaylorSeries m d) (hy : LowerBound L Y) :
    truncate M (mul (truncate (M-L) X) Y) = truncate M (mul X Y) := by
  induction X with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.1 < M-L
    · have head : truncate (M-L) (x::xs) = x :: truncate (M-L) xs := by simp [truncate,h]
      rw [head]
      change truncate M ((Y.map (fun y => (x.1+y.1,x.2.mul y.2))) ++ mul (truncate (M-L) xs) Y) =
        truncate M ((Y.map (fun y => (x.1+y.1,x.2.mul y.2))) ++ mul xs Y)
      rw [truncate_append,truncate_append,ih]
    · have empty : truncate M (Y.map (fun y => (x.1+y.1,x.2.mul y.2))) = [] := by
        unfold truncate
        apply List.filter_eq_nil_iff.mpr
        intro z hz
        obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hz
        have bound := hy y hy'
        have notLt : ¬ x.1+y.1 < M := by linarith
        simp [notLt]
      change truncate M (mul (truncate (M-L) (x::xs)) Y) =
        truncate M ((Y.map (fun y => (x.1+y.1,x.2.mul y.2))) ++ mul xs Y)
      have tail : truncate (M-L) (x::xs) = truncate (M-L) xs := by simp [truncate,h]
      rw [tail,ih]
      rw [truncate_append,empty,List.nil_append]

private theorem truncate_mul_right (M L : ℝ) (X Y : TaylorSeries m d) (hx : LowerBound L X) :
    truncate M (mul X (truncate (M-L) Y)) = truncate M (mul X Y) := by
  induction X with
  | nil => rfl
  | cons x xs ih =>
    have bound := hx x (List.mem_cons_self ..)
    have one : truncate M ((truncate (M-L) Y).map (fun y => (x.1+y.1,x.2.mul y.2))) =
        truncate M (Y.map (fun y => (x.1+y.1,x.2.mul y.2))) := by
      unfold truncate
      rw [List.filter_map,List.filter_map,List.filter_filter]
      congr 1
      apply List.filter_congr
      intro y _
      by_cases h : x.1+y.1 < M
      · have hy : y.1 < M-L := by linarith
        simp [h,hy]
      · simp [h]
    have old : LowerBound L xs := fun p hp => hx p (List.mem_cons_of_mem _ hp)
    change truncate M (((truncate (M-L) Y).map (fun y => (x.1+y.1,x.2.mul y.2))) ++ mul xs (truncate (M-L) Y)) =
      truncate M ((Y.map (fun y => (x.1+y.1,x.2.mul y.2))) ++ mul xs Y)
    rw [truncate_append,truncate_append,one,ih old]

/-- Negative input exponents are admitted by extending each input
cutoff by the lower bound of the other actual list. -/
theorem PermBelow.mul {M Lx Ly : ℝ} {X X' Y Y' : TaylorSeries m d}
    (hx : LowerBound Lx X) (hx' : LowerBound Lx X') (hy : LowerBound Ly Y) (hy' : LowerBound Ly Y')
    (left : PermBelow (M-Ly) X X') (right : PermBelow (M-Lx) Y Y') : PermBelow M (mul X Y) (mul X' Y') := by
  unfold PermBelow at *
  rw [← truncate_mul_left M Ly X Y hy,← truncate_mul_left M Ly X' Y' hy',
    ← truncate_mul_right M Lx (truncate (M-Ly) X) Y (lowerBound_truncate hx),
    ← truncate_mul_right M Lx (truncate (M-Ly) X') Y' (lowerBound_truncate hx')]
  exact (perm_mul left right).filter _

theorem PermBelow.mulTrunc {M M₀ M₁ : ℝ} {X X' Y Y' : TaylorSeries m d}
    (old : M ≤ M₀) (new : M ≤ M₁) (hx : LowerBound 0 X) (hx' : LowerBound 0 X')
    (hy : LowerBound 0 Y) (hy' : LowerBound 0 Y') (left : PermBelow M X X')
    (right : PermBelow M Y Y') : PermBelow M (mulTrunc M₀ X Y) (mulTrunc M₁ X' Y') := by
  unfold PermBelow TaylorSeries.mulTrunc
  rw [truncate_twice old,truncate_twice new]
  exact PermBelow.mul hx hx' hy hy' (by simpa only [sub_zero] using left) (by simpa only [sub_zero] using right)

theorem PermBelow.powTrunc {M M₀ M₁ : ℝ} {X X' : TaylorSeries m d}
    (old : M ≤ M₀) (new : M ≤ M₁) (hx : LowerBound 0 X) (hx' : LowerBound 0 X')
    (same : PermBelow M X X') (j : ℕ) : PermBelow M (powTrunc M₀ X j) (powTrunc M₁ X' j) := by
  induction j with
  | zero => exact List.Perm.refl _
  | succ j ih =>
    rw [TaylorSeries.powTrunc,TaylorSeries.powTrunc]
    exact PermBelow.mulTrunc old new
      (by simpa using lowerBound_powTrunc (M := M₀) hx j)
      (by simpa using lowerBound_powTrunc (M := M₁) hx' j) hx hx' ih same

/-- Once a Taylor degree exceeds the chosen cutoff, the actual
truncated power list is empty, with no possible coefficient cancellation. -/
theorem powTrunc_nil_of_degree (M : ℝ) (X : TaylorSeries m d) (positive : Positive X)
    (j : ℕ) (large : taylorDegree M X ≤ j) : powTrunc M X (j+1) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  have low := powTrunc_minExponent_lowerBound M X (j+1) a ha
  have gap := cutoff_lt_degree_minExponent M X positive
  have pos := minExponent_pos X positive
  have degree : (taylorDegree M X : ℝ) ≤ (j+1 : ℕ) := by exact_mod_cast (by omega : taylorDegree M X ≤ j+1)
  have below := (List.mem_filter.mp (show a ∈ truncate M (mul (powTrunc M X j) X) from ha)).2
  simp only [decide_eq_true_eq] at below
  exact (not_lt_of_ge ((gap.le.trans (mul_le_mul_of_nonneg_right degree pos.le)).trans low)) below

/-- Padding the Taylor range after its selected degree leaves the
literal finite list of terms unchanged. -/
theorem expSubOne_pad (M : ℝ) (X : TaylorSeries m d) (positive : Positive X)
    (N : ℕ) (large : taylorDegree M X ≤ N) :
    expSubOne M X = (List.range N).flatMap (fun j => smul ((Nat.factorial (j+1) : ℂ)⁻¹) (powTrunc M X (j+1))) := by
  induction N with
  | zero => unfold taylorDegree at large; omega
  | succ N ih =>
    by_cases h : taylorDegree M X ≤ N
    · rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,powTrunc_nil_of_degree M X positive N h]
      simpa [smul] using ih h
    · have eq : taylorDegree M X = N+1 := by omega
      rw [expSubOne,eq]

theorem truncate_smul (M : ℝ) (c : ℂ) (X : TaylorSeries m d) :
    truncate M (smul c X) = smul c (truncate M X) := by
  unfold truncate smul
  rw [List.filter_map]
  rfl

theorem PermBelow.smul {M : ℝ} {X Y : TaylorSeries m d} (h : PermBelow M X Y) (c : ℂ) :
    PermBelow M (smul c X) (smul c Y) := by
  unfold PermBelow at *
  rw [truncate_smul,truncate_smul]
  exact h.map _

theorem PermBelow.expSubOne {M M₀ M₁ : ℝ} {X Y : TaylorSeries m d}
    (old : M ≤ M₀) (new : M ≤ M₁) (positive : Positive X) (positive' : Positive Y)
    (h : PermBelow M X Y) : PermBelow M (expSubOne M₀ X) (expSubOne M₁ Y) := by
  let N := max (taylorDegree M₀ X) (taylorDegree M₁ Y)
  rw [expSubOne_pad M₀ X positive N (le_max_left ..),expSubOne_pad M₁ Y positive' N (le_max_right ..)]
  unfold PermBelow truncate
  rw [List.filter_flatMap,List.filter_flatMap]
  apply List.Perm.flatMap_left
  intro j hj
  exact ((h.powTrunc old new (fun a ha => (positive a ha).le) (fun a ha => (positive' a ha).le) (j+1)).smul _)

theorem PermBelow.expTrunc {M M₀ M₁ : ℝ} {X Y : TaylorSeries m d}
    (old : M ≤ M₀) (new : M ≤ M₁) (positive : Positive X) (positive' : Positive Y)
    (h : PermBelow M X Y) : PermBelow M (expTrunc M₀ X) (expTrunc M₁ Y) := by
  unfold TaylorSeries.expTrunc PermBelow truncate
  rw [List.filter_append,List.filter_append]
  exact (h.expSubOne old new positive positive').append_left _

/-- Semantic deletion commutes with the finite exponential operation,
even when deleting zero terms changes the first positive exponent and
therefore changes the selected number of Taylor degrees. -/
theorem prune_expSubOne (live : Fin m → Space d → Prop) (M : ℝ) (X : TaylorSeries m d)
    (positive : Positive X) : prune live (expSubOne M X) = expSubOne M (prune live X) := by
  let N := max (taylorDegree M X) (taylorDegree M (prune live X))
  rw [expSubOne_pad M X positive N (le_max_left ..),expSubOne_pad M (prune live X) (prune_positive live positive) N (le_max_right ..)]
  unfold prune at ⊢
  rw [List.filter_flatMap]
  apply congrArg (fun f => (List.range N).flatMap f)
  funext j
  change prune live (smul ((Nat.factorial (j+1) : ℂ)⁻¹) (powTrunc M X (j+1))) =
    smul ((Nat.factorial (j+1) : ℂ)⁻¹) (powTrunc M (prune live X) (j+1))
  rw [prune_smul,prune_powTrunc]
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem prune_expTrunc (live : Fin m → Space d → Prop) (M : ℝ) (X : TaylorSeries m d)
    (positive : Positive X) : prune live (expTrunc M X) = expTrunc M (prune live X) := by
  unfold expTrunc
  rw [prune_append,prune_one,prune_expSubOne live M X positive]

#print axioms PermBelow.mul
#print axioms PermBelow.powTrunc
#print axioms expSubOne_pad
#print axioms PermBelow.expSubOne
#print axioms prune_expSubOne

end Hilbert16.ExponentialMonomial.TaylorSeries
