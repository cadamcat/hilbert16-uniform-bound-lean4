import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.ComposedSquare
/-! # The split of the moving coordinates along a bijection of coordinates

A bijection of the independent coordinates of one chart with the coordinates
of another, which carries the free block into the free block, splits the
moving coordinates into those which go to ordinary coordinates and those which
go to free coordinates. With an exogenous block appended on both sides, the
exogenous coordinates go with the ordinary ones: reading and placing keep them,
and the kept block is that of the moving coordinates which go to free ones.
Source: `05-elimination.tex:84–98,495–526,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap

namespace CoordinateSplit

variable {a b n k e : ℕ} (Q : Fin (a + b) ≃ Fin (n + k))

/-- A moving coordinate which goes to an ordinary coordinate. -/
def Row (i : Fin a) : Prop := (Q (Fin.castAdd b i)).val < n

instance (i : Fin a) : Decidable (Row Q i) := Nat.decLt _ _

variable {Q}

theorem row_lt (free : ∀ j : Fin b, n ≤ (Q (Fin.natAdd a j)).val) (i₀ : Fin n) :
    (Q.symm (Fin.castAdd k i₀)).val < a := by
  by_contra h
  push_neg at h
  have hlt := (Q.symm (Fin.castAdd k i₀)).isLt
  have eq : Q.symm (Fin.castAdd k i₀) = Fin.natAdd a ⟨(Q.symm (Fin.castAdd k i₀)).val - a, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_natAdd]; omega)
  have big := free ⟨(Q.symm (Fin.castAdd k i₀)).val - a, by omega⟩
  rw [← eq, Equiv.apply_symm_apply] at big
  simp only [Fin.val_castAdd] at big
  omega

/-- The moving coordinate which goes to a given ordinary coordinate. -/
def rowAt (free : ∀ j : Fin b, n ≤ (Q (Fin.natAdd a j)).val) (i₀ : Fin n) : Fin a :=
  ⟨(Q.symm (Fin.castAdd k i₀)).val, row_lt free i₀⟩

theorem perm_rowAt (free : ∀ j : Fin b, n ≤ (Q (Fin.natAdd a j)).val) (i₀ : Fin n) :
    Q (Fin.castAdd b (rowAt free i₀)) = Fin.castAdd k i₀ := by
  have eq : Fin.castAdd b (rowAt free i₀) = Q.symm (Fin.castAdd k i₀) := Fin.ext rfl
  rw [eq, Equiv.apply_symm_apply]

theorem row_rowAt (free : ∀ j : Fin b, n ≤ (Q (Fin.natAdd a j)).val) (i₀ : Fin n) :
    Row Q (rowAt free i₀) := by
  unfold Row
  rw [perm_rowAt free i₀]
  exact i₀.isLt

theorem rowAt_row (free : ∀ j : Fin b, n ≤ (Q (Fin.natAdd a j)).val) (i : Fin a) (h : Row Q i) :
    rowAt free ⟨(Q (Fin.castAdd b i)).val, h⟩ = i := by
  apply Fin.ext
  change (Q.symm ⟨(Q (Fin.castAdd b i)).val, _⟩).val = i.val
  have eq : (⟨(Q (Fin.castAdd b i)).val, by omega⟩ : Fin (n + k)) = Q (Fin.castAdd b i) := Fin.ext rfl
  rw [eq, Equiv.symm_apply_apply]
  rfl

variable (Q e)

/-- Read the ordinary coordinates and the exogenous block. -/
def read (free : ∀ j : Fin b, n ≤ (Q (Fin.natAdd a j)).val) : Space (a+e) →L[ℝ] Space (n+e) :=
  coordinateSelector (𝕜 := ℝ) (Fin.addCases (fun i₀ => Fin.castAdd e (rowAt free i₀)) (fun ξ => Fin.natAdd a ξ))

/-- Place the ordinary coordinates and the exogenous block. -/
def place : Space (n+e) →L[ℝ] Space (a+e) :=
  ContinuousLinearMap.pi fun j =>
    Fin.addCases (motive := fun _ => Space (n+e) →L[ℝ] ℝ)
      (fun i => if h : Row Q i then ContinuousLinearMap.proj (Fin.castAdd e ⟨(Q (Fin.castAdd b i)).val, h⟩) else 0)
      (fun ξ => ContinuousLinearMap.proj (Fin.natAdd n ξ)) j

/-- Keep the moving coordinates which go to free coordinates. -/
def keep : Space (a+e) →L[ℝ] Space (a+e) :=
  ContinuousLinearMap.pi fun j =>
    Fin.addCases (motive := fun _ => Space (a+e) →L[ℝ] ℝ)
      (fun i => if Row Q i then 0 else ContinuousLinearMap.proj (Fin.castAdd e i))
      (fun _ => 0) j

variable {Q e} {free : ∀ j : Fin b, n ≤ (Q (Fin.natAdd a j)).val}

theorem read_left (v : Space (a+e)) (i₀ : Fin n) :
    read e Q free v (Fin.castAdd e i₀) = v (Fin.castAdd e (rowAt free i₀)) := by
  simp [read, coordinateSelector]

theorem read_right (v : Space (a+e)) (ξ : Fin e) : read e Q free v (Fin.natAdd n ξ) = v (Fin.natAdd a ξ) := by
  simp [read, coordinateSelector]

theorem place_left (u : Space (n+e)) (i : Fin a) :
    place e Q u (Fin.castAdd e i) =
      if h : Row Q i then u (Fin.castAdd e ⟨(Q (Fin.castAdd b i)).val, h⟩) else 0 := by
  unfold place
  by_cases h : Row Q i <;> simp [h]

theorem place_right (u : Space (n+e)) (ξ : Fin e) : place e Q u (Fin.natAdd a ξ) = u (Fin.natAdd n ξ) := by
  simp [place]

theorem keep_left (v : Space (a+e)) (i : Fin a) :
    keep e Q v (Fin.castAdd e i) = if Row Q i then 0 else v (Fin.castAdd e i) := by
  unfold keep
  by_cases h : Row Q i <;> simp [h]

theorem keep_right (v : Space (a+e)) (ξ : Fin e) : keep e Q v (Fin.natAdd a ξ) = 0 := by
  simp [keep]

theorem read_place (u : Space (n+e)) : read e Q free (place e Q u) = u := by
  funext j
  induction j using Fin.addCases with
  | left i₀ =>
    rw [read_left, place_left, dif_pos (row_rowAt free i₀)]
    congr 1
    apply Fin.ext
    change (Q (Fin.castAdd b (rowAt free i₀))).val = i₀.val
    rw [perm_rowAt]
    rfl
  | right ξ => rw [read_right, place_right]

theorem read_keep (v : Space (a+e)) : read e Q free (keep e Q v) = 0 := by
  funext j
  induction j using Fin.addCases with
  | left i₀ =>
    rw [read_left, keep_left, if_pos (row_rowAt free i₀)]
    rfl
  | right ξ =>
    rw [read_right, keep_right]
    rfl

theorem keep_place (u : Space (n+e)) : keep e Q (place e Q u) = 0 := by
  funext j
  induction j using Fin.addCases with
  | left i =>
    rw [keep_left, place_left]
    by_cases h : Row Q i
    · rw [if_pos h]
      rfl
    · rw [if_neg h, dif_neg h]
      rfl
  | right ξ =>
    rw [keep_right]
    rfl

theorem keep_keep (v : Space (a+e)) : keep e Q (keep e Q v) = keep e Q v := by
  funext j
  induction j using Fin.addCases with
  | left i => by_cases h : Row Q i <;> simp [keep_left, h]
  | right ξ => rw [keep_right, keep_right]

theorem split (v : Space (a+e)) : place e Q (read e Q free v) + keep e Q v = v := by
  funext j
  induction j using Fin.addCases with
  | left i =>
    rw [Pi.add_apply, place_left, keep_left]
    by_cases h : Row Q i
    · rw [dif_pos h, if_pos h, add_zero, read_left, rowAt_row free i h]
    · rw [dif_neg h, if_neg h, zero_add]
  | right ξ => rw [Pi.add_apply, place_right, keep_right, read_right, add_zero]

private theorem selector_norm_le'' {c d : ℕ} (f : Fin d → Fin c) :
    ‖coordinateSelector (𝕜 := ℝ) f‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro j
  exact norm_le_pi_norm x (f j)

variable (Q e free)

theorem read_norm : ‖read e Q free‖ ≤ 1 := selector_norm_le'' _

theorem place_norm : ‖place e Q‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg u)]
  intro j
  induction j using Fin.addCases with
  | left i =>
    rw [place_left]
    by_cases h : Row Q i
    · rw [dif_pos h]
      exact norm_le_pi_norm u _
    · rw [dif_neg h, norm_zero]
      exact norm_nonneg u
  | right ξ =>
    rw [place_right]
    exact norm_le_pi_norm u _

theorem keep_norm : ‖keep e Q‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro j
  induction j using Fin.addCases with
  | left i =>
    rw [keep_left]
    by_cases h : Row Q i
    · rw [if_pos h, norm_zero]
      exact norm_nonneg v
    · rw [if_neg h]
      exact norm_le_pi_norm v _
  | right ξ =>
    rw [keep_right, norm_zero]
    exact norm_nonneg v

end CoordinateSplit

#print axioms CoordinateSplit.read_place
#print axioms CoordinateSplit.read_keep
#print axioms CoordinateSplit.keep_place
#print axioms CoordinateSplit.keep_keep
#print axioms CoordinateSplit.split
#print axioms CoordinateSplit.read_norm
#print axioms CoordinateSplit.place_norm
#print axioms CoordinateSplit.keep_norm

end Hilbert16.CleanRoom
