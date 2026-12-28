import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.ReplayAtoms
import Hilbert16.EliminationCharts.SegmentTaylor
/-!
# Independent derivatives of reverse Taylor formulas

Coordinate derivatives commute as actual local functions. Differentiating
the finite weights shifts their degree by one, retaining the cancellation
needed for differentiated reverse Taylor estimates.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {D : ℕ} {f : Space D → ℝ} {x : Space D}

/-- The actual two coordinate derivatives commute at an analytic point.
Source: `05-elimination.tex:270–282,307–312`. -/
theorem ambientJet_swap (hf : AnalyticAt ℝ f x) (i j : Fin D) :
    ambientJet [i, j] f x = ambientJet [j, i] f x := by
  change fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x (Pi.single i 1) =
    fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x (Pi.single j 1)
  have heval (a b : Space D) :
      fderiv ℝ (fun y => fderiv ℝ f y b) x a = fderiv ℝ (fderiv ℝ f) x a b := by
    rw [fderiv_clm_apply hf.fderiv.differentiableAt (differentiableAt_const b)]
    simp
  rw [heval, heval]
  exact hf.contDiffAt.isSymmSndFDerivAt_of_omega _ _

/-- Appending words is composition of the same ambient differentiation
operators, without any chart substitution. -/
theorem ambientJet_append (word tail : List (Fin D)) :
    ambientJet (word ++ tail) f = ambientJet word (ambientJet tail f) := by
  induction word with
  | nil => rfl
  | cons i word ih => simp only [List.cons_append, ambientJet, ih]

/-- A permutation of the finite coordinate word preserves its actual
value at every analytic point. -/
theorem ambientJet_perm (hf : AnalyticAt ℝ f x) {word tail : List (Fin D)}
    (h : word.Perm tail) : ambientJet word f x = ambientJet tail f x := by
  induction h generalizing x with
  | nil => rfl
  | @cons i word tail h ih =>
    have heq : ambientJet word f =ᶠ[𝓝 x] ambientJet tail f := by
      filter_upwards [hf.eventually_analyticAt] with y hy
      exact ih hy
    change fderiv ℝ (ambientJet word f) x (Pi.single i 1) =
      fderiv ℝ (ambientJet tail f) x (Pi.single i 1)
    rw [heq.fderiv_eq]
  | swap i j word => exact ambientJet_swap (analyticAt_ambientJet hf word) _ _
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ hf).trans (ih₂ hf)

/-- An independent derivative can be moved through the repeated transverse
word before the finite Taylor formula is formed. -/
theorem ambientJet_replicate_coordinate (hf : AnalyticAt ℝ f x)
    (slot i : Fin D) (j : ℕ) :
    ambientJet (i :: List.replicate j slot) f x =
      ambientJet (List.replicate j slot) (ambientJet [i] f) x := by
  rw [← ambientJet_append]
  have hperm : ([i] ++ List.replicate j slot).Perm (List.replicate j slot ++ [i]) :=
    List.perm_append_comm
  exact ambientJet_perm hf hperm

/-- The scalar weight in the explicit finite reverse Taylor formula. -/
def reverseTaylorWeight (slot : Fin D) (j : ℕ) (x : Space D) : ℝ :=
  (-x slot) ^ j / (Nat.factorial j : ℝ)

/-- The finite weights are polynomial functions of the independent slot. -/
theorem analyticAt_reverseTaylorWeight (slot : Fin D) (j : ℕ) (x : Space D) :
    AnalyticAt ℝ (reverseTaylorWeight slot j) x := by
  have hp : AnalyticAt ℝ (fun y : Space D => y slot) x :=
    (ContinuousLinearMap.proj slot : Space D →L[ℝ] ℝ).analyticAt x
  convert! (hp.neg.pow j).mul (analyticAt_const (v := (Nat.factorial j : ℝ)⁻¹)) using 1

/-- The zeroth weight is constant in every coordinate. -/
theorem ambientJet_reverseTaylorWeight_zero (slot i : Fin D) (x : Space D) :
    ambientJet [i] (reverseTaylorWeight slot 0) x = 0 := by
  have heq : reverseTaylorWeight slot 0 = (fun _ : Space D => (1 : ℝ)) := by
    funext y
    simp [reverseTaylorWeight]
  rw [heq]
  simp [ambientJet]

/-- Differentiation shifts a positive-degree weight down by one. The
Kronecker factor records the actual independent coordinate being varied.
Source: `05-elimination.tex:270–282,307–312`. -/
theorem ambientJet_reverseTaylorWeight_succ (slot i : Fin D) (j : ℕ) (x : Space D) :
    ambientJet [i] (reverseTaylorWeight slot (j + 1)) x =
      -(if i = slot then (1 : ℝ) else 0) * reverseTaylorWeight slot j x := by
  have hproj : HasFDerivAt (fun y : Space D => y slot)
      (ContinuousLinearMap.proj slot : Space D →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj slot : Space D →L[ℝ] ℝ).hasFDerivAt
  have h := (hproj.neg.pow (j + 1)).mul_const ((Nat.factorial (j + 1) : ℝ)⁻¹)
  simp only [Pi.neg_apply] at h
  change fderiv ℝ (fun y : Space D => (-y slot) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) x
    (Pi.single i 1) = _
  simp only [div_eq_mul_inv]
  rw [h.fderiv]
  simp only [smul_apply, neg_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  by_cases hi : i = slot
  · subst hi
    simp only [Pi.single_eq_same, ite_true, reverseTaylorWeight, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfact : (Nat.factorial j : ℝ) ≠ 0 := by positivity
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · simp [hi, Ne.symm hi]

/-- The same finite reverse Taylor formula is analytic near an analytic
input, with all derivatives taken in the original ambient variables. -/
theorem analyticAt_reverseTaylor (hf : AnalyticAt ℝ f x) (slot : Fin D) (J : ℕ) :
    AnalyticAt ℝ (reverseTaylor slot J f) x := by
  exact (Finset.range J).analyticAt_fun_sum (fun j _ =>
    (analyticAt_reverseTaylorWeight slot j x).mul (analyticAt_ambientJet hf _))

/-- An actual independent derivative of the finite reverse Taylor formula
is the corrected derivative minus its one-degree shifted transverse term.
This identity retains the cancellation before numerical bounds are applied.
Source: `05-elimination.tex:270–282,307–312`. -/
theorem ambientJet_reverseTaylor (hf : AnalyticAt ℝ f x) (slot i : Fin D) (n : ℕ) :
    ambientJet [i] (reverseTaylor slot (n + 1) f) x =
      reverseTaylor slot (n + 1) (ambientJet [i] f) x -
        (if i = slot then (1 : ℝ) else 0) * reverseTaylor slot n (ambientJet [slot] f) x := by
  let δ : ℝ := if i = slot then 1 else 0
  have hprod (j : ℕ) :
      ambientJet [i] (fun y => reverseTaylorWeight slot j y *
        ambientJet (List.replicate j slot) f y) x =
      ambientJet [i] (reverseTaylorWeight slot j) x *
          ambientJet (List.replicate j slot) f x +
        reverseTaylorWeight slot j x * ambientJet (i :: List.replicate j slot) f x := by
    simp only [ambientJet]
    rw [fderiv_fun_mul (analyticAt_reverseTaylorWeight slot j x).differentiableAt
      (analyticAt_ambientJet hf _).differentiableAt]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hsum : ambientJet [i] (reverseTaylor slot (n + 1) f) x =
      ∑ j ∈ Finset.range (n + 1),
        (ambientJet [i] (reverseTaylorWeight slot j) x *
            ambientJet (List.replicate j slot) f x +
          reverseTaylorWeight slot j x * ambientJet (i :: List.replicate j slot) f x) := by
    change fderiv ℝ (fun y => ∑ j ∈ Finset.range (n + 1),
      reverseTaylorWeight slot j y * ambientJet (List.replicate j slot) f y) x (Pi.single i 1) = _
    have hterm (j : ℕ) : DifferentiableAt ℝ (fun y : Space D =>
        reverseTaylorWeight slot j y * ambientJet (List.replicate j slot) f y) x :=
      ((analyticAt_reverseTaylorWeight slot j x).mul
        (analyticAt_ambientJet hf (List.replicate j slot))).differentiableAt
    rw [fderiv_fun_sum (u := Finset.range (n + 1))
      (A := fun j y => reverseTaylorWeight slot j y * ambientJet (List.replicate j slot) f y)
      (fun j _ => hterm j)]
    simp only [sum_apply]
    exact Finset.sum_congr rfl (fun j _ => hprod j)
  have hweight : (∑ j ∈ Finset.range (n + 1),
      ambientJet [i] (reverseTaylorWeight slot j) x * ambientJet (List.replicate j slot) f x) =
        -δ * reverseTaylor slot n (ambientJet [slot] f) x := by
    rw [Finset.sum_range_succ']
    simp only [ambientJet_reverseTaylorWeight_zero, zero_mul, add_zero]
    change (∑ j ∈ Finset.range n,
      ambientJet [i] (reverseTaylorWeight slot (j + 1)) x *
        ambientJet (List.replicate (j + 1) slot) f x) =
      -δ * ∑ j ∈ Finset.range n, reverseTaylorWeight slot j x *
        ambientJet (List.replicate j slot) (ambientJet [slot] f) x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [ambientJet_reverseTaylorWeight_succ]
    have heq : ambientJet (List.replicate (j + 1) slot) f x =
        ambientJet (List.replicate j slot) (ambientJet [slot] f) x := by
      rw [List.replicate_succ]
      exact ambientJet_replicate_coordinate hf slot slot j
    rw [heq]
    dsimp [δ]
    ring
  have hmain : (∑ j ∈ Finset.range (n + 1),
      reverseTaylorWeight slot j x * ambientJet (i :: List.replicate j slot) f x) =
        reverseTaylor slot (n + 1) (ambientJet [i] f) x := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [ambientJet_replicate_coordinate hf slot i j]
    rfl
  rw [hsum, Finset.sum_add_distrib, hweight, hmain]
  dsimp [δ]
  ring

#print axioms ambientJet_swap
#print axioms ambientJet_append
#print axioms ambientJet_perm
#print axioms ambientJet_replicate_coordinate
#print axioms analyticAt_reverseTaylorWeight
#print axioms ambientJet_reverseTaylorWeight_zero
#print axioms ambientJet_reverseTaylorWeight_succ
#print axioms analyticAt_reverseTaylor
#print axioms ambientJet_reverseTaylor

end Hilbert16.EliminationCharts
