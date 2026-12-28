import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixRing
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixStep
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The finite Taylor calculation on a prescribed earlier prefix

Each inverse is the adjugate times the reciprocal of the determinant.
The finite collision polynomial uses only these inverses and jets of
slices at the current node. All its factors share the earlier
requirements of the coefficient calculation.
Source: `04-calculus.tex:1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m q s : ℕ} {R : Type*} [CommRing R] {ι : Type*}
  {H : ℕ → Filter ι} {D : ι → Subring R} {X Y : CoefficientArray m R} {ρ : ArrayRules m q R}
  {v : R}

theorem ArrayRules.step_of_slices (ρ : ArrayRules m q R) (j : Fin m)
    (T : Subring (CoefficientArray m R))
    (scalar : ∀ c, ρ.const c ∈ T)
    (deriv : ∀ l A, A ∈ T → ρ.D l A ∈ T)
    (equation : ∀ a r, headSlice j a (ρ.equation r) ∈ T)
    (inverse : ∀ r l, ρ.inverse j r l ∈ T)
    (input : ∀ a, headSlice j a X ∈ T) (a : ℝ) :
    ρ.step j a X ∈ T := by
  have jet (w : List (Fin q)) (A : CoefficientArray m R) (h : A ∈ T) : ρ.jet w A ∈ T := by
    induction w with
    | nil => exact h
    | cons l w ih => exact deriv l _ ih
  have atom (t : OwningTaylorAtom q) : ρ.atom j t ∈ T := by
    cases t with
    | inverse r l => exact inverse r l
    | tensor a h color r =>
      by_cases z : a = 0 ∧ h = 0
      · rw [ρ.atom_constant j z]
        exact T.zero_mem
      · rw [ρ.atom_tensor j z]
        exact T.mul_mem (scalar _) (jet _ _ (equation _ _))
  have correction (g : ℝ) (r : Fin q) : ρ.correction j g r ∈ T := by
    unfold ArrayRules.correction
    exact (pair_eval (T.prod T) (s := (CoefficientArray.constantHom m R).comp ρ.scalar)
      (s' := (CoefficientArray.constantHom m R).comp ρ.scalar) (f := ρ.atom j) (f' := ρ.atom j)
      (fun c => ⟨scalar c, scalar c⟩) (fun t => ⟨atom t, atom t⟩)
      (owningCoefficientPolynomial (ρ.seeds j) (owningExponent g) r)).1
  unfold ArrayRules.step ArrayRules.collision ScaleRing.collisionWeight
  exact T.sum_mem fun _ _ => T.sum_mem fun _ _ =>
    T.mul_mem (T.mul_mem (scalar _) (jet _ _ (input _))) (T.prod_mem fun _ _ => correction _ _)

structure PrefixInputs (ρ : ArrayRules m q R) (v : R) (s : ℕ) (H : ℕ → Filter ι)
    (D : ι → Subring R) : Prop where
  scalar : ∀ c i, ρ.scalar c ∈ D i
  deriv : ∀ r i x, x ∈ D i → ρ.deriv r x ∈ D i
  symbol : ∀ j : Fin m, s ≤ j.val → ∀ r, PrefixAt s H D (ρ.symbol j r)
  first : ∀ j r, ρ.symbol j r ∈ supportSubring R (firstExponents j)
  equation : ∀ r, PrefixAt s H D (ρ.equation r)
  leading : CommonInput H D v

theorem PrefixInputs.step (input : PrefixInputs ρ v s H D)
    {j : Fin m} (level : j.val = s) (h : PrefixAt s H D X) (a : ℝ) :
    (ρ.solve v).step j a X ∈ tailRing m s H D := by
  let T := tailRing m s H D
  have deriv (l : Fin q) (Y : CoefficientArray m R) (hy : Y ∈ T) : ρ.D l Y ∈ T :=
    tailRing_D input.scalar input.deriv (fun j late r =>
      tailRing_of_first late (input.first j r) (input.symbol j late r)) l hy
  have linear (r l : Fin q) : ρ.linearPart j r l ∈ T :=
    deriv _ _ ((input.equation r).slice level 0)
  refine (ρ.solve v).step_of_slices j T ?_ deriv (fun a r => (input.equation r).slice level a)
    (fun r l => ?_) (h.slice level) a
  · intro c
    exact ⟨constantHom_mem_support _ _, prefixRing_const
      ⟨fun _ => univ, fun _ => univ_mem, fun i _ => input.scalar c i⟩⟩
  · have det := det_mem T linear
    exact T.mul_mem (adjugate_mem T linear r l)
      ⟨arrayReciprocal_support _ _ det.1, prefixRing_reciprocal input.leading det.2⟩

#print axioms ArrayRules.step_of_slices
#print axioms PrefixInputs.step

end Hilbert16.CleanRoom.Series
