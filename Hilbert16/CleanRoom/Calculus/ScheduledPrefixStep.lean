import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.RawRules
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixRing
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The coefficient operations below a fixed prefix

An earlier Euler derivative of a remaining array is zero. Only
symbols of the current and later bands enter its derivatives.
The input to each Taylor collision and each inverse is sliced at
the current node before differentiating.
Source: `04-calculus.tex:245–306,356–402,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m q s : ℕ} {R : Type*} [CommRing R] {ι : Type*}
  {H : ℕ → Filter ι} {D : ι → Subring R} {X Y : CoefficientArray m R} {ρ : ArrayRules m q R}

/-- The array is about to be sliced at depth `s`. Only exponents
without an earlier coordinate can contribute to this step. -/
def PrefixAt (s : ℕ) (H : ℕ → Filter ι) (D : ι → Subring R) (X : CoefficientArray m R) : Prop :=
  ∃ E : ℕ → FlagExponent m → Set ι, (∀ p γ, E p γ ∈ H p) ∧
    ∀ ν, cut s ν = 0 → ∀ i, (∀ p, i ∈ E p (cut p ν)) → X.coeff ν ∈ D i

def afterPrefix (m s : ℕ) : AddSubmonoid (FlagExponent m) where
  carrier := {ν | cut s ν = 0}
  zero_mem' := cut_zero s
  add_mem' {ν μ} x y := by
    change cut s (ν + μ) = 0
    rw [cut_add, show cut s ν = 0 from x, show cut s μ = 0 from y, add_zero]

theorem cut_zero_earlier {ν : FlagExponent m} {p : ℕ} (h : cut p ν = 0) (early : s ≤ p) :
    cut s ν = 0 := by
  refine coordinates_ext fun i => ?_
  rw [cut_coordinates, coordinates_zero]
  split_ifs with hi
  · have eq := congrArg (fun x => exponentCoordinates m x i) h
    simpa only [cut_coordinates, if_pos (hi.trans_le early), coordinates_zero] using eq
  · rfl

def tailRing (m s : ℕ) (H : ℕ → Filter ι) (D : ι → Subring R) : Subring (CoefficientArray m R) :=
  supportSubring R (afterPrefix m s) ⊓ prefixRing m H D

theorem PrefixAt.slice {j : Fin m} (level : j.val = s) (h : PrefixAt s H D X) (a : ℝ) :
    headSlice j a X ∈ tailRing m s H D := by
  classical
  subst s
  obtain ⟨E, hE, x⟩ := h
  constructor
  · intro ν nz
    rw [headSlice_apply] at nz
    split_ifs at nz with h
    · exact cut_zero_earlier h (Nat.le_succ _)
    · exact (nz rfl).elim
  · refine ⟨fun p γ => E p (γ + cut p (unit j a)), fun p _ => hE p _, fun ν i all => ?_⟩
    rw [headSlice_apply]
    split_ifs with held
    · apply x
      · rw [cut_add, cut_zero_earlier held (Nat.le_succ _), cut_unit_ge le_rfl, zero_add]
      · intro p
        rw [cut_add]
        exact all p
    · exact (D i).zero_mem

theorem tailRing_of_first {j : Fin m} (late : s ≤ j.val) (support : X ∈ supportSubring R (firstExponents j))
    (h : PrefixAt s H D X) : X ∈ tailRing m s H D := by
  have after : ∀ ν, X.coeff ν ≠ 0 → cut s ν = 0 :=
    fun ν nz => cut_zero_earlier (support ν nz).1 late
  obtain ⟨E, hE, x⟩ := h
  refine ⟨after, E, hE, fun ν i all => ?_⟩
  by_cases zero : X.coeff ν = 0
  · rw [zero]
    exact (D i).zero_mem
  · exact x ν (after ν zero) i all

theorem tailRing_D (scalar : ∀ c i, ρ.scalar c ∈ D i)
    (deriv : ∀ r i x, x ∈ D i → ρ.deriv r x ∈ D i)
    (symbol : ∀ j : Fin m, s ≤ j.val → ∀ r, ρ.symbol j r ∈ tailRing m s H D)
    (l : Fin q) (h : X ∈ tailRing m s H D) : ρ.D l X ∈ tailRing m s H D := by
  classical
  obtain ⟨support, E, hE, x⟩ := h
  refine (tailRing m s H D).add_mem ⟨?_, E, hE, fun ν i all => deriv l i _ (x ν i all)⟩
    ((tailRing m s H D).sum_mem fun j _ => ?_)
  · intro ν nz
    refine support ν (fun z => nz ?_)
    change ρ.deriv l (X.coeff ν) = 0
    rw [z, ρ.deriv_zero]
  · by_cases late : s ≤ j.val
    · exact (tailRing m s H D).mul_mem
        ⟨weight_support _ _ _ support, E, hE, fun ν i all => (D i).mul_mem (scalar _ i) (x ν i all)⟩
        (symbol j late l)
    · have zero : weightArray ρ.scalar j X = 0 := by
        refine CoefficientArray.ext (funext fun ν => ?_)
        change ρ.scalar (exponentCoordinates m ν j) * X.coeff ν = 0
        by_cases nz : X.coeff ν = 0
        · rw [nz, mul_zero]
        · have atJ := congrArg (fun μ => exponentCoordinates m μ j) (show cut s ν = 0 from support ν nz)
          rw [cut_coordinates, if_pos (lt_of_not_ge late), coordinates_zero] at atJ
          rw [atJ, Complex.ofReal_zero, map_zero, zero_mul]
      rw [zero, zero_mul]
      exact (tailRing m s H D).zero_mem

#print axioms PrefixAt.slice
#print axioms tailRing_D

end Hilbert16.CleanRoom.Series
