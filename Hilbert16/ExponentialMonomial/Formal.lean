import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
/-!
# Leading formal series of a fixed exponential monomial

The displayed monomial is the single exponent `γ` with ordinary coefficient
one. Its unit correction at this stage is the constant series one, whose
support has no negative exponent.
Source: 04-calculus.tex:315–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Classical
open Hilbert16.Blueprint Hilbert16.Retest

variable {m n : ℕ} {b : Space n}

/-- The constant formal unit. Its order-zero coefficient is the ordinary
unit germ, and every other coefficient is zero. -/
def constantUnit (m n : ℕ) (b : Space n) : PairedArray m n b :=
  fun _ => 1

theorem constantUnit_coeff_zero (sign : Bool) :
    ((constantUnit m n b) sign).coeff 0 = 1 := by
  simp [constantUnit]

theorem constantUnit_positive : (constantUnit m n b).IsPositive := by
  intro sign ν hν
  have hne : ν ≠ 0 := ne_of_lt hν
  simp [constantUnit, CoefficientArray.coeff_one, hne]

/-- Both lateral arrays are the single monomial of exponent `γ`. -/
def leadingArray (γ : Space m) : PairedArray m n b :=
  fun _ => CoefficientArray.single (exponentOfCoordinates m γ) 1

theorem leadingArray_coeff (γ : Space m) (sign : Bool) (ν : FlagExponent m) :
    ((leadingArray (b := b) γ) sign).coeff ν =
      if ν = exponentOfCoordinates m γ then (1 : ComplexOrdinaryGerm b) else 0 := by
  simp [leadingArray, CoefficientArray.coeff_single]

theorem leadingArray_formal (γ : Space m) (sign : Bool) :
    ((leadingArray (b := b) γ) sign).toHahnSeries =
      HahnSeries.single (exponentOfCoordinates m γ) (1 : ComplexOrdinaryGerm b) *
        ((constantUnit m n b) sign).toHahnSeries := by
  simp [leadingArray, constantUnit, CoefficientArray.toHahnSeries_single,
    CoefficientArray.toHahnSeries_one, mul_one]

/-- A coordinate belongs to the displayed monomial when it reproduces `γ`. -/
def onExponentPath (γ : Space m) (j : Fin m) (α : Space j.val) : Prop :=
  ∀ i : Fin j.val, α i = γ ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩

theorem onExponentPath_takePrefix (γ : Space m) (j : Fin m) :
    onExponentPath γ j (PacketLabel.takePrefix γ j) := by
  intro i
  rfl

/-- Successive children are the single coordinate of `γ` along its prefix
and empty off that prefix. -/
def leadingChildren (γ : Space m) : Bool → (j : Fin m) → Space j.val → Set ℝ :=
  fun _ j α => if onExponentPath γ j α then {γ j} else ∅

theorem leadingChildren_onPath (γ : Space m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (h : onExponentPath γ j α) :
    leadingChildren γ sign j α = {γ j} := by
  simp [leadingChildren, h]

theorem leadingChildren_offPath (γ : Space m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (h : ¬ onExponentPath γ j α) :
    leadingChildren γ sign j α = ∅ := by
  simp [leadingChildren, h]

theorem leadingChildren_left_finite (γ : Space m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (M : ℝ) :
    (leadingChildren γ sign j α ∩ Set.Iic M).Finite := by
  classical
  by_cases h : onExponentPath γ j α
  · simp only [leadingChildren_onPath γ sign j α h]
    exact (Set.finite_singleton (γ j)).subset Set.inter_subset_left
  · simp only [leadingChildren_offPath γ sign j α h, Set.empty_inter]
    exact Set.finite_empty

/-- The leaf coefficient is one exactly at `γ`. -/
def leadingTree (γ : Space m) : PacketTree m n b where
  children := leadingChildren γ
  children_left_finite := leadingChildren_left_finite γ
  array := leadingArray (b := b) γ
  absent_leaf := by
    classical
    intro sign ν j hnot
    have hν : ν ≠ γ := by
      intro h
      apply hnot
      rw [h, leadingChildren_onPath γ sign j (PacketLabel.takePrefix γ j)
        (onExponentPath_takePrefix γ j)]
      exact Set.mem_singleton _
    have hcoord : exponentOfCoordinates m ν ≠ exponentOfCoordinates m γ :=
      fun h => hν ((exponentCoordinateEquiv m).injective h)
    simp [leadingArray, CoefficientArray.coeff_single, hcoord]

end Hilbert16.ExponentialMonomial
