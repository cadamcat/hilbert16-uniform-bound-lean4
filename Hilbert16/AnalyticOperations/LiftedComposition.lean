import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.AnalyticOperations.Pending.LiftedHolomorphic
import Hilbert16.AnalyticOperations.Pending.LiftedOverlap
import Hilbert16.AnalyticOperations.Pending.LiftedRoom
import Hilbert16.AnalyticOperations.Pending.LiftedSmooth
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
/-!
# Actual lifted analytic composition

The output is a fixed local function atlas on independent coordinates.
Its representatives contain the original inputs and their determination;
pointwise coverage uses the actual analytic argument domain.
Source: `04-calculus.tex:95–109,623–652`.
-/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set

variable {Tag : Type} {d s : ℕ}

/-- Analytic composition of a finite tuple of actual lifted functions. -/
def analyticLifted (g : Fin s → LiftedFunction Tag d) (U : Set (ComplexSpace s))
    (H : ComplexSpace s → ℂ) (hH : AnalyticOnNhd ℂ H U) : LiftedFunction Tag d where
  Representative := AnalyticLiftedRepresentative g
  tag := AnalyticLiftedRepresentative.lift
  domain := fun R => R.room U
  domain_open := fun _ => isOpen_interior
  value := fun R => R.value H
  smooth := fun R => R.smooth_value U H hH
  overlap := fun R S h => R.overlap_value S U H h

/-- Actual input representatives supply a representative at the same point
and determination, without extending any original input room. -/
def analyticLiftedAt (g : Fin s → LiftedFunction Tag d) (U : Set (ComplexSpace s))
    (hU : IsOpen U) (H : ComplexSpace s → ℂ) (hH : AnalyticOnNhd ℂ H U)
    (lift : Tag) (x : ComplexSpace d) (r : ∀ i, RepresentativeAt (g i) lift x)
    (harg : (fun i => (r i).value) ∈ U) :
    RepresentativeAt (analyticLifted g U H hH) lift x :=
  let R : AnalyticLiftedRepresentative g :=
    { lift := lift, input := fun i => (r i).representative,
      same_lift := fun i => (r i).same_lift }
  { representative := R
    contains := by
      change x ∈ R.room U
      rw [R.room_eq U hU]
      exact ⟨mem_iInter.mpr (fun i => (r i).contains), harg⟩
    same_lift := rfl }

/-- Holomorphic input representatives give holomorphic output representatives. -/
theorem analyticLifted_holomorphic (g : Fin s → LiftedFunction Tag d)
    (U : Set (ComplexSpace s)) (H : ComplexSpace s → ℂ) (hH : AnalyticOnNhd ℂ H U)
    (hg : ∀ i r, AnalyticOnNhd ℂ ((g i).value r) ((g i).domain r)) :
    ∀ r, AnalyticOnNhd ℂ ((analyticLifted g U H hH).value r)
      ((analyticLifted g U H hH).domain r) :=
  fun r => r.analytic_value U H hH hg

end Hilbert16.AnalyticOperations
