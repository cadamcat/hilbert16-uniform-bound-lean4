import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The constant tree of a holomorphic ordinary function -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n : ℕ} {b : Space n}

/-- The paired constant array of the real coefficient germ. -/
def Input.array (A : Input n b) (m : ℕ) : PairedArray m n b :=
  fun _ => Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b)
    (realCoefficientGerm A.realValue A.realAnalytic)

theorem Input.array_zero (A : Input n b) (sign : Bool) :
    (A.array m sign).coeff 0 = realCoefficientGerm A.realValue A.realAnalytic := by
  change (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b)
    (realCoefficientGerm A.realValue A.realAnalytic)).coeff 0 = _
  rw [Retest.CoefficientArray.coeff_constantHom, ite_eq_left rfl]

theorem Input.array_ne_zero (A : Input n b) (sign : Bool)
    (ν : Retest.FlagExponent m) (hν : ν ≠ 0) : (A.array m sign).coeff ν = 0 := by
  simp only [Input.array, Retest.CoefficientArray.coeff_constantHom, if_neg hν]

theorem Input.array_positive (A : Input n b) : (A.array m).IsPositive := by
  intro sign ν hν
  exact A.array_ne_zero sign ν (ne_of_lt hν)

theorem exponent_eq_zero_iff (ν : Space m) : exponentOfCoordinates m ν = 0 ↔ ν = 0 := by
  constructor
  · intro h
    apply (exponentCoordinateEquiv m).injective
    change exponentOfCoordinates m ν = exponentOfCoordinates m 0
    rwa [exponentOfCoordinates_zero]
  · rintro rfl
    exact exponentOfCoordinates_zero m

/-- Every prefix has the single child zero. -/
def Input.tree (A : Input n b) (m : ℕ) : PacketTree m n b where
  children := fun _ _ _ => {0}
  children_left_finite := fun _ _ _ _ =>
    (Set.finite_singleton 0).subset Set.inter_subset_left
  array := A.array m
  absent_leaf := by
    intro sign ν j hj
    apply A.array_ne_zero
    intro heq
    have hν : ν = 0 := (exponent_eq_zero_iff ν).mp heq
    exact hj (by simp [hν])

/-- The coefficient representative is the holomorphic function at exponent zero
and the zero function at every other exponent.
Source: 04-calculus.tex:210–241,245–285. -/
def Input.terminalCoefficient (A : Input n b) (sign : Bool) (ν : Space m) :
    OrdinaryCoefficient n b ((A.array m sign).coeff (exponentOfCoordinates m ν)) where
  domain := A.domain
  domain_open := A.isOpen
  contains_germ := A.contains
  value := fun t => if ν = 0 then A.value t else 0
  analytic := by
    classical
    by_cases hν : ν = 0
    · simpa only [if_pos hν] using A.analytic
    · simpa only [if_neg hν] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ComplexSpace n => (0 : ℂ)) _)
  coefficient_germ := by
    classical
    by_cases hν : ν = 0
    · subst ν
      simp only [if_pos rfl, exponentOfCoordinates_zero, Input.array_zero]
      exact A.coefficient.coefficient_germ
    · rw [A.array_ne_zero sign _ (fun h => hν ((exponent_eq_zero_iff ν).mp h))]
      simp only [if_neg hν]
      rfl

end Hilbert16.OrdinaryPacketPackages.FunctionSource
