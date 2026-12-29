import Hilbert16.Retest.CompositeIncrements
/-!
# Finite Taylor expansion in a sum of positive increments

Mixed Taylor words contract two independent increment families against
the same ambient analytic germ. Positional partitions expand the sum of
the increments, retaining repetitions. The complete finite coefficient
sum cancels the shuffle multiplicity against its real factorial ratio.
-/

noncomputable section

open scoped BigOperators

namespace Hilbert16.Retest

universe u v

variable {Context : Type u} {c d : OrdinaryChart Context} {n : ℕ}

namespace PositiveChartIncrements

/-- Add actual increment arrays in each slot; cancellation may shrink
support, and every surviving exponent remains strictly positive. -/
def add (Δ Γ : PositiveChartIncrements n c d) : PositiveChartIncrements n c d where
  value i := Δ.value i + Γ.value i
  positive i g hg := by
    change g ∈ Function.support (Δ.value i + Γ.value i).coeff at hg
    rw [CoefficientArray.coeff_add] at hg
    rcases Function.support_add _ _ hg with hΔ | hΓ
    · exact Δ.positive i g hΔ
    · exact Γ.positive i g hΓ

@[simp]
theorem add_coeff (Δ Γ : PositiveChartIncrements n c d) (i : Fin d.dimension)
    (g : FlagExponent n) :
    ((Δ.add Γ).value i).coeff g = (Δ.value i).coeff g + (Γ.value i).coeff g := rfl

end PositiveChartIncrements

namespace OrdinaryChartMap

/-- Contract two ordered increment words against actual ambient jets.
The increment weights are multiplied after taking ambient derivatives. -/
def mixedUnnormalizedTaylorJet (φ : OrdinaryChartMap c d)
    (Δ Γ : PositiveChartIncrements n c d) :
    List (FlagExponent n) → List (FlagExponent n) → (ChartGerm d →+ ChartGerm c)
  | [], right => φ.unnormalizedTaylorJet Γ right
  | a :: left, right =>
      { toFun f := ∑ i : Fin d.dimension, (Δ.value i).coeff a *
          mixedUnnormalizedTaylorJet φ Δ Γ left right (ChartGerm.coordinateDerivativeHom i f)
        map_zero' := by simp
        map_add' f g := by simp only [map_add, mul_add, Finset.sum_add_distrib] }

@[simp]
theorem mixedUnnormalizedTaylorJet_nil_left (φ : OrdinaryChartMap c d)
    (Δ Γ : PositiveChartIncrements n c d) (right : List (FlagExponent n)) (f : ChartGerm d) :
    φ.mixedUnnormalizedTaylorJet Δ Γ [] right f = φ.unnormalizedTaylorJet Γ right f := rfl

@[simp]
theorem mixedUnnormalizedTaylorJet_cons (φ : OrdinaryChartMap c d)
    (Δ Γ : PositiveChartIncrements n c d) (a : FlagExponent n)
    (left right : List (FlagExponent n)) (f : ChartGerm d) :
    φ.mixedUnnormalizedTaylorJet Δ Γ (a :: left) right f =
      ∑ i : Fin d.dimension, (Δ.value i).coeff a *
        φ.mixedUnnormalizedTaylorJet Δ Γ left right (ChartGerm.coordinateDerivativeHom i f) := rfl

/-- With no right positions, only the left increment family is used. -/
@[simp]
theorem mixedUnnormalizedTaylorJet_nil_right (φ : OrdinaryChartMap c d)
    (Δ Γ : PositiveChartIncrements n c d) (left : List (FlagExponent n)) (f : ChartGerm d) :
    φ.mixedUnnormalizedTaylorJet Δ Γ left [] f = φ.unnormalizedTaylorJet Δ left f := by
  induction left generalizing f with
  | nil => rfl
  | cons a left ih => simp only [mixedUnnormalizedTaylorJet_cons, ih, unnormalizedTaylorJet_cons]

end OrdinaryChartMap

end Hilbert16.Retest
