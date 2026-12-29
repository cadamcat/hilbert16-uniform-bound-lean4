import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.RetestableFields
/-! # Finite Taylor extraction commutes with packet polynomials -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-! ### Complex Taylor transport is multiplicative -/

private def complexUnnormalizedTaylorJet {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m : ℕ} (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c)) :
    List (Retest.FlagExponent m) → (ComplexChartGerm d →+ ComplexChartGerm c)
  | [] => ComplexChartMap.pullback φ
  | a :: word =>
      { toFun f := ∑ i : Fin d.dimension, (increment i).coeff a *
          complexUnnormalizedTaylorJet φ increment word
            (ComplexChartGerm.coordinateDerivativeHom i f)
        map_zero' := by simp
        map_add' f g := by simp only [map_add, mul_add, Finset.sum_add_distrib] }

@[simp]
private theorem complexUnnormalizedTaylorJet_nil {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m : ℕ} (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (f : ComplexChartGerm d) :
    complexUnnormalizedTaylorJet φ increment [] f = ComplexChartMap.pullback φ f := rfl

@[simp]
private theorem complexUnnormalizedTaylorJet_cons {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (a : Retest.FlagExponent m) (word : List (Retest.FlagExponent m)) (f : ComplexChartGerm d) :
    complexUnnormalizedTaylorJet φ increment (a :: word) f =
      ∑ i : Fin d.dimension, (increment i).coeff a *
        complexUnnormalizedTaylorJet φ increment word (ComplexChartGerm.coordinateDerivativeHom i f) :=
  rfl

/-! ### Chart constants are fixed by the complex Taylor transport -/

/-! ### Coefficient arrays: constants, polynomial evaluation, germs -/

/-! ### Insertion and complex transport, as a map on coefficient arrays -/

/-! ### Identifying the extraction of a retest with the insertion transport -/

/-! ### Increment arrays and their supports -/

/-! ### The packet polynomial statement -/

/- Sketch. source: `04-calculus.tex:245–313,1107–1118` (the retest of a polynomial
is the same polynomial of the retests: the Taylor extraction is a ring map that
fixes constants); `11-counting.tex:881–923`.
idea: build `E` as `retestTaylor` (OneRateLayers/RetestTransport.lean:26–63) from
`e`, `⟨ord, hordA, hordb⟩` and the increments `pairedArrayInChart () (inc j) sign`
(positive by `hinc`); the first three clauses are `rfl`.
For the coefficients, the extraction `f ↦ T.operator f` (Blueprint/TaylorRetest.lean:77–84,
`apply_eq_operator`) at fixed insertion, ordinary map and increments is a ring
homomorphism on Hahn series that sends the constant `single 0 (const z)` to the
constant: use `Retest.taylorTransportRingHom` (Retest/TaylorAlgebra.lean:133–199,
`taylorTransportHom_mul`) through the bridge between `coordinateTaylorJet` and
`Retest.taylorJet` (compare `Retest/TaylorExtraction.lean:102–127`), and
`coefficientTransport_raw_independent` (Retest/ArrayTransportAlgebra.lean:57) to
compare `E` with each `T i` (same data, different raw supports). Then induct on
`p` (`PacketPolynomial.series`, Arithmetic.lean:147–152): constant, input
(`hU`, `hTins`, `hTord`, `hTinc`), add, mul; finally `hS₀`, `hU₀`.
constants: none. -/

end Hilbert16.PacketCalculus
