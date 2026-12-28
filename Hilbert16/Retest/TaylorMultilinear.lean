import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.JetFrechet
import Hilbert16.Retest.OrdinaryGerm
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorExtraction
/-!
# Multilinear evaluation of Taylor coefficient words

Each finite Taylor slot sum is a single actual iterated Frechet derivative
evaluated on its increment coefficient vectors. Representatives are needed
only for the finitely many coefficients in the chosen word. Any other
representatives of those same ordinary germs give the same evaluation germ.
-/

noncomputable section

open Filter
open scoped Topology BigOperators

namespace Hilbert16.Retest

universe u

/-- Expanding each input vector in the finite coordinate basis gives the
full coordinate-assignment sum, with all positional multiplicities. -/
theorem multilinear_coordinate_expansion {k m : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin m → ℝ) ℝ)
    (v : Fin k → Fin m → ℝ) :
    L v = ∑ assignment : Fin k → Fin m,
      (∏ j, v j (assignment j)) * L (fun j => Pi.single (assignment j) 1) := by
  classical
  have hv (j : Fin k) : v j = ∑ i : Fin m, v j i • Pi.single i (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  calc
    L v = L (fun j => ∑ i : Fin m, v j i • Pi.single i (1 : ℝ)) := by
      apply congrArg L
      funext j
      exact hv j
    _ = ∑ assignment : Fin k → Fin m,
        L (fun j => v j (assignment j) • Pi.single (assignment j) (1 : ℝ)) :=
      L.map_sum (fun j i => v j i • Pi.single i (1 : ℝ))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro assignment _
      simpa only [smul_eq_mul] using
        L.map_smul_univ (fun j => v j (assignment j))
          (fun j => Pi.single (assignment j) (1 : ℝ))

variable {Context : Type u} {c d : OrdinaryChart Context} {n : ℕ}

namespace PositiveChartIncrements

/-- A representative of the vector of increment coefficients at one
exponent. No simultaneous neighborhood for all exponents is selected. -/
def coefficientVector (Δ : PositiveChartIncrements n c d) (a : FlagExponent n) :
    (Fin c.dimension → ℝ) → (Fin d.dimension → ℝ) :=
  fun z i => OrdinaryGerm.representative ((Δ.value i).coeff a).germ z

/-- Each fixed coefficient vector has an analytic representative at the
ordinary source point. -/
theorem analytic_coefficientVector (Δ : PositiveChartIncrements n c d) (a : FlagExponent n) :
    AnalyticAt ℝ (Δ.coefficientVector a) c.point :=
  AnalyticAt.pi (fun i => OrdinaryGerm.analytic_representative ((Δ.value i).coeff a).germ)

/-- Every coordinate of the representative vector is the original
increment coefficient as an ordinary germ. -/
theorem coefficientVector_germ (Δ : PositiveChartIncrements n c d)
    (a : FlagExponent n) (i : Fin d.dimension) :
    ((fun z => Δ.coefficientVector a z i) : Germ (𝓝 c.point) ℝ) =
      ChartGerm.germHom c ((Δ.value i).coeff a) :=
  OrdinaryGerm.germ_representative ((Δ.value i).coeff a).germ

end PositiveChartIncrements

namespace OrdinaryChartMap

/-- The finite Taylor word is the normalized actual multilinear derivative
on any representatives of its increment coefficient germs. -/
theorem taylorJet_eq_multilinear_of_representatives (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (word : List (FlagExponent n))
    (f : (Fin d.dimension → ℝ) → ℝ) (hf : AnalyticAt ℝ f d.point)
    (v : Fin word.length → (Fin c.dimension → ℝ) → (Fin d.dimension → ℝ))
    (hv : ∀ j i, ((fun z => v j z i) : Germ (𝓝 c.point) ℝ) =
      ChartGerm.germHom c ((Δ.value i).coeff (word.get j))) :
    ChartGerm.germHom c (φ.taylorJet Δ word (ChartGerm.ofFun f hf)) =
      ((fun z => (word.length.factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ word.length f (φ.toFun z) (fun j => v j z)) :
          Germ (𝓝 c.point) ℝ) := by
  classical
  rw [taylorJet_ofFun]
  have hweight (assignment : Fin word.length → Fin d.dimension) :
      ChartGerm.germHom c (Δ.slotWeight word assignment) =
        ((fun z => (word.length.factorial : ℝ)⁻¹ *
          ∏ j, v j z (assignment j)) : Germ (𝓝 c.point) ℝ) := by
    simp only [PositiveChartIncrements.slotWeight, map_mul, map_prod]
    change ((fun _ : Fin c.dimension → ℝ => (word.length.factorial : ℝ)⁻¹) :
      Germ (𝓝 c.point) ℝ) *
        ∏ j, ChartGerm.germHom c ((Δ.value (assignment j)).coeff (word.get j)) = _
    simp_rw [← hv]
    rw [← Germ.coe_prod]
    apply Germ.coe_eq.mpr
    filter_upwards [] with z
    simp only [Pi.mul_apply, Finset.prod_apply]
  calc
    _ = ∑ assignment : Fin word.length → Fin d.dimension,
        ((fun z => ((word.length.factorial : ℝ)⁻¹ * ∏ j, v j z (assignment j)) *
          iteratedFDeriv ℝ word.length f (φ.toFun z)
            (fun j => Pi.single (assignment j) 1)) : Germ (𝓝 c.point) ℝ) := by
      apply Finset.sum_congr rfl
      intro assignment _
      rw [hweight]
      rfl
    _ = ((fun z => ∑ assignment : Fin word.length → Fin d.dimension,
        ((word.length.factorial : ℝ)⁻¹ * ∏ j, v j z (assignment j)) *
          iteratedFDeriv ℝ word.length f (φ.toFun z)
            (fun j => Pi.single (assignment j) 1)) : Germ (𝓝 c.point) ℝ) := by
      rw [← Germ.coe_sum]
      apply Germ.coe_eq.mpr
      filter_upwards [] with z
      simp only [Finset.sum_apply]
    _ = _ := by
      apply Germ.coe_eq.mpr
      filter_upwards [] with z
      rw [multilinear_coordinate_expansion
        (iteratedFDeriv ℝ word.length f (φ.toFun z)) (fun j => v j z), Finset.mul_sum]
      simp only [mul_assoc]

/-- The chosen coefficient-vector representatives supply a concrete
scalar function for one normalized multilinear Taylor word. -/
def normalizedMultilinearTaylor (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (word : List (FlagExponent n))
    (f : (Fin d.dimension → ℝ) → ℝ) : (Fin c.dimension → ℝ) → ℝ :=
  fun z => (word.length.factorial : ℝ)⁻¹ *
    iteratedFDeriv ℝ word.length f (φ.toFun z)
      (fun j => Δ.coefficientVector (word.get j) z)

/-- The existing normalized Taylor slot sum equals that concrete
multilinear evaluation as an ordinary neighborhood germ. -/
theorem taylorJet_eq_multilinear (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (word : List (FlagExponent n))
    (f : (Fin d.dimension → ℝ) → ℝ) (hf : AnalyticAt ℝ f d.point) :
    ChartGerm.germHom c (φ.taylorJet Δ word (ChartGerm.ofFun f hf)) =
      (φ.normalizedMultilinearTaylor Δ word f : Germ (𝓝 c.point) ℝ) :=
  taylorJet_eq_multilinear_of_representatives φ Δ word f hf
    (fun j => Δ.coefficientVector (word.get j))
    (fun j i => Δ.coefficientVector_germ (word.get j) i)

/-- The concrete multilinear evaluation is analytic at the ordinary
point, using only the coefficients requested by its finite word. -/
theorem analytic_normalizedMultilinearTaylor (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (word : List (FlagExponent n))
    (f : (Fin d.dimension → ℝ) → ℝ) (hf : AnalyticAt ℝ f d.point) :
    AnalyticAt ℝ (φ.normalizedMultilinearTaylor Δ word f) c.point := by
  let a := φ.taylorJet Δ word (ChartGerm.ofFun f hf)
  have heq : ((OrdinaryGerm.representative a.germ) : Germ (𝓝 c.point) ℝ) =
      (φ.normalizedMultilinearTaylor Δ word f : Germ (𝓝 c.point) ℝ) :=
    (OrdinaryGerm.germ_representative a.germ).trans (taylorJet_eq_multilinear φ Δ word f hf)
  exact (OrdinaryGerm.analytic_representative a.germ).congr (Germ.coe_eq.mp heq)

/-- The multilinear function represents exactly the original analytic
Taylor germ, with its original chart tag. -/
theorem taylorJet_eq_ofFun_multilinear (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (word : List (FlagExponent n))
    (f : (Fin d.dimension → ℝ) → ℝ) (hf : AnalyticAt ℝ f d.point) :
    φ.taylorJet Δ word (ChartGerm.ofFun f hf) =
      ChartGerm.ofFun (φ.normalizedMultilinearTaylor Δ word f)
        (φ.analytic_normalizedMultilinearTaylor Δ word f hf) := by
  apply ChartGerm.germHom_injective c
  exact taylorJet_eq_multilinear φ Δ word f hf

end OrdinaryChartMap

#print axioms multilinear_coordinate_expansion
#print axioms PositiveChartIncrements.analytic_coefficientVector
#print axioms PositiveChartIncrements.coefficientVector_germ
#print axioms OrdinaryChartMap.taylorJet_eq_multilinear_of_representatives
#print axioms OrdinaryChartMap.taylorJet_eq_multilinear
#print axioms OrdinaryChartMap.analytic_normalizedMultilinearTaylor
#print axioms OrdinaryChartMap.taylorJet_eq_ofFun_multilinear

end Hilbert16.Retest
