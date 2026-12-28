import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Data.List.FinRange
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FiniteJet
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.JetFrechet
import Hilbert16.Retest.JetSymmetry
import Hilbert16.Retest.OrdinaryGerm
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorExtraction
import Hilbert16.Retest.TaylorMultilinear
/-!
# Multilinear Taylor contractions over ordinary germ rings

Actual ambient coordinate jets and analytic pullback define a symmetric
multilinear map on arbitrary vectors of ordinary coefficient germs. At the
coefficient vectors of positive increments, this map is exactly the existing
normalized Taylor word. Its constant and linear parts are ordinary pullback
and the pulled-back coordinate Jacobian.
-/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace Hilbert16.Retest

universe u

variable {Context : Type u} {c d : OrdinaryChart Context} {n k : ℕ}

namespace OrdinaryChartMap

/-- Contract actual normalized ambient jets with arbitrary ordinary germ
vectors. Coordinate evaluation is linear and each assignment product is a
genuine multilinear map over the source chart germ ring. -/
def taylorContraction (φ : OrdinaryChartMap c d) (k : ℕ) (f : ChartGerm d) :
    MultilinearMap (ChartGerm c) (fun _ : Fin k => Fin d.dimension → ChartGerm c) (ChartGerm c) :=
  ∑ assignment : Fin k → Fin d.dimension,
    (MultilinearMap.mkPiRing (ChartGerm c) (Fin k)
      (ChartGerm.taylorNormalization c k *
        φ.pullback (ChartGerm.iteratedJet (List.ofFn assignment) f))).compLinearMap
      (fun j => (LinearMap.proj (assignment j) :
        (Fin d.dimension → ChartGerm c) →ₗ[ChartGerm c] ChartGerm c))

/-- The constructed multilinear map has exactly the finite coordinate
contraction formula, with a single reciprocal factorial. -/
theorem taylorContraction_apply (φ : OrdinaryChartMap c d) (k : ℕ) (f : ChartGerm d)
    (v : Fin k → Fin d.dimension → ChartGerm c) :
    φ.taylorContraction k f v = ChartGerm.taylorNormalization c k *
      ∑ assignment : Fin k → Fin d.dimension,
        (∏ j, v j (assignment j)) *
          φ.pullback (ChartGerm.iteratedJet (List.ofFn assignment) f) := by
  simp only [taylorContraction, sum_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiRing_apply, LinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  ac_rfl

/-- The ordinary germ Taylor contraction is precisely the already
constructed extraction weight on each increment coefficient tuple. -/
theorem taylorContraction_eq_taylorJet (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (word : List (FlagExponent n)) (f : ChartGerm d) :
    φ.taylorContraction word.length f (fun j i => (Δ.value i).coeff (word.get j)) =
      φ.taylorJet Δ word f := by
  rw [taylorContraction_apply]
  change ChartGerm.taylorNormalization c word.length *
    (∑ assignment : Fin word.length → Fin d.dimension,
      (∏ j, (Δ.value (assignment j)).coeff (word.get j)) *
        φ.pullback (ChartGerm.iteratedJet (List.ofFn assignment) f)) =
    ∑ assignment : Fin word.length → Fin d.dimension,
      Δ.slotWeight word assignment * φ.pullback (ChartGerm.iteratedJet (List.ofFn assignment) f)
  simp only [PositiveChartIncrements.slotWeight, Finset.mul_sum, mul_assoc]

/-- The degree-zero contraction is ordinary germ pullback. -/
@[simp]
theorem taylorContraction_degree_zero (φ : OrdinaryChartMap c d) (f : ChartGerm d)
    (v : Fin 0 → Fin d.dimension → ChartGerm c) :
    φ.taylorContraction 0 f v = φ.pullback f := by
  simp [taylorContraction_apply, ChartGerm.iteratedJet]

/-- The degree-one contraction is the actual coordinate Jacobian on the
supplied ordinary germ vector. -/
theorem taylorContraction_degree_one (φ : OrdinaryChartMap c d) (f : ChartGerm d)
    (v : Fin 1 → Fin d.dimension → ChartGerm c) :
    φ.taylorContraction 1 f v =
      ∑ i : Fin d.dimension, v 0 i * φ.pullback (ChartGerm.coordinateDerivative i f) := by
  classical
  rw [taylorContraction_apply]
  simp only [ChartGerm.taylorNormalization, Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d.dimension))
  intro assignment
  simp [ChartGerm.iteratedJet, ChartGerm.coordinateDerivativeHom,
    Equiv.funUnique, Equiv.piUnique]

/-- A zero ambient germ has zero Taylor contraction at every degree. -/
@[simp]
theorem taylorContraction_zero_germ (φ : OrdinaryChartMap c d) (k : ℕ) :
    φ.taylorContraction k (0 : ChartGerm d) = 0 := by
  ext v
  simp [taylorContraction_apply]

/-- The Taylor contraction is additive in its actual ambient germ input. -/
theorem taylorContraction_add (φ : OrdinaryChartMap c d) (k : ℕ) (f g : ChartGerm d) :
    φ.taylorContraction k (f + g) = φ.taylorContraction k f + φ.taylorContraction k g := by
  apply MultilinearMap.ext
  intro v
  change φ.taylorContraction k (f + g) v = φ.taylorContraction k f v + φ.taylorContraction k g v
  simp only [taylorContraction_apply, map_add, mul_add, Finset.sum_add_distrib]

/-- Any zero input vector annihilates the multilinear Taylor term. -/
theorem taylorContraction_eq_zero_of_vector_zero (φ : OrdinaryChartMap c d)
    (f : ChartGerm d) (v : Fin k → Fin d.dimension → ChartGerm c)
    (i : Fin k) (hi : v i = 0) : φ.taylorContraction k f v = 0 :=
  (φ.taylorContraction k f).map_coord_zero i hi

/-- Reordering the input vectors preserves the actual Taylor contraction.
The coordinate-jet equality uses ambient analytic mixed-derivative symmetry. -/
theorem taylorContraction_symmetric (φ : OrdinaryChartMap c d) (f : ChartGerm d)
    (σ : Equiv.Perm (Fin k)) :
    (φ.taylorContraction k f).domDomCongr σ = φ.taylorContraction k f := by
  classical
  apply MultilinearMap.ext
  intro v
  change φ.taylorContraction k f (fun j => v (σ j)) = φ.taylorContraction k f v
  rw [taylorContraction_apply, taylorContraction_apply]
  congr 1
  let E : (Fin k → Fin d.dimension) ≃ (Fin k → Fin d.dimension) :=
    { toFun := fun a => a ∘ σ.symm
      invFun := fun a => a ∘ σ
      left_inv := by intro a; funext j; simp [Function.comp_def]
      right_inv := by intro a; funext j; simp [Function.comp_def] }
  apply Fintype.sum_equiv E
  intro assignment
  change (∏ j, v (σ j) (assignment j)) *
      φ.pullback (ChartGerm.iteratedJet (List.ofFn assignment) f) =
    (∏ j, v j (assignment (σ.symm j))) *
      φ.pullback (ChartGerm.iteratedJet (List.ofFn (assignment ∘ σ.symm)) f)
  have hprod : (∏ j, v (σ j) (assignment j)) =
      ∏ j, v j (assignment (σ.symm j)) := by
    simpa using Equiv.prod_comp σ (fun j => v j (assignment (σ.symm j)))
  rw [hprod, ChartGerm.iteratedJet_perm (Equiv.Perm.ofFn_comp_perm σ.symm assignment).symm]

/-- The universal contraction is the actual normalized Frechet derivative
on any representatives of its finitely many ordinary coefficient vectors. -/
theorem taylorContraction_germ_ofFun (φ : OrdinaryChartMap c d)
    (f : (Fin d.dimension → ℝ) → ℝ) (hf : AnalyticAt ℝ f d.point)
    (v : Fin k → Fin d.dimension → ChartGerm c)
    (V : Fin k → (Fin c.dimension → ℝ) → (Fin d.dimension → ℝ))
    (hV : ∀ j i, ((fun z => V j z i) : Germ (𝓝 c.point) ℝ) = ChartGerm.germHom c (v j i)) :
    ChartGerm.germHom c (φ.taylorContraction k (ChartGerm.ofFun f hf) v) =
      ((fun z => (k.factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ k f (φ.toFun z) (fun j => V j z)) : Germ (𝓝 c.point) ℝ) := by
  classical
  rw [taylorContraction_apply, map_mul, map_sum]
  have hnorm : ChartGerm.germHom c (ChartGerm.taylorNormalization c k) =
      ((fun _ : Fin c.dimension → ℝ => (k.factorial : ℝ)⁻¹) : Germ (𝓝 c.point) ℝ) := rfl
  have hprod (assignment : Fin k → Fin d.dimension) :
      ChartGerm.germHom c (∏ j, v j (assignment j)) =
        ((fun z => ∏ j, V j z (assignment j)) : Germ (𝓝 c.point) ℝ) := by
    rw [map_prod]
    simp_rw [← hV]
    rw [← Germ.coe_prod]
    apply Germ.coe_eq.mpr
    filter_upwards [] with z
    simp only [Finset.prod_apply]
  rw [hnorm, Finset.mul_sum]
  calc
    _ = ∑ assignment : Fin k → Fin d.dimension,
        ((fun z => (k.factorial : ℝ)⁻¹ * ((∏ j, V j z (assignment j)) *
          iteratedFDeriv ℝ k f (φ.toFun z)
            (fun j => Pi.single (assignment j) 1))) : Germ (𝓝 c.point) ℝ) := by
      apply Finset.sum_congr rfl
      intro assignment _
      rw [map_mul, hprod, ChartGerm.iteratedJet_ofFn_ofFun]
      rfl
    _ = ((fun z => ∑ assignment : Fin k → Fin d.dimension,
        (k.factorial : ℝ)⁻¹ * ((∏ j, V j z (assignment j)) *
          iteratedFDeriv ℝ k f (φ.toFun z)
            (fun j => Pi.single (assignment j) 1))) : Germ (𝓝 c.point) ℝ) := by
      rw [← Germ.coe_sum]
      apply Germ.coe_eq.mpr
      filter_upwards [] with z
      simp only [Finset.sum_apply]
    _ = _ := by
      apply Germ.coe_eq.mpr
      filter_upwards [] with z
      rw [multilinear_coordinate_expansion
        (iteratedFDeriv ℝ k f (φ.toFun z)) (fun j => V j z), Finset.mul_sum]

end OrdinaryChartMap

#print axioms OrdinaryChartMap.taylorContraction
#print axioms OrdinaryChartMap.taylorContraction_apply
#print axioms OrdinaryChartMap.taylorContraction_eq_taylorJet
#print axioms OrdinaryChartMap.taylorContraction_degree_zero
#print axioms OrdinaryChartMap.taylorContraction_degree_one
#print axioms OrdinaryChartMap.taylorContraction_zero_germ
#print axioms OrdinaryChartMap.taylorContraction_add
#print axioms OrdinaryChartMap.taylorContraction_eq_zero_of_vector_zero
#print axioms OrdinaryChartMap.taylorContraction_symmetric
#print axioms OrdinaryChartMap.taylorContraction_germ_ofFun

end Hilbert16.Retest
