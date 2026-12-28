import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalClockFactor
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.PreparedRationalDataIdentity
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StatePureArgumentSplit
/-! # Exact pure-time profile representation of prepared rational scalar fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

def preparedCoefficientMonomials {C : Set (Space (a + 1))} (R : RationalScalarData P M q)
    (Q : PreparedFamily C R.clockPreparationData) :
    Fin (Q.argumentCount + ((M + 1) + (q + 1))) → Space a → ℝ :=
  Fin.append Q.argumentCoefficient (fun k : Fin ((M + 1) + (q + 1)) => Q.coefficient k.castSucc)

def preparedCoefficientPowers {C : Set (Space (a + 1))} (R : RationalScalarData P M q)
    (Q : PreparedFamily C R.clockPreparationData) :
    Fin (Q.argumentCount + ((M + 1) + (q + 1))) → ℚ :=
  Fin.append Q.argumentExponent (fun k : Fin ((M + 1) + (q + 1)) => Q.exponent k.castSucc)

theorem statePureArgumentMap_preparedInput {C : Set (Space (a + 1))}
    (R : RationalScalarData P M q) (Q : PreparedFamily C R.clockPreparationData)
    (p : Space a) (τ z : ℝ) :
    statePureArgumentMap (preparedCoefficientPowers R Q)
      (stateProfileArguments
        (ordinaryPureData (preparedCoefficientMonomials R Q) (preparedCoefficientPowers R Q) p)
        ((pureTimeProfiles (preparedCoefficientMonomials R Q) (preparedCoefficientPowers R Q)).value p τ 1) z) =
      preparedCoefficientInput R Q p τ z := by
  rw [statePureArgumentMap_profiles]
  change Fin.append (fun k => preparedCoefficientMonomials R Q k p *
      Real.rpow τ (preparedCoefficientPowers R Q k : ℝ)) (fun _ : Fin 1 => z) =
    Fin.append (Fin.append (preparationArguments Q p τ)
      (fun k : Fin ((M + 1) + (q + 1)) => Q.coefficient k.castSucc p * Real.rpow τ (Q.exponent k.castSucc : ℝ)))
      (fun _ : Fin 1 => z)
  congr 1
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
    simp only [preparedCoefficientMonomials, preparedCoefficientPowers, preparationArguments,
      Fin.append_left, Fin.append_right]

def preparedRationalSplitMap {s : ℕ}
    {U : Fin (((M + 1) + (q + 1)) + 1) → Space s → ℝ} (E : RealComplexStrongUnits U)
    (σ : ℝ) (r : Fin (s + ((M + 1) + (q + 1))) → ℚ)
    (z : ComplexSpace ((s + ((M + 1) + (q + 1))) + (s + ((M + 1) + (q + 1))) + 1)) :
    ComplexSpace ((M + 1) + (q + 1) + 1) :=
  preparedRationalCoefficientMap E σ (statePureArgumentMap r z)

theorem preparedRationalSplitMap_analytic {s : ℕ}
    {U : Fin (((M + 1) + (q + 1)) + 1) → Space s → ℝ} (E : RealComplexStrongUnits U)
    (σ : ℝ) (r : Fin (s + ((M + 1) + (q + 1))) → ℚ) :
    AnalyticOnNhd ℂ (preparedRationalSplitMap E σ r)
      {z | preparedRationalUnitArguments (statePureArgumentMap r z) ∈ E.domain} := by
  intro z hz
  exact (preparedRationalCoefficientMap_analytic E σ _ hz).comp (statePureArgumentMap_analytic r z)

theorem preparedRationalSplitMap_real {s : ℕ}
    {U : Fin (((M + 1) + (q + 1)) + 1) → Space s → ℝ} (E : RealComplexStrongUnits U)
    (σ : ℝ) (r : Fin (s + ((M + 1) + (q + 1))) → ℚ)
    (x : Space ((s + ((M + 1) + (q + 1))) + (s + ((M + 1) + (q + 1))) + 1))
    (hx : preparedRationalUnitArguments (statePureArgumentMap r (complexify x)) ∈ E.domain) :
    preparedRationalSplitMap E σ r (complexify x) =
      complexify (preparedRationalRealMap U σ (statePureArgumentMap r x)) := by
  unfold preparedRationalSplitMap
  rw [statePureArgumentMap_complexify] at hx ⊢
  exact preparedRationalCoefficientMap_real E σ _ hx

/-- The full prepared scalar equation has positive amplitude, rational
clock power, ordinary zero-exponent data and pure-time profiles in one
joint analytic rational coefficient map. Source: 09-subdivision.tex:384–401. -/
theorem preparedRationalSplit_scalar_identity {C : Set (Space (a + 1))}
    (R : RationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.clockPreparationData) (E : RealComplexStrongUnits Q.unit)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let T := preparedClockPiece P hC hopen Q
    let τ := (T.coordinate x).1
    let b := preparedCoefficientMonomials R Q
    let r := preparedCoefficientPowers R Q
    let k := Fin.last ((M + 1) + (q + 1))
    0 < (Q.coefficient k p)⁻¹ ∧ T.scalar p (T.coordinate x) =
      (Q.coefficient k p)⁻¹ * Real.rpow τ ((1 - Q.exponent k : ℚ) : ℝ) *
        (rationalStateFunction M q (preparedRationalSplitMap E Q.side r
          (complexify (stateProfileArguments (ordinaryPureData b r p)
            ((pureTimeProfiles b r).value p τ 1) (T.coordinate x).2)))).re := by
  have h := preparedRationalClock_identity R hC hopen Q E hx
  dsimp only
  unfold preparedRationalSplitMap
  rw [statePureArgumentMap_complexify, statePureArgumentMap_preparedInput]
  exact h

#print axioms statePureArgumentMap_preparedInput
#print axioms preparedRationalSplitMap_analytic
#print axioms preparedRationalSplitMap_real
#print axioms preparedRationalSplit_scalar_identity

end Hilbert16.ScalarSubdivision
