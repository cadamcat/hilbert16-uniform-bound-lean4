import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CompactProfileBaselineMargins
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.PreparedRationalProfileData
import Hilbert16.ScalarSubdivision.PreparedRationalTimeProfiles
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.PreparedScaledUnitBaselines
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaleClockStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StatePureArgumentSplit
import Hilbert16.ScalarSubdivision.TerminalStateProfiles
/-! # Actual prepared margins on compact zero-profile baselines -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Bounded normalized coefficients supply a compact ordinary-state
family. After a uniform profile cut, any continuous positive actual
coefficient margin persists on the entire zero-profile baseline closure.
Source: 09-subdivision.tex:384–401. -/
theorem preparedScaled_compact_baseline_margin {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {B ρ : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    (hs : ∀ x ∈ preparedClockRegion P C, |(P.coordinate x).2| ≤ ρ)
    (g : ComplexSpace ((M + 1) + (q + 1) + 1) → ℝ) (hg : Continuous g)
    {η : ℝ} (hη : 0 < η)
    (hmargin : ∀ x ∈ preparedClockRegion P C,
      η ≤ g (preparedRationalSplitMap E.scaleClockQuotient Q.side (scaledPreparedPowers R Q)
        (complexify (terminalStateArguments (preparedClockPiece P hC hopen Q)
          (preparedScaledOrdinary R Q) (preparedScaledProfiles R Q) x)))) :
    ∃ δ : ℝ, 0 < δ ∧
      let T := preparedClockPiece P hC hopen Q
      let K := closure ((fun x : Space (a + 2) =>
        (preparedScaledOrdinary R Q (fun j => x (Fin.castAdd 2 j)), (P.coordinate x).2)) ''
          {x | x ∈ preparedClockRegion P C ∧
            ‖(preparedScaledProfiles R Q).value (fun j => x (Fin.castAdd 2 j)) (T.coordinate x).1 1‖ < δ})
      IsCompact K ∧
        (∀ v ∈ K, preparedRationalUnitArguments (statePureArgumentMap (scaledPreparedPowers R Q)
          (complexify (stateProfileArguments v.1
            (0 : Space (Q.argumentCount + ((M + 1) + (q + 1)))) v.2))) ∈ E.scaleClockQuotient.domain) ∧
        ∀ v ∈ K, η / 2 ≤ g (preparedRationalSplitMap E.scaleClockQuotient Q.side
          (scaledPreparedPowers R Q) (complexify (stateProfileArguments v.1
            (0 : Space (Q.argumentCount + ((M + 1) + (q + 1)))) v.2))) := by
  let n := Q.argumentCount + ((M + 1) + (q + 1))
  let T := preparedClockPiece P hC hopen Q
  let b (x : Space (a + 2)) : Space n × ℝ :=
    (preparedScaledOrdinary R Q (fun j => x (Fin.castAdd 2 j)), (P.coordinate x).2)
  let Y (x : Space (a + 2)) : Space n :=
    (preparedScaledProfiles R Q).value (fun j => x (Fin.castAdd 2 j)) (T.coordinate x).1 1
  let K₀ := closure (b '' preparedClockRegion P C)
  let J : (Space n × Space n) × ℝ → ComplexSpace (n + n + 1) :=
    fun w => complexify (stateProfileArguments w.1.1 w.1.2 w.2)
  let U := {z : ComplexSpace (n + n + 1) |
    preparedRationalUnitArguments (statePureArgumentMap (scaledPreparedPowers R Q) z) ∈
      E.scaleClockQuotient.domain}
  let f := preparedRationalSplitMap E.scaleClockQuotient Q.side (scaledPreparedPowers R Q)
  let W := J ⁻¹' U
  let F := fun w : (Space n × Space n) × ℝ => g (f (J w))
  have hK₀ : IsCompact K₀ := preparedScaledOrdinaryState_isCompact R Q hB hb hs
  have hJ : Continuous J := (complexify_continuous _).comp (stateProfileArguments_continuous n n)
  have hW : IsOpen W := (preparedRationalSplit_domain_open E.scaleClockQuotient
    (scaledPreparedPowers R Q)).preimage hJ
  have hmap : ContinuousOn (fun w => f (J w)) W :=
    (preparedRationalSplitMap_analytic E.scaleClockQuotient Q.side (scaledPreparedPowers R Q)).continuousOn.comp
      hJ.continuousOn (fun _ hw => hw)
  have hF : ContinuousOn F W := hg.comp_continuousOn hmap
  have hKW : ∀ v ∈ K₀, ((v.1, (0 : Space n)), v.2) ∈ W := by
    intro v hv
    exact preparedScaled_baseline_unit_domain R hC hopen Q E hv
  obtain ⟨δ, hδ, hK, hsub, hgood⟩ := compact_profile_baseline_margin
    (preparedClockRegion P C) b Y hW F hF hK₀
    (fun x hx => subset_closure ⟨x, hx, rfl⟩) hKW hη (fun x hx => hmargin x hx)
  refine ⟨δ, hδ, hK, ?_, hgood⟩
  intro v hv
  exact hKW v (hsub hv)

#print axioms preparedScaled_compact_baseline_margin

end Hilbert16.ScalarSubdivision
