import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.ContactBins
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.PreparedScaledContactInput
import Hilbert16.ScalarSubdivision.PreparedScaledRationalClock
import Hilbert16.ScalarSubdivision.PreparedScaledRationalIdentity
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaleClockStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # The exact normalized field in actual contact-clock charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic GloballySubanalyticOn)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The actual normalized contact field has positive amplitude and
leading clock power one. Its full scale-to-clock unit, orientation and
independent state are retained. Source: 09-subdivision.tex:130–146,384–401. -/
theorem preparedScaledContact_scalar_identity {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {B : Set (Space a)} {baseline : Space a → ℝ}
    (hb : GloballySubanalyticOn B baseline) (η : ℝ) (hη : 0 < η) {x : Space (a + 2)}
    (hx : x ∈ (contactClockPiece (preparedClockPiece P hC hopen Q) hb η).region) :
    let U := contactClockPiece (preparedClockPiece P hC hopen Q) hb η
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let amplitude := preparedScaledAmplitude R Q p *
      Real.rpow (baseline p) ((preparedScaledPower R Q : ℝ) - 1)
    0 < amplitude ∧ U.scalar p (U.coordinate x) = amplitude * (U.coordinate x).1 *
      (preparedScaledContactFunction R Q E (complexify (preparedScaledContactInput R Q baseline p
        (U.coordinate x).1 (U.coordinate x).2))).re := by
  dsimp only
  let T := preparedClockPiece P hC hopen Q
  let U := contactClockPiece T hb η
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let t := baseline p
  let θ := (U.coordinate x).1
  let s := (U.coordinate x).2
  let power : ℝ := (preparedScaledPower R Q : ℝ)
  have hmul : 0 < (1 + η) * t := (T.positive_clock x hx.1).trans hx.2.2.2
  have ht : 0 < t := (mul_pos_iff_of_pos_left (show 0 < 1 + η by linarith)).mp hmul
  have hθ : 0 < θ := U.positive_clock x hx
  have hτ : (T.coordinate x).1 = t + θ := by
    dsimp only [θ, t, U, contactClockPiece, clockChangePiece, clockChangeCoordinate, signedClock]
    ring
  have hold := preparedScaledRationalClock_identity R hC hopen Q E hx.1
  have hclock : U.scalar p (U.coordinate x) =
      θ / (T.coordinate x).1 * T.scalar p (T.coordinate x) := by
    have hd : θ = (T.coordinate x).1 - baseline p := by change θ = (T.coordinate x).1 - t; linarith
    rw [hd]
    exact clockChangePiece_scalar T baseline (Or.inl rfl) (contactClockDomain T hb η) p (T.coordinate x)
  have hraw : T.scalar p (T.coordinate x) =
      preparedScaledAmplitude R Q p * Real.rpow (T.coordinate x).1 power *
        (rationalStateFunction M q (preparedRationalCoefficientMap E.scaleClockQuotient Q.side
          (complexify (preparedScaledCoefficientInput R Q p (T.coordinate x).1 s)))).re := hold.2
  have hvalue := congrArg Complex.re
    (preparedScaledContactFunction_value R Q E baseline p ht hθ s)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hvalue
  refine ⟨mul_pos hold.1 (Real.rpow_pos_of_pos ht _), ?_⟩
  change U.scalar p (U.coordinate x) =
    (preparedScaledAmplitude R Q p * Real.rpow t (power - 1)) * θ *
      (preparedScaledContactFunction R Q E
        (complexify (preparedScaledContactInput R Q baseline p θ s))).re
  rw [hclock, hraw, hτ, hvalue]
  have hpower := contact_power_identity ht hθ (preparedScaledAmplitude R Q p) power
  calc
    _ = (θ / (t + θ) * (preparedScaledAmplitude R Q p * Real.rpow (t + θ) power)) *
        (rationalStateFunction M q (preparedRationalCoefficientMap E.scaleClockQuotient Q.side
          (complexify (preparedScaledCoefficientInput R Q p (t + θ) s)))).re := by ring
    _ = _ := by rw [hpower]; ring

#print axioms preparedScaledContact_scalar_identity

end Hilbert16.ScalarSubdivision
