import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.PreparedScaledContactFirstJets
import Hilbert16.RegularSubdivision.Box.StateTerminalRooms
import Hilbert16.RegularSubdivision.Box.TerminalRoomSubdivision
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.RegularSubdivision.RegularRooms
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.ContactProfiles
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRationalJetRegularity
import Hilbert16.ScalarSubdivision.PreparedRationalProfileData
import Hilbert16.ScalarSubdivision.PreparedScaledContactInput
import Hilbert16.ScalarSubdivision.PreparedScaledContactScalar
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledCoefficientRegularity
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.StateContactArguments
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.TerminalStateProfiles
/-! # Actual terminal subdivisions of normalized contact bins -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic GloballySubanalyticOn parameterBase)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- One contact width terminalizes every definable nonnegative baseline
bin using the same fixed normalized preparation and full state field.
The physical bins themselves supply strict baseline positivity.
Source: 09-subdivision.tex:138–146,384–401. -/
theorem preparedScaledContact_terminal_subdivisions_reg {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {B ρ : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    (hs : ∀ x ∈ preparedClockRegion P C, |(P.coordinate x).2| ≤ ρ)
    {K₀ : Set (Space ((M + 1) + (q + 1) + 1))} (hK₀ : IsCompact K₀)
    (hregular : ∀ v ∈ K₀, rationalStateDenominator M q (complexify v) ≠ 0)
    (hactual : ∀ x ∈ P.region, R.coefficientState x ∈ K₀)
    {c : ℝ} (hc : 0 < c)
    (hsum : ∀ x ∈ preparedClockRegion P C,
      c ≤ |R.rationalValue x| + |R.rationalStateDerivative x|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ η ≤ ε ∧
      ∀ baseline : Space a → ℝ,
        ∀ hbaseline : GloballySubanalyticOn (parameterBase C) baseline,
          (∀ p ∈ parameterBase C, 0 ≤ baseline p) →
          ∃ D : ScalarPieceSubdivision
            (contactClockPiece (preparedClockPiece P hC hopen Q) hbaseline η),
              ∀ k, RegBox (D.piece k) ε := by
  obtain ⟨G, hG, count, rooms, η, hη, hηhalf, hηε, hcover⟩ :=
    preparedScaledContact_firstJet_rooms_reg R hC hopen Q E hB hb hs hK₀ hregular hactual hc hsum hε
  refine ⟨η, hη, hηhalf, hηε, fun baseline hbaseline hnonneg => ?_⟩
  let T := preparedClockPiece P hC hopen Q
  let U := contactClockPiece T hbaseline η
  let X := contactClockProfiles baseline
  let ordinary : Space a → Space (Q.argumentCount + ((M + 1) + (q + 1))) :=
    fun p j => scaledPreparedMonomials R Q j p * Real.rpow (baseline p) (scaledPreparedPowers R Q j : ℝ)
  let amplitude : Space a → ℝ := fun p => preparedScaledAmplitude R Q p *
    Real.rpow (baseline p) ((preparedScaledPower R Q : ℝ) - 1)
  have hord (k) : GloballySubanalyticOn U.region
      (fun x => ordinary (fun j => x (Fin.castAdd 2 j)) k) := by
    have hm := globallySubanalyticOn_mul (scaledPreparedMonomials_definable R Q k)
      (globallySubanalyticOn_rpow_rat hbaseline hnonneg (scaledPreparedPowers R Q k))
    exact globallySubanalyticOn_mono (preparedParameterDatum_definable P hC hm)
      U.region_definable (fun _ hx => hx.1)
  have hcoef (k : Fin X.count) : GloballySubanalyticOn U.region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))) :=
    globallySubanalyticOn_mono
      (preparedParameterDatum_definable P hC (globallySubanalyticOn_inv hbaseline))
      U.region_definable (fun _ hx => hx.1)
  have hvalue (p : Space a) (θ s : ℝ) :
      stateFieldValue G (ordinary p) (X.value p θ 1) s =
        (preparedScaledContactFunction R Q E
          (complexify (preparedScaledContactInput R Q baseline p θ s))).re := by
    have hX : X.value p θ 1 = fun _ : Fin 1 => θ / baseline p :=
      funext (contactClockProfiles_value baseline p θ 1)
    rw [hX]
    change (G.value (complexify (stateContactArguments (ordinary p) (θ / baseline p) s))).re = _
    rw [hG]
    rfl
  have hamp (x : Space (a + 2)) (hx : x ∈ U.region) :
      0 < amplitude (fun j => x (Fin.castAdd 2 j)) :=
    (preparedScaledContact_scalar_identity R hC hopen Q E hbaseline η hη hx).1
  have hid (x : Space (a + 2)) (hx : x ∈ U.region) :
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      U.scalar p (U.coordinate x) = amplitude p * Real.rpow (U.coordinate x).1 ((1 : ℚ) : ℝ) *
        stateFieldValue G (ordinary p) (X.value p (U.coordinate x).1 1) (U.coordinate x).2 := by
    dsimp only
    simp only [Rat.cast_one, Real.rpow_eq_pow, Real.rpow_one]
    simp only [X] at hvalue ⊢
    rw [hvalue]
    exact (preparedScaledContact_scalar_identity R hC hopen Q E hbaseline η hη hx).2
  obtain ⟨S, hS, _, _, D, hD⟩ := terminalRoomSubdivision_reg U X (fun _ => rfl) G rooms
    ordinary hord hcoef amplitude hamp 1 hid
  have hwhole (x : Space (a + 2)) (hx : x ∈ U.region) : x ∈ S.region := by
    let p : Space a := fun j => x (Fin.castAdd 2 j)
    let t := baseline p
    let θ := (U.coordinate x).1
    have ht : 0 < t := by
      have hmul : 0 < (1 + η) * t := (T.positive_clock x hx.1).trans hx.2.2.2
      exact (mul_pos_iff_of_pos_left (show 0 < 1 + η by linarith)).mp hmul
    have hθ : 0 < θ := U.positive_clock x hx
    have htime : (T.coordinate x).1 = t + θ := by
      dsimp only [t, θ, U, contactClockPiece, clockChangePiece, clockChangeCoordinate, signedClock]
      ring
    have hrelative : θ / t < η := by
      apply (div_lt_iff₀ ht).mpr
      have hupper : (T.coordinate x).1 < (1 + η) * t := hx.2.2.2
      rw [htime] at hupper
      nlinarith
    obtain ⟨k, hk⟩ := hcover x hx.1 t θ ht hθ htime hrelative
    rw [hS]
    refine ⟨hx, k, ?_⟩
    have hX : X.value p θ 1 = fun _ : Fin 1 => θ / t :=
      funext (contactClockProfiles_value baseline p θ 1)
    change complexify (stateProfileArguments (ordinary p) (X.value p θ 1) (U.coordinate x).2) ∈ _
    rw [hX]
    exact hk
  refine ⟨{
    count := D.count
    piece := D.piece
    subset := fun k x hx => (Eq.mp (congrArg (fun V : Set (Space (a + 2)) => x ∈ V) hS)
      (D.subset k hx)).1
    dense := fun p _ hz => D.dense p (hwhole _ hz) }, hD⟩

#print axioms preparedScaledContact_terminal_subdivisions_reg

end Hilbert16.ScalarSubdivision
