import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.RationalNozeroTerminalCut
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.PreparedRationalProfileData
import Hilbert16.ScalarSubdivision.PreparedRationalTimeProfiles
import Hilbert16.ScalarSubdivision.PreparedScaledNozeroBaselines
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaleClockStrongUnits
import Hilbert16.ScalarSubdivision.ScaledCoefficientRegularity
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StatePureArgumentSplit
import Hilbert16.ScalarSubdivision.TimeProfileSmallCuts
/-! # Actual terminal nozero cuts of selected normalized rational fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic GloballySubanalyticOn)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- A selected normalized nozero field admits an actual profile-small
physical cut with finitely many terminal boxes. The first cut fixes a
compact regular nozero baseline; the final cut follows the analytic room
and nonvanishing choices. Source: 09-subdivision.tex:367–401. -/
theorem exists_selectedPreparedScaledNozeroTerminalCut_reg {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {B ρ : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    (hs : ∀ x ∈ preparedClockRegion P C, |(P.coordinate x).2| ≤ ρ)
    {K₀ : Set (Space ((M + 1) + (q + 1) + 1))} (hK₀ : IsCompact K₀)
    (hregular : ∀ v ∈ K₀, rationalStateDenominator M q (complexify v) ≠ 0)
    (hactual : ∀ x ∈ P.region, R.coefficientState x ∈ K₀)
    {ν : ℝ} (hν : 0 < ν)
    (hratio : ∀ x ∈ preparedClockRegion P C,
      ν ≤ |(R.numerator (clockBasePoint P x)).eval (P.coordinate x).2 /
        (R.denominator (clockBasePoint P x)).eval (P.coordinate x).2|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ S : ScalarIdentityPiece A,
      S.region = {x | x ∈ preparedClockRegion P C ∧
        ‖(preparedScaledProfiles R Q).value (fun j => x (Fin.castAdd 2 j))
          ((preparedClockPiece P hC hopen Q).coordinate x).1 1‖ < δ} ∧
      S.coordinate = (preparedClockPiece P hC hopen Q).coordinate ∧
      S.scalar = (preparedClockPiece P hC hopen Q).scalar ∧
      ∃ D : ScalarPieceSubdivision S, ∀ j, RegBox (D.piece j) ε := by
  obtain ⟨δ₀, hδ₀, hK, hKU, hgood⟩ :=
    preparedScaled_nozero_baseline R hC hopen Q E hB hb hs hK₀ hregular hactual hν hratio
  let T := preparedClockPiece P hC hopen Q
  let X := preparedScaledProfiles R Q
  let ordinary := preparedScaledOrdinary R Q
  let r := scaledPreparedPowers R Q
  let K := closure ((fun x : Space (a + 2) =>
    (ordinary (fun j => x (Fin.castAdd 2 j)), (P.coordinate x).2)) ''
      {x | x ∈ preparedClockRegion P C ∧
        ‖X.value (fun j => x (Fin.castAdd 2 j)) (T.coordinate x).1 1‖ < δ₀})
  have hcoefficient : ∀ k : Fin X.count, GloballySubanalyticOn T.region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))) :=
    preparedScaledProfiles_coefficient_definable R hC Q
  let S₀ := timeProfileSmallPiece T X hcoefficient δ₀ hδ₀
  have hsub : S₀.region ⊆ preparedClockRegion P C := fun _ hx => hx.1
  have hcoef₀ : ∀ k : Fin X.count, GloballySubanalyticOn S₀.region
      (fun x => X.coefficient k (fun j => x (Fin.castAdd 2 j))) :=
    timeProfileSmallPiece_coefficient_definable T X hcoefficient δ₀ hδ₀
  have hordinary₀ (k) : GloballySubanalyticOn S₀.region
      (fun x => ordinary (fun j => x (Fin.castAdd 2 j)) k) :=
    globallySubanalyticOn_mono (preparedScaledOrdinary_definable R hC Q k) S₀.region_definable hsub
  have hbaseline (x : Space (a + 2)) (hx : x ∈ S₀.region) :
      (ordinary (fun j => x (Fin.castAdd 2 j)), (S₀.coordinate x).2) ∈ K := by
    apply subset_closure
    exact ⟨x, (timeProfileSmallPiece_mem_iff T X hcoefficient δ₀ hδ₀ x).mp hx, rfl⟩
  obtain ⟨δ₁, hδ₁, hδε, D, hD⟩ := exists_rationalNozeroTerminalCut_reg S₀ X (fun _ => rfl) M q
    (preparedRationalSplit_domain_open E.scaleClockQuotient r)
    (preparedRationalSplitMap E.scaleClockQuotient Q.side r)
    (preparedRationalSplitMap_analytic E.scaleClockQuotient Q.side r)
    (fun x => preparedRationalRealMap (scaleClockUnitFamily Q.unit) Q.side (statePureArgumentMap r x))
    (preparedRationalSplitMap_real E.scaleClockQuotient Q.side r) hK hKU
    (fun v hv => (hgood v hv).1) (fun v hv => (hgood v hv).2)
    ordinary hordinary₀ hcoef₀ hbaseline (preparedScaledAmplitude R Q)
    (fun x hx => (preparedScaledSplit_scalar_identity R hC hopen Q E (hsub hx)).1)
    (preparedScaledPower R Q)
    (fun x hx => (preparedScaledSplit_scalar_identity R hC hopen Q E (hsub hx)).2) hε
  let S₁ := timeProfileSmallPiece S₀ X hcoef₀ δ₁ hδ₁
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, (min_le_right _ _).trans hδε, S₁, ?_, rfl, rfl, D, hD⟩
  ext x
  constructor
  · intro hx
    have hx₁ := (timeProfileSmallPiece_mem_iff S₀ X hcoef₀ δ₁ hδ₁ x).mp hx
    have hx₀ := (timeProfileSmallPiece_mem_iff T X hcoefficient δ₀ hδ₀ x).mp hx₁.1
    exact ⟨hx₀.1, lt_min hx₀.2 hx₁.2⟩
  · rintro ⟨hx, hsmall⟩
    have hm := lt_min_iff.mp hsmall
    exact (timeProfileSmallPiece_mem_iff S₀ X hcoef₀ δ₁ hδ₁ x).mpr
      ⟨(timeProfileSmallPiece_mem_iff T X hcoefficient δ₀ hδ₀ x).mpr ⟨hx, hm.1⟩, hm.2⟩

#print axioms exists_selectedPreparedScaledNozeroTerminalCut_reg

end Hilbert16.ScalarSubdivision
