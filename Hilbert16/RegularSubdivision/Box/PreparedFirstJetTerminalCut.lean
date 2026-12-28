import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.FiniteTerminalUnions
import Hilbert16.RegularSubdivision.Box.SelectedPreparedScaledNozeroCut
import Hilbert16.RegularSubdivision.Box.SelectedPreparedScaledTerminalCut
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRationalJetRegularity
import Hilbert16.ScalarSubdivision.PreparedRationalSelectors
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledCoefficientRegularity
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Terminal cuts covering both normalized first-jet alternatives -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- A uniform normalized first-jet sum bound supplies the actual open
selectors and terminalizes all sufficiently small profiles. Both selectors
retain the same coefficient preparation; their final profile tolerances
are combined after the finite terminal rooms have been fixed.
Source: 09-subdivision.tex:355–401. -/
theorem exists_preparedFirstJetTerminalCut_reg {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (hR : R.DefinableOn C) (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {B ρ₀ : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    (hs : ∀ x ∈ preparedClockRegion P C, |(P.coordinate x).2| ≤ ρ₀)
    {K₀ : Set (Space ((M + 1) + (q + 1) + 1))} (hK₀ : IsCompact K₀)
    (hregular : ∀ v ∈ K₀, rationalStateDenominator M q (complexify v) ≠ 0)
    (hactual : ∀ x ∈ P.region, R.coefficientState x ∈ K₀)
    {c : ℝ} (hc : 0 < c)
    (hsum : ∀ x ∈ preparedClockRegion P C, c ≤ |R.rationalValue x| + |R.rationalStateDerivative x|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ S : ScalarIdentityPiece A,
      S.region ⊆ preparedClockRegion P C ∧
      S.coordinate = (preparedClockPiece P hC hopen Q).coordinate ∧
      S.scalar = (preparedClockPiece P hC hopen Q).scalar ∧
      (∀ x ∈ preparedClockRegion P C,
        ‖(preparedScaledProfiles R Q).value (fun j => x (Fin.castAdd 2 j))
          ((preparedClockPiece P hC hopen Q).coordinate x).1 1‖ < δ → x ∈ S.region) ∧
      ∃ D : ScalarPieceSubdivision S, ∀ j, RegBox (D.piece j) ε := by
  let ν := c / 3
  have hν : 0 < ν := by dsimp only [ν]; positivity
  let P₀ := preparedRationalSelectorPiece R hC hopen hR Q ν false
  let P₁ := preparedRationalSelectorPiece R hC hopen hR Q ν true
  let R₀ := preparedRationalSelectorData R hC hopen hR Q ν false
  let R₁ := preparedRationalSelectorData R hC hopen hR Q ν true
  have hm₀ (x : Space (a + 2)) (hx : x ∈ preparedClockRegion P₀ C) :
      ν ≤ |R₀.rationalValue x| := hx.1.2.le
  have hm₁ (x : Space (a + 2)) (hx : x ∈ preparedClockRegion P₁ C) :
      ν ≤ |R₁.rationalStateDerivative x| := hx.1.2.le
  obtain ⟨δ₀, hδ₀, hδ₀ε, S₀, hS₀, _hcoord₀, _hscalar₀, D₀, hD₀⟩ :=
    exists_selectedPreparedScaledNozeroTerminalCut_reg R₀ hC hopen Q E hB hb
      (fun x hx => hs x hx.1.1) hK₀ hregular (fun x hx => hactual x hx.1.1) hν hm₀ hε
  obtain ⟨δ₁, hδ₁, _hδ₁ε, S₁, hS₁, _hcoord₁, _hscalar₁, hcover₁, D₁, hD₁⟩ :=
    exists_selectedPreparedScaledTerminalCut_reg R₁ hC hopen Q E hB hb
      (fun x hx => hs x hx.1.1) hK₀ hregular (fun x hx => hactual x hx.1.1) hν hm₁ hε
  let T := preparedClockPiece P hC hopen Q
  let pieces : Fin 2 → ScalarIdentityPiece A := ![S₀, S₁]
  have hsub₀ : S₀.region ⊆ T.region := by
    intro x hx
    have hx' : x ∈ preparedClockRegion P₀ C ∧
        ‖(preparedScaledProfiles R₀ Q).value (fun j => x (Fin.castAdd 2 j))
          ((preparedClockPiece P₀ hC hopen Q).coordinate x).1 1‖ < δ₀ :=
      Eq.mp (congrArg (fun U : Set (Space (a + 2)) => x ∈ U) hS₀) hx
    exact hx'.1.1.1
  have hsub₁ : S₁.region ⊆ T.region := fun x hx => (hS₁ hx).1.1
  have hsub : ∀ j, (pieces j).region ⊆ T.region := by
    intro j
    fin_cases j
    · exact hsub₀
    · exact hsub₁
  let D : (j : Fin 2) → ScalarPieceSubdivision (pieces j) :=
    Fin.cases D₀ (Fin.cases D₁ (fun j => Fin.elim0 j))
  have hD : ∀ j k, RegBox ((D j).piece k) ε := by
    intro j k
    fin_cases j
    · exact hD₀ k
    · exact hD₁ k
  obtain ⟨S, hS, hcoord, hscalar, F, hF⟩ := exists_terminalPieceUnion_reg T pieces hsub
    (fun V => RegBox V ε) D hD
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, (min_le_left _ _).trans hδ₀ε,
    S, ?_, hcoord, hscalar, ?_, F, hF⟩
  · intro x hx
    obtain ⟨j, hj⟩ := Eq.mp (congrArg (fun U : Set (Space (a + 2)) => x ∈ U) hS) hx
    exact hsub j hj
  · intro x hx hsmall
    have hgap : ν + ν < c := by dsimp only [ν]; linarith
    rcases preparedRationalSelectorRegions_cover R hgap hx (hsum x hx) with h₀ | h₁
    · have hx₀ : x ∈ S₀.region :=
        Eq.mpr (congrArg (fun U : Set (Space (a + 2)) => x ∈ U) hS₀)
          ⟨⟨h₀, hx.2⟩, hsmall.trans_le (min_le_left _ _)⟩
      exact Eq.mpr (congrArg (fun U : Set (Space (a + 2)) => x ∈ U) hS) ⟨0, hx₀⟩
    · have hx₁ := hcover₁ x ⟨h₁, hx.2⟩ (hsmall.trans_le (min_le_right _ _))
      exact Eq.mpr (congrArg (fun U : Set (Space (a + 2)) => x ∈ U) hS) ⟨1, hx₁⟩

#print axioms exists_preparedFirstJetTerminalCut_reg

end Hilbert16.ScalarSubdivision
