import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRationalJetRegularity
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Open physical selection of normalized zeroth and first rational jets -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic GloballySubanalyticOn)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

def firstRationalJet (R : ScaledRationalScalarData P M q) (first : Bool) :
    Space (a + 2) → ℝ :=
  if first then R.rationalStateDerivative else R.rationalValue

def preparedRationalSelectorRegion (R : ScaledRationalScalarData P M q)
    (C : Set (Space (a + 1))) (ν : ℝ) (first : Bool) : Set (Space (a + 2)) :=
  {x | x ∈ preparedClockRegion P C ∧ ν < |firstRationalJet R first x|}

theorem preparedRationalSelectorRegion_definable {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (hR : R.DefinableOn C) (Q : PreparedFamily C R.preparationData) (ν : ℝ) (first : Bool) :
    GloballySubanalytic (preparedRationalSelectorRegion R C ν first) := by
  have h := preparedScaledRationalJets_regular R hC hopen hR Q
  have hjet : GloballySubanalyticOn (preparedClockRegion P C) (firstRationalJet R first) := by
    cases first
    · exact h.1
    · exact h.2.1
  have hc : GloballySubanalyticOn (preparedClockRegion P C) (fun _ => ν) := by
    simpa using globallySubanalytic_polynomialGraphOn
      (globallySubanalyticOn_domain h.1) (MvPolynomial.C ν)
  exact globallySubanalytic_lt hc (globallySubanalyticOn_abs hjet)

theorem preparedRationalSelectorRegion_fiber_open {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (hR : R.DefinableOn C) (Q : PreparedFamily C R.preparationData)
    (ν : ℝ) (first : Bool) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈
      preparedRationalSelectorRegion R C ν first} := by
  have h := preparedScaledRationalJets_regular R hC hopen hR Q
  have hc : ∀ p : Space a, ContinuousOn
      (fun z : Plane => |firstRationalJet R first (Fin.append p (planeCoordinates z))|)
      {z | Fin.append p (planeCoordinates z) ∈ preparedClockRegion P C} := by
    cases first
    · exact fun p => (h.2.2.1 p).abs
    · exact fun p => (h.2.2.2 p).abs
  exact scalarComparison_fiber_open (preparedClockPiece P hC hopen Q)
    (fun _ => ν) (fun x => |firstRationalJet R first x|) (fun _ => continuousOn_const) hc p

def preparedRationalSelectorPiece {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (hR : R.DefinableOn C) (Q : PreparedFamily C R.preparationData)
    (ν : ℝ) (first : Bool) : ScalarIdentityPiece A :=
  restrictScalarPiece P (preparedRationalSelectorRegion R C ν first) (fun _ hx => hx.1.1)
    (preparedRationalSelectorRegion_fiber_open R hC hopen hR Q ν first)
    (preparedRationalSelectorRegion_definable R hC hopen hR Q ν first)

def preparedRationalSelectorData {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (hR : R.DefinableOn C) (Q : PreparedFamily C R.preparationData)
    (ν : ℝ) (first : Bool) :
    ScaledRationalScalarData (preparedRationalSelectorPiece R hC hopen hR Q ν first) M q :=
  R.restrict (preparedRationalSelectorRegion R C ν first) (fun _ hx => hx.1.1)
    (preparedRationalSelectorRegion_fiber_open R hC hopen hR Q ν first)
    (preparedRationalSelectorRegion_definable R hC hopen hR Q ν first)

theorem preparedRationalSelectorData_preparationData {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (hR : R.DefinableOn C) (Q : PreparedFamily C R.preparationData) (ν : ℝ) (first : Bool) :
    (preparedRationalSelectorData R hC hopen hR Q ν first).preparationData = R.preparationData := rfl

/-- Strict overlapping selectors cover every point with a first-jet sum
larger than their combined thresholds, including all threshold equality
points. Source: 09-subdivision.tex:355–401. -/
theorem preparedRationalSelectorRegions_cover {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) {ν₀ ν₁ c : ℝ} (hgap : ν₀ + ν₁ < c)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C)
    (hsum : c ≤ |R.rationalValue x| + |R.rationalStateDerivative x|) :
    x ∈ preparedRationalSelectorRegion R C ν₀ false ∨
      x ∈ preparedRationalSelectorRegion R C ν₁ true := by
  by_cases h₀ : ν₀ < |R.rationalValue x|
  · exact Or.inl ⟨hx, h₀⟩
  · exact Or.inr ⟨hx, by change ν₁ < |R.rationalStateDerivative x|; linarith [not_lt.mp h₀]⟩

/-- The actual open selectors form a finite physical subdivision of the
entire prepared piece under a uniform first-jet sum bound.
Source: 09-subdivision.tex:355–401. -/
def preparedRationalSelectorSubdivision {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (hR : R.DefinableOn C) (Q : PreparedFamily C R.preparationData)
    {ν₀ ν₁ c : ℝ} (hgap : ν₀ + ν₁ < c)
    (hsum : ∀ x ∈ preparedClockRegion P C, c ≤ |R.rationalValue x| + |R.rationalStateDerivative x|) :
    ScalarPieceSubdivision (preparedClockPiece P hC hopen Q) where
  count := 2
  piece := ![preparedRationalSelectorPiece R hC hopen hR Q ν₀ false,
    preparedRationalSelectorPiece R hC hopen hR Q ν₁ true]
  subset := by
    intro k x hx
    fin_cases k <;> exact hx.1
  dense := by
    intro p z hz
    rcases preparedRationalSelectorRegions_cover R hgap hz (hsum _ hz) with h₀ | h₁
    · exact mem_iUnion.mpr ⟨0, subset_closure h₀⟩
    · exact mem_iUnion.mpr ⟨1, subset_closure h₁⟩

#print axioms preparedRationalSelectorRegion_definable
#print axioms preparedRationalSelectorRegion_fiber_open
#print axioms preparedRationalSelectorData
#print axioms preparedRationalSelectorRegions_cover
#print axioms preparedRationalSelectorSubdivision

end Hilbert16.ScalarSubdivision
