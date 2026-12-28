import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockContinuity
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.PreparedStateScaling
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Actual open outer monomial domains in the prepared clock -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily)

variable {d a N : ℕ} {A : PolynomialFieldFamily d a}
  {V : Set (Space (a + 1))} {f : Fin N → Space (a + 1) → ℝ}

variable (P : ScalarIdentityPiece A) (hV : GloballySubanalytic V)
  (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
  (Q : PreparedFamily V f) (i : Fin N)

include hV hopen in
/-- Definability of a prepared scale also includes its zero-coefficient
cells; no state scaling or division is used. -/
theorem preparedScaleValue_definable :
    GloballySubanalyticOn (preparedClockRegion P V) (preparedScaleValue P Q i) := by
  let T := preparedClockPiece P hV hopen Q
  have ht : GloballySubanalyticOn T.region (fun x => (T.coordinate x).1) := by
    simpa using T.coordinate_definable 0
  have h := globallySubanalyticOn_mul (preparedClockCoefficient_definable P hV hopen Q i)
    (globallySubanalyticOn_rpow_rat ht (fun x hx => (T.positive_clock x hx).le) (Q.exponent i))
  exact h

def preparedOuterRegion (H δ : ℝ) : Set (Space (a + 2)) :=
  {x | x ∈ preparedClockRegion P V ∧ 0 < (P.coordinate x).2 ∧
    H * preparedScaleValue P Q i x < (P.coordinate x).2 ∧ (P.coordinate x).2 < δ}

include hV hopen in
theorem preparedOuterRegion_definable (H δ : ℝ) :
    GloballySubanalytic (preparedOuterRegion P Q i H δ) := by
  let T := preparedClockPiece P hV hopen Q
  have hu : GloballySubanalyticOn T.region (fun x => (P.coordinate x).2) := by
    exact globallySubanalyticOn_mono (by simpa using P.coordinate_definable 1)
      T.region_definable (fun _ hx => hx.1)
  have hc (c : ℝ) : GloballySubanalyticOn T.region (fun _ => c) := by
    simpa using globallySubanalytic_polynomialGraphOn T.region_definable (MvPolynomial.C c)
  have h := ((globallySubanalytic_lt (hc 0) hu).inter
    (globallySubanalytic_lt (globallySubanalyticOn_const_mul
      (preparedScaleValue_definable P hV hopen Q i) H) hu)).inter
      (globallySubanalytic_lt hu (hc δ))
  convert h using 1
  ext x
  change (_ ∧ _ ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ (_ ∧ _)) ∧ (_ ∧ _)
  tauto

include hV hopen in
theorem preparedOuterRegion_fiber_open (H δ : ℝ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ preparedOuterRegion P Q i H δ} := by
  let T := preparedClockPiece P hV hopen Q
  have hc (c : ℝ) (p : Space a) : ContinuousOn (fun _ : Plane => c)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ T.region} := continuousOn_const
  have hu (p : Space a) : ContinuousOn
      (fun z : Plane => (P.coordinate (Fin.append p (planeCoordinates z))).2)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ T.region} :=
    fun z hz => (P.coordinate_analytic p z hz.1).continuousAt.snd.continuousWithinAt
  have hs (p : Space a) : ContinuousOn
      (fun z : Plane => preparedScaleValue P Q i (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ T.region} := by
    apply (preparedClockScale_continuous P hV hopen Q i p).congr
    intro z _
    simp only [preparedScaleValue, Fin.append_left]
  have h := ((scalarComparison_fiber_open T (fun _ => 0) (fun x => (P.coordinate x).2)
    (hc 0) hu p).inter (scalarComparison_fiber_open T
      (fun x => H * preparedScaleValue P Q i x) (fun x => (P.coordinate x).2)
      (fun p => continuousOn_const.mul (hs p)) hu p)).inter
    (scalarComparison_fiber_open T (fun x => (P.coordinate x).2) (fun _ => δ) hu (hc δ) p)
  convert h using 1
  ext z
  change (_ ∧ _ ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ (_ ∧ _)) ∧ (_ ∧ _)
  tauto

def preparedOuterPiece (H δ : ℝ) : ScalarIdentityPiece A :=
  restrictScalarPiece (preparedClockPiece P hV hopen Q) (preparedOuterRegion P Q i H δ)
    (fun _ hx => hx.1) (preparedOuterRegion_fiber_open P hV hopen Q i H δ)
    (preparedOuterRegion_definable P hV hopen Q i H δ)

theorem preparedOuterPiece_state (H δ : ℝ) (x : Space (a + 2)) :
    ((preparedOuterPiece P hV hopen Q i H δ).coordinate x).2 = (P.coordinate x).2 := rfl

/-- The outer chart changes only the clock, retaining its complete
Euler multiplier in the actual physical scalar identity.
Source: 09-subdivision.tex:433–477. -/
theorem preparedOuterPiece_scalar_actual (H δ : ℝ) (x : Space (a + 2)) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let T := preparedOuterPiece P hV hopen Q i H δ
    T.scalar p (T.coordinate x) = preparedEulerMultiplier P Q x * P.scalar p (P.coordinate x) := by
  exact clockChangePiece_scalar P Q.center Q.sideSign (preparedClockDomain P hV hopen Q)
    (fun j => x (Fin.castAdd 2 j)) (P.coordinate x)

#print axioms preparedScaleValue_definable
#print axioms preparedOuterRegion_definable
#print axioms preparedOuterRegion_fiber_open
#print axioms preparedOuterPiece
#print axioms preparedOuterPiece_scalar_actual

end Hilbert16.ScalarSubdivision
