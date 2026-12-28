import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.NormalizedTerminalRestrictions
import Hilbert16.RegularSubdivision.Box.ReclockedUniformBoxes
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientScaleRadius
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchConstantFields
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.LargeRadiusNozeroBoxes
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedCriticalRadius
import Hilbert16.ScalarSubdivision.PreparedLargeRadiusDomains
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.UniformBoxRestriction
/-! # Terminal responses on actual large-radius critical regions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a m M q n : ℕ} {A : PolynomialFieldFamily d a}
    {P L : ScalarIdentityPiece A} {B : UniformBoxForm P} {θ : ℝ}

namespace RegularCriticalBranch

/-- Large-radius critical regions have actual terminal subdivisions in
the same fixed normalized preparation. The physical state cutoff is
chosen before the cells and fits both the Taylor disk and rational disk.
Source: 09-subdivision.tex:454–465,566–573. -/
theorem exists_largeRadiusTerminalResponse_reg (C : RegularCriticalBranch P B n θ)
    (hL : L.region ⊆ C.positiveCenterPiece.region)
    (hcoord : L.coordinate = C.positiveCenterPiece.coordinate)
    (hscalar : L.scalar = C.positiveCenterPiece.scalar)
    (R : RationalScalarData L M q) {ρ : ℝ} (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ L.region, R.numerator (clockBasePoint L x) ≠ 0)
    (hNbase : ∀ v ∈ D.base, R.numerator v ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ / 2 ∧
      ∀ (earlier : Fin m → Space (a + 1) → ℝ) (V : Set (Space (a + 1)))
        (hV : V ⊆ C.center.base) (hVD : V ⊆ D.base) (hdef : GloballySubanalytic V)
        (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
        (Q : PreparedFamily V (C.preparationData earlier)) (hR : R.DefinableOn V)
        (N : PreparedFamily V (D.normalizedData hN).preparationData)
        (E : RealComplexStrongUnits N.unit) (ε : ℝ), 0 < ε →
        ∃ T : ScalarIdentityPiece A,
          T.region = L.region ∩ C.preparedLargeRadiusRegion V δ r ∧
          T.coordinate = (preparedClockPiece L hdef hopen N).coordinate ∧
          T.scalar = (preparedClockPiece L hdef hopen N).scalar ∧
          ∃ F : ScalarPieceSubdivision T, ∀ k, RegBox (F.piece k) ε := by
  obtain ⟨r₀, hr₀, hroom₀, hboxes⟩ := C.exists_largeRadiusNozeroBox hδ
  let r := min (r₀ / 2) (ρ / 4)
  have hr : 0 < r := lt_min (half_pos hr₀) (by linarith [D.radius_positive])
  have hrr₀ : r ≤ r₀ := (min_le_left _ _).trans (by linarith)
  have hrρ : r ≤ ρ / 2 := (min_le_right _ _).trans (by linarith [D.radius_positive])
  refine ⟨r, hr, hrρ, ?_⟩
  intro earlier V hV hVD hdef hopen Q hR N E ε hε
  let U := L.region ∩ C.preparedLargeRadiusRegion V δ r
  have hUdef : GloballySubanalytic U :=
    L.region_definable.inter (C.preparedLargeRadiusRegion_definable hV hdef hopen δ r)
  have hUopen (p : Space a) : IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U} :=
    (L.region_fiber_open p).inter
      (C.preparedLargeRadiusRegion_fiber_open earlier hV hdef hopen Q δ r p)
  have hUC : U ⊆ C.positiveCenterPiece.region := fun _ hx => hL hx.1
  obtain ⟨F₀, horder, _, _, _⟩ := hboxes U hUC hUopen hUdef (by
    intro x hx
    rw [← C.positiveCenterPiece_clockBasePoint x]
    refine ⟨⟨hV hx.2.1.2, hx.2.2.1.le, fun j hj => ?_⟩,
      hx.2.2.2.2.trans_le hrr₀⟩
    exact (hx.2.2.2.1 j hj).trans (by linarith))
  let S := restrictScalarPiece L U (fun _ hx => hx.1) hUopen hUdef
  let F : UniformBoxForm S := UniformBoxForm.restrictTo F₀ (fun _ hx => hx) hcoord hscalar
  have hstate (x : Space (a + 2)) (hx : x ∈ S.region) : |(S.coordinate x).2| < r := by
    change |(L.coordinate x).2| < r
    rw [hcoord]
    exact hx.2.2.2.2
  obtain ⟨G, hG⟩ := D.normalized_first_order_terminal_restriction_reg hN hNbase
    (S := S) (fun _ hx => hx.1) rfl rfl F (by change F₀.order ≤ 1; omega)
    hr hrρ hstate hdef hopen hVD hR N E hε
  let T := preparedClockPiece S hdef hopen N
  refine ⟨T, ?_, rfl, rfl, G, hG⟩
  ext x
  change (x ∈ U ∧ clockBasePoint S x ∈ V) ↔ x ∈ U
  constructor
  · exact fun hx => hx.1
  · intro hx
    refine ⟨hx, ?_⟩
    rw [clockBasePoint_eq_of_coordinate_eq (show S.coordinate = C.positiveCenterPiece.coordinate from hcoord)]
    exact hx.2.1.2

end RegularCriticalBranch

#print axioms RegularCriticalBranch.exists_largeRadiusTerminalResponse_reg

end Hilbert16.ScalarSubdivision
