import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedFarEstimates
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleDirections
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleExtraction
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.PreparedRatioProfiles
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DirectionalContactSubdivision
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedPoleDirections
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.SmallTimeArguments
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TimeContactSelection
/-! # Contact coverage including bounded pure pole-direction arguments -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (argumentCube parameterBase GloballySubanalyticOn)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- The old preparation arguments followed by both pure coordinates of
each normalized pole direction. Source: 09-subdivision.tex:69–76,115–146. -/
def PreparedPoleBand_w.contactCoefficient (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count) :
    Fin ((E.preparation.prepared c).argumentCount + (F.degree j.val + F.degree j.val)) →
      Space a → ℝ :=
  let Q := E.preparation.prepared c
  Fin.append Q.argumentCoefficient
    (Fin.append (fun k => Q.coefficient (poleBandDirectionSlot_w f F j m k false))
      (fun k => Q.coefficient (poleBandDirectionSlot_w f F j m k true)))

def PreparedPoleBand_w.contactPower (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count) :
    Fin ((E.preparation.prepared c).argumentCount + (F.degree j.val + F.degree j.val)) → ℚ :=
  let Q := E.preparation.prepared c
  Fin.append Q.argumentExponent
    (Fin.append (fun k => Q.exponent (poleBandDirectionSlot_w f F j m k false))
      (fun k => Q.exponent (poleBandDirectionSlot_w f F j m k true)))

theorem PreparedPoleBand_w.contactCoefficient_definable
    (E : PreparedPoleBand_w f F j i earlier) (c : Fin E.preparation.count)
    (k : Fin ((E.preparation.prepared c).argumentCount + (F.degree j.val + F.degree j.val))) :
    GloballySubanalyticOn (parameterBase (E.preparation.cell c)) (E.contactCoefficient c k) := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simpa only [PreparedPoleBand_w.contactCoefficient, Fin.append_left] using
      (E.preparation.prepared c).argumentDefinable k
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [PreparedPoleBand_w.contactCoefficient, Fin.append_right, Fin.append_left] using
        (E.preparation.prepared c).coefficientDefinable (poleBandDirectionSlot_w f F j m k false)
    · simpa only [PreparedPoleBand_w.contactCoefficient, Fin.append_right] using
        (E.preparation.prepared c).coefficientDefinable (poleBandDirectionSlot_w f F j m k true)

/-- The common bound is fixed before selecting either contact widths
or all-small tolerances, and includes dormant zero direction coordinates. -/
theorem PreparedPoleBand_w.contactArguments_bound (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (c : OpenStratifiedClockCell E.preparation) k x,
      x ∈ preparedClockRegion P (E.preparation.cell c.val) →
      timeArgumentWeight
        (preparedClockPiece P (E.preparation.definableCell c.val) c.property
          (E.preparation.prepared c.val))
        (E.contactCoefficient c.val k) (E.contactPower c.val k) x ≤ K := by
  obtain ⟨K, hK, hb⟩ := E.direction_pure_bound P
  refine ⟨K, hK, fun c k x hx => ?_⟩
  let Q := E.preparation.prepared c.val
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property Q
  have hdir (k : Fin (F.degree j.val)) (imaginary : Bool) :
      timeArgumentWeight T (Q.coefficient (poleBandDirectionSlot_w f F j m k imaginary))
        (Q.exponent (poleBandDirectionSlot_w f F j m k imaginary)) x ≤ K := by
    have hpow : 0 < Real.rpow (T.coordinate x).1
        (Q.exponent (poleBandDirectionSlot_w f F j m k imaginary) : ℝ) :=
      Real.rpow_pos_of_pos (T.positive_clock x hx) _
    have h := hb c k imaginary x hx
    change |Q.coefficient (poleBandDirectionSlot_w f F j m k imaginary)
      (fun l => x (Fin.castAdd 2 l)) * Real.rpow (T.coordinate x).1
        (Q.exponent (poleBandDirectionSlot_w f F j m k imaginary) : ℝ)| ≤ K at h
    simpa only [timeArgumentWeight, abs_mul, abs_of_pos hpow] using h
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [PreparedPoleBand_w.contactCoefficient, PreparedPoleBand_w.contactPower, Fin.append_left]
    have harg := preparedClockPiece_bounded_arguments P
      (E.preparation.definableCell c.val) c.property Q x hx k
    have hpow : 0 < Real.rpow (T.coordinate x).1 (Q.argumentExponent k : ℝ) :=
      Real.rpow_pos_of_pos (T.positive_clock x hx) _
    change |Q.argumentCoefficient k (fun l => x (Fin.castAdd 2 l)) *
      Real.rpow (T.coordinate x).1 (Q.argumentExponent k : ℝ)| ≤ 1 at harg
    exact (show timeArgumentWeight T (Q.argumentCoefficient k) (Q.argumentExponent k) x ≤ 1 by
      simpa only [timeArgumentWeight, abs_mul, abs_of_pos hpow] using harg).trans hK
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [PreparedPoleBand_w.contactCoefficient, PreparedPoleBand_w.contactPower,
        Fin.append_right, Fin.append_left] using hdir k false
    · simpa only [PreparedPoleBand_w.contactCoefficient, PreparedPoleBand_w.contactPower,
        Fin.append_right] using hdir k true

/-- Contact subdivision simultaneously treats every old preparation
argument and both bounded pure pole-direction coordinates. Zero powers
remain ordinary parameters. The physical charts and frontiers are actual.
Source: 09-subdivision.tex:69–76,115–146,180–194. -/
theorem directionalContactSubdivision_w (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
      (E.preparation.prepared c.val)
    ∃ D : ScalarPieceSubdivision T, ∀ k,
      ((D.piece k).coordinate = T.coordinate ∧ (D.piece k).scalar = T.scalar ∧
        ∀ x ∈ (D.piece k).region, ∀ l, E.contactPower c.val l ≠ 0 →
          timeArgumentWeight T (E.contactCoefficient c.val l) (E.contactPower c.val l) x < δ) ∨
      ∃ l s, E.contactPower c.val l ≠ 0 ∧ 0 < s ∧ D.piece k = pureTimeContactPiece T
        (E.contactCoefficient_definable c.val l) (E.contactPower c.val l) s η := by
  dsimp only
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
    (E.preparation.prepared c.val)
  have hbase : ∀ x ∈ T.region,
      (fun k => x (Fin.castAdd 2 k)) ∈ parameterBase (E.preparation.cell c.val) := by
    intro x hx
    refine ⟨(P.coordinate x).1, ?_⟩
    simpa only [clockBasePoint_eq] using hx.2
  obtain ⟨K, hK, hb⟩ := E.contactArguments_bound P
  exact timeContactSubdivision_with_zero_powers T (E.contactCoefficient_definable c.val)
    hbase (E.contactPower c.val) hδ (zero_lt_one.trans_le hK) hη (hb c)

#print axioms PreparedPoleBand_w.contactCoefficient_definable
#print axioms PreparedPoleBand_w.contactArguments_bound
#print axioms directionalContactSubdivision_w

end Hilbert16.ScalarSubdivision
