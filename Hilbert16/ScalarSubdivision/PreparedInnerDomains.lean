import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.ClockChangeAfterScaling
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockContinuity
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.PreparedStateScaling
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.ShiftedPureStateScaling
import Hilbert16.ScalarSubdivision.StateScaling
/-! # Actual open scale, slope and state cuts on prepared inner charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily parameterBase)

variable {d a N : ℕ} {A : PolynomialFieldFamily d a}
  {C : Set (Space (a + 1))} {f : Fin N → Space (a + 1) → ℝ}

variable (P : ScalarIdentityPiece A) (hC : GloballySubanalytic C)
  (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
  (Q : PreparedFamily C f) (i : Fin N)
  (hne : ∀ p ∈ parameterBase C, Q.coefficient i p ≠ 0)
  (k : Fin N) (n : ℕ)

def preparedInnerRegion (δ α H : ℝ) : Set (Space (a + 2)) :=
  {x | x ∈ preparedClockRegion P C ∧
    0 < preparedScaleValue P Q i x ∧ preparedScaleValue P Q i x < δ ∧
    |(Q.exponent i : ℝ) / preparedEulerLeading P Q i k n x| < α ∧
    |((stateScalingPiece P (PreparedFamily.clockScale Q i)
      (preparedStateScalingDomain P hC hopen Q i hne)).coordinate x).2| < H}

theorem preparedInnerRegion_definable (hf : GloballySubanalyticOn C (f k))
    (δ α H : ℝ) : GloballySubanalytic (preparedInnerRegion P hC hopen Q i hne k n δ α H) := by
  let D := preparedStateScalingDomain P hC hopen Q i hne
  let R := stateScalingPiece P (PreparedFamily.clockScale Q i) D
  have hc (c : ℝ) : GloballySubanalyticOn R.region (fun _ => c) := by
    simpa using globallySubanalytic_polynomialGraphOn R.region_definable (MvPolynomial.C c)
  have hs : GloballySubanalyticOn R.region (preparedScaleValue P Q i) := D.scale_definable
  have hratio := globallySubanalyticOn_abs (globallySubanalyticOn_div (hc (Q.exponent i : ℝ))
    (preparedEulerLeading_definable P hC hopen Q i k n hne hf))
  have hstate : GloballySubanalyticOn R.region (fun x => |(R.coordinate x).2|) :=
    globallySubanalyticOn_abs (by simpa using R.coordinate_definable 1)
  have h := (((globallySubanalytic_lt (hc 0) hs).inter
    (globallySubanalytic_lt hs (hc δ))).inter
      (globallySubanalytic_lt hratio (hc α))).inter (globallySubanalytic_lt hstate (hc H))
  convert h using 1
  ext x
  simp only [preparedInnerRegion, mem_setOf_eq, mem_inter_iff]
  change (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ (((_ ∧ _) ∧ (_ ∧ _)) ∧ (_ ∧ _)) ∧ (_ ∧ _)
  tauto

theorem preparedInnerRegion_fiber_open (hk : ∀ q ∈ C, f k q ≠ 0)
    (δ α H : ℝ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈
      preparedInnerRegion P hC hopen Q i hne k n δ α H} := by
  let D := preparedStateScalingDomain P hC hopen Q i hne
  let R := stateScalingPiece P (PreparedFamily.clockScale Q i) D
  have hc (c : ℝ) (p : Space a) : ContinuousOn (fun _ : Plane => c)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ R.region} := continuousOn_const
  have hs (p : Space a) : ContinuousOn
      (fun z : Plane => preparedScaleValue P Q i (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ R.region} := by
    change ContinuousOn (fun z : Plane => preparedScaleValue P Q i (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ preparedClockRegion P C}
    apply (preparedClockScale_continuous P hC hopen Q i p).congr
    intro z _
    simp only [preparedScaleValue, Fin.append_left]
  have hratio (p : Space a) : ContinuousOn
      (fun z : Plane => |(Q.exponent i : ℝ) /
        preparedEulerLeading P Q i k n (Fin.append p (planeCoordinates z))|)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ R.region} :=
    ((hc (Q.exponent i : ℝ) p).div (preparedEulerLeading_continuous P hC hopen Q i k n p)
      (fun z hz => preparedEulerLeading_nonzero P hC hopen Q i k n hne hk hz)).abs
  have hstate (p : Space a) : ContinuousOn
      (fun z : Plane => |(R.coordinate (Fin.append p (planeCoordinates z))).2|)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ R.region} :=
    fun z hz => (R.coordinate_analytic p z hz).continuousAt.snd.abs.continuousWithinAt
  have h := (((scalarComparison_fiber_open R (fun _ => 0) (preparedScaleValue P Q i)
      (hc 0) hs p).inter
    (scalarComparison_fiber_open R (preparedScaleValue P Q i) (fun _ => δ) hs (hc δ) p)).inter
    (scalarComparison_fiber_open R (fun x => |(Q.exponent i : ℝ) /
      preparedEulerLeading P Q i k n x|) (fun _ => α) hratio (hc α) p)).inter
    (scalarComparison_fiber_open R (fun x => |(R.coordinate x).2|) (fun _ => H) hstate (hc H) p)
  convert h using 1
  ext z
  simp only [preparedInnerRegion, mem_setOf_eq, mem_inter_iff]
  change (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ (((_ ∧ _) ∧ (_ ∧ _)) ∧ (_ ∧ _)) ∧ (_ ∧ _)
  tauto

/-- These are genuine open physical restrictions, with their scale
regularity inherited from the actual prepared monomial.
Source: 09-subdivision.tex:461–510. -/
def preparedInnerScalingDomain (hf : GloballySubanalyticOn C (f k))
    (hk : ∀ q ∈ C, f k q ≠ 0) (δ α H : ℝ) :
    StateScalingDomain P (PreparedFamily.clockScale Q i) where
  region := preparedInnerRegion P hC hopen Q i hne k n δ α H
  subset := fun _ hx => hx.1.1
  fiber_open := preparedInnerRegion_fiber_open P hC hopen Q i hne k n hk δ α H
  definable := preparedInnerRegion_definable P hC hopen Q i hne k n hf δ α H
  scale_analytic p z hz := (preparedStateScalingDomain P hC hopen Q i hne).scale_analytic p z hz.1
  scale_definable := globallySubanalyticOn_mono
    (preparedStateScalingDomain P hC hopen Q i hne).scale_definable
    (preparedInnerRegion_definable P hC hopen Q i hne k n hf δ α H) (fun _ hx => hx.1)
  scale_nonzero x hx := (preparedStateScalingDomain P hC hopen Q i hne).scale_nonzero x hx.1

def preparedInnerPiece (hf : GloballySubanalyticOn C (f k))
    (hk : ∀ q ∈ C, f k q ≠ 0) (δ α H : ℝ) : ScalarIdentityPiece A :=
  let D := preparedInnerScalingDomain P hC hopen Q i hne k n hf hk δ α H
  clockChangePiece (stateScalingPiece P (PreparedFamily.clockScale Q i) D) Q.center Q.sideSign
    (clockChangeDomain_afterStateScaling _ D Q.center Q.side
      (preparedClockDomain P hC hopen Q) (fun _ hx => hx.1))

theorem preparedInnerPiece_coordinate (hf : GloballySubanalyticOn C (f k))
    (hk : ∀ q ∈ C, f k q ≠ 0) (δ α H : ℝ)
    {x : Space (a + 2)} (hx : x ∈ preparedInnerRegion P hC hopen Q i hne k n δ α H) :
    (preparedInnerPiece P hC hopen Q i hne k n hf hk δ α H).coordinate x =
      (((preparedClockPiece P hC hopen Q).coordinate x).1,
        (P.coordinate x).2 / PreparedFamily.pureRepresentative Q i (clockBasePoint P x)) := by
  rw [PreparedFamily.pureRepresentative_eq_clockScale Q i hx.1.2]
  simp only [clockBasePoint_eq, Fin.init_snoc, Fin.snoc_last]
  rfl

theorem preparedInnerPiece_scalar_actual (hf : GloballySubanalyticOn C (f k))
    (hk : ∀ q ∈ C, f k q ≠ 0) (δ α H : ℝ)
    {x : Space (a + 2)} (hx : x ∈ preparedInnerRegion P hC hopen Q i hne k n δ α H) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let R := preparedInnerPiece P hC hopen Q i hne k n hf hk δ α H
    R.scalar p (R.coordinate x) =
      preparedEulerMultiplier P Q x * P.scalar p (P.coordinate x) /
        preparedScaleValue P Q i x - (Q.exponent i : ℝ) * (R.coordinate x).2 := by
  let D := preparedInnerScalingDomain P hC hopen Q i hne k n hf hk δ α H
  have h := clockChange_afterStateScaling_scalar (PreparedFamily.clockScale Q i) D
    Q.center Q.sideSign (preparedClockDomain P hC hopen Q) (fun _ hx => hx.1) hx
  have hp : (fun j => x (Fin.castAdd 2 j)) ∈ parameterBase C :=
    ⟨(P.coordinate x).1, by simpa only [clockBasePoint_eq] using hx.1.2⟩
  dsimp only at h
  have hlog : ((P.coordinate x).1 - Q.center (fun j => x (Fin.castAdd 2 j))) *
      deriv (PreparedFamily.clockScale Q i (fun j => x (Fin.castAdd 2 j))) (P.coordinate x).1 /
        PreparedFamily.clockScale Q i (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 =
      (Q.exponent i : ℝ) :=
    shiftedPureScale_logarithmic_derivative (Q.coefficient i) Q.center Q.side (Q.exponent i)
      _ (hne _ hp) ((preparedClockDomain P hC hopen Q).positive_clock x hx.1)
  rw [hlog] at h
  exact h

#print axioms preparedInnerRegion_definable
#print axioms preparedInnerRegion_fiber_open
#print axioms preparedInnerScalingDomain
#print axioms preparedInnerPiece
#print axioms preparedInnerPiece_coordinate
#print axioms preparedInnerPiece_scalar_actual

end Hilbert16.ScalarSubdivision
