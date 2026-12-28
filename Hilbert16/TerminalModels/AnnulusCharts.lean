import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.ProfileRegularity
import Hilbert16.ScalarSubdivision.ResonantWeighting
import Hilbert16.ScalarSubdivision.SignedClock
import Hilbert16.ScalarSubdivision.SignedShear
import Hilbert16.TerminalModels.AnnulusMasterFamily
/-! # Relative clock and relative state charts on a subregion

On an open definable part of a piece where the clock exceeds a definable
parameter-only value, the relative clock is a chart; the Euler scalar
changes by the ratio of the two clocks. Where the state exceeds such a
value, the relative state is a chart with the same scalar.
Source: 09-subdivision.tex:78–105,130–146,164–174.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem parameter_definable_on {U : Set (Space (a + 2))} (hU : GloballySubanalytic U)
    {c : Space a → ℝ} (hc : GloballySubanalyticOn univ c) :
    GloballySubanalyticOn U (fun x => c (fun i => x (Fin.castAdd 2 i))) := by
  have h := globallySubanalyticOn_polynomial_preimage (k := a + 2) hc
    (fun i => MvPolynomial.X (Fin.castAdd 2 i))
  simp only [MvPolynomial.eval_X] at h
  exact globallySubanalyticOn_mono h hU (fun _ _ => mem_univ _)

/-- The relative clock `τ - c` on a subregion where it is positive. -/
def relClockPiece (P : ScalarIdentityPiece A) (U : Set (Space (a + 2))) (hU : U ⊆ P.region)
    (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
    (hdef : GloballySubanalytic U) (c : Space a → ℝ) (hc : GloballySubanalyticOn univ c)
    (hpos : ∀ x ∈ U, c (fun i => x (Fin.castAdd 2 i)) < (P.coordinate x).1) :
    ScalarIdentityPiece A :=
  clockChangePiece P c (Or.inl rfl)
    { region := U
      subset := hU
      fiber_open := hopen
      definable := hdef
      center_definable := parameter_definable_on hdef hc
      positive_clock := fun x hx => by rw [one_mul]; linarith [hpos x hx] }

section relClock

variable (P : ScalarIdentityPiece A) (U : Set (Space (a + 2))) (hU : U ⊆ P.region)
    (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
    (hdef : GloballySubanalytic U) (c : Space a → ℝ) (hc : GloballySubanalyticOn univ c)
    (hpos : ∀ x ∈ U, c (fun i => x (Fin.castAdd 2 i)) < (P.coordinate x).1)

theorem relClockPiece_region : (relClockPiece P U hU hopen hdef c hc hpos).region = U := rfl

theorem relClockPiece_coordinate (x : Space (a + 2)) :
    (relClockPiece P U hU hopen hdef c hc hpos).coordinate x =
      ((P.coordinate x).1 - c (fun i => x (Fin.castAdd 2 i)), (P.coordinate x).2) := by
  show signedClock (c (fun i => x (Fin.castAdd 2 i))) 1 (P.coordinate x) = _
  simp [signedClock]

theorem relClockPiece_scalar (x : Space (a + 2)) :
    (relClockPiece P U hU hopen hdef c hc hpos).scalar (fun i => x (Fin.castAdd 2 i))
      ((relClockPiece P U hU hopen hdef c hc hpos).coordinate x) =
      ((P.coordinate x).1 - c (fun i => x (Fin.castAdd 2 i))) / (P.coordinate x).1 *
        P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) :=
  clockChangePiece_scalar P c (Or.inl rfl) _ _ (P.coordinate x)

end relClock

/-- The relative state `z - c` on a subregion where it is positive. -/
def relStatePiece (P : ScalarIdentityPiece A) (U : Set (Space (a + 2))) (hU : U ⊆ P.region)
    (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
    (hdef : GloballySubanalytic U) (c : Space a → ℝ) (hc : GloballySubanalyticOn univ c)
    (hpos : ∀ x ∈ U, c (fun i => x (Fin.castAdd 2 i)) < (P.coordinate x).2) :
    ScalarIdentityPiece A :=
  movingCenterPiece P (fun p _ => c p) (Or.inl rfl)
    { region := U
      subset := hU
      fiber_open := hopen
      definable := hdef
      center_analytic := fun _ _ _ => analyticAt_const
      center_definable := parameter_definable_on hdef hc
      positive_state := fun x hx => by rw [one_mul]; linarith [hpos x hx] }

section relState

variable (P : ScalarIdentityPiece A) (U : Set (Space (a + 2))) (hU : U ⊆ P.region)
    (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
    (hdef : GloballySubanalytic U) (c : Space a → ℝ) (hc : GloballySubanalyticOn univ c)
    (hpos : ∀ x ∈ U, c (fun i => x (Fin.castAdd 2 i)) < (P.coordinate x).2)

theorem relStatePiece_region : (relStatePiece P U hU hopen hdef c hc hpos).region = U := rfl

theorem relStatePiece_coordinate (x : Space (a + 2)) :
    (relStatePiece P U hU hopen hdef c hc hpos).coordinate x =
      ((P.coordinate x).1, (P.coordinate x).2 - c (fun i => x (Fin.castAdd 2 i))) := by
  show signedShear (fun _ => c (fun i => x (Fin.castAdd 2 i))) 1 (P.coordinate x) = _
  simp [signedShear]

theorem relStatePiece_scalar (x : Space (a + 2)) :
    (relStatePiece P U hU hopen hdef c hc hpos).scalar (fun i => x (Fin.castAdd 2 i))
      ((relStatePiece P U hU hopen hdef c hc hpos).coordinate x) =
      P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) := by
  show movingCenterScalar P (fun p _ => c p) 1 _
    (signedShear (fun _ => c (fun i => x (Fin.castAdd 2 i))) 1 (P.coordinate x)) = _
  rw [movingCenterScalar, signedShear_leftInverse _ (Or.inl rfl)]
  simp

end relState

theorem relClockPiece_hasLiteralChartAtlas (P : ScalarIdentityPiece A)
    (U : Set (Space (a + 2))) (hU : U ⊆ P.region)
    (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
    (hdef : GloballySubanalytic U) (c : Space a → ℝ) (hc : GloballySubanalyticOn univ c)
    (hpos : ∀ x ∈ U, c (fun i => x (Fin.castAdd 2 i)) < (P.coordinate x).1)
    (hatlas : P.HasLiteralChartAtlas) :
    (relClockPiece P U hU hopen hdef c hc hpos).HasLiteralChartAtlas :=
  hatlas.of_clock_sub hU c
    (fun x _ => relClockPiece_coordinate P U hU hopen hdef c hc hpos x)

theorem relStatePiece_hasLiteralChartAtlas (P : ScalarIdentityPiece A)
    (U : Set (Space (a + 2))) (hU : U ⊆ P.region)
    (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
    (hdef : GloballySubanalytic U) (c : Space a → ℝ) (hc : GloballySubanalyticOn univ c)
    (hpos : ∀ x ∈ U, c (fun i => x (Fin.castAdd 2 i)) < (P.coordinate x).2)
    (hatlas : P.HasLiteralChartAtlas) :
    (relStatePiece P U hU hopen hdef c hc hpos).HasLiteralChartAtlas :=
  hatlas.of_state_affine hU c 1
    (fun x _ => by rw [relStatePiece_coordinate P U hU hopen hdef c hc hpos x, div_one])

#print axioms relClockPiece_scalar
#print axioms relStatePiece_scalar

end Hilbert16.TerminalModels
