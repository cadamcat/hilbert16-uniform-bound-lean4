import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClockPowerChange
import Hilbert16.PowerAnnuli.GeneralSwap
import Hilbert16.PowerAnnuli.LevelCut
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.PowerAnnuli.SwapBase
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinablePolynomialFamilies
import Hilbert16.Preparation.DefinableReciprocal
import Hilbert16.Preparation.DefinableReducedWritings
import Hilbert16.Preparation.Statements
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.SwapData
/-!
# Definability and fiber behaviour of the weight and the ratio

The weight `w₀ = |A| T` of the logarithmic-power annulus and the ratio
`r = |k| T / U` of the power-swap annulus are definable when the amplitude is,
continuous on physical fibers, and change with the clock at fixed state.
Source: 10-terminal.tex:9-19, 378-555, 1135-1145.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint
open Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The amplitude of annulus data is a definable function on the region. -/
def AmplitudeDefinable {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε) : Prop :=
  Preparation.GloballySubanalyticOn P.region (fun x => N.amplitude (fun j => x (Fin.castAdd 2 j)))

theorem AmplitudeDefinable.clockNorm {P : ScalarIdentityPiece A} {ε : ℝ} {N : AnnulusData P ε}
    (h : AmplitudeDefinable N) (hc : N.clockPower ≠ 0) :
    AmplitudeDefinable (clockNormData N hc) :=
  (Preparation.GloballySubanalyticOn.mul h (Preparation.GloballySubanalyticOn.const P.region_definable ((N.clockPower : ℝ)⁻¹))
    P.region_definable).congr fun x _ => by
      show _ = N.amplitude _ / (N.clockPower : ℝ)
      rw [div_eq_mul_inv]

theorem AmplitudeDefinable.swap {P : ScalarIdentityPiece A} {ε : ℝ} {N : AnnulusData P ε}
    (h : AmplitudeDefinable N) (k : ℤ) (hk : N.clockPower = k) (hε : ε ≤ 1 / 2)
    (hερ : ε < swapRadius N) : AmplitudeDefinable (dataSwap N k hk hε hερ) :=
  Preparation.GloballySubanalyticOn.inv_of_ne_zero h P.region_definable
    fun x hx => N.amplitude_nonzero x hx

theorem clock_definable (P : ScalarIdentityPiece A) :
    Preparation.GloballySubanalyticOn P.region (fun x => (P.coordinate x).1) := by
  simpa using P.coordinate_definable 0

theorem state_definable (P : ScalarIdentityPiece A) :
    Preparation.GloballySubanalyticOn P.region (fun x => (P.coordinate x).2) := by
  simpa using P.coordinate_definable 1

theorem amplitude_append (N : Space a → ℝ) (p : Space a) (z : Plane) :
    N (fun j => (Fin.append p (planeCoordinates z)) (Fin.castAdd 2 j)) = N p := by
  congr 1
  funext j
  simp

theorem weight_definable {P : ScalarIdentityPiece A} {ε : ℝ} {N : AnnulusData P ε}
    (h : AmplitudeDefinable N) : Preparation.GloballySubanalyticOn P.region (logPowerWeight N) :=
  (Preparation.GloballySubanalyticOn.abs_on h P.region_definable).mul (clock_definable P)
    P.region_definable

theorem ratio_definable {P : ScalarIdentityPiece A} {ε : ℝ} {N : AnnulusData P ε}
    (h : AmplitudeDefinable N) : Preparation.GloballySubanalyticOn P.region (swapRatio N) :=
  (((Preparation.GloballySubanalyticOn.abs_on h P.region_definable).mul (clock_definable P) P.region_definable).mul
    ((state_definable P).inv_of_ne_zero P.region_definable
      fun x hx => (N.positive_state x hx).ne') P.region_definable).congr fun x _ => by
    simp only [swapRatio, div_eq_mul_inv]

theorem fiber_clock_continuousOn (P : ScalarIdentityPiece A) (p : Space a) :
    ContinuousOn (fun z : Plane => (P.coordinate (Fin.append p (planeCoordinates z))).1)
      {z | Fin.append p (planeCoordinates z) ∈ P.region} :=
  continuous_fst.comp_continuousOn (P.coordinate_analytic p).continuousOn

theorem fiber_state_continuousOn (P : ScalarIdentityPiece A) (p : Space a) :
    ContinuousOn (fun z : Plane => (P.coordinate (Fin.append p (planeCoordinates z))).2)
      {z | Fin.append p (planeCoordinates z) ∈ P.region} :=
  continuous_snd.comp_continuousOn (P.coordinate_analytic p).continuousOn

theorem weight_continuousOn {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (p : Space a) :
    ContinuousOn (fun z : Plane => logPowerWeight N (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region} := by
  simp only [logPowerWeight, amplitude_append N.amplitude p]
  exact continuousOn_const.mul (fiber_clock_continuousOn P p)

theorem ratio_continuousOn {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (p : Space a) :
    ContinuousOn (fun z : Plane => swapRatio N (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region} := by
  simp only [swapRatio, amplitude_append N.amplitude p]
  exact (continuousOn_const.mul (fiber_clock_continuousOn P p)).div
    (fiber_state_continuousOn P p) fun z hz => (N.positive_state _ hz).ne'

theorem weight_varies {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε) :
    VariesOnFibers P (logPowerWeight N) := by
  refine variesOnFibers_of_clock P _ fun p z w hz _ _ h1 => ?_
  have hA : N.amplitude p ≠ 0 := by
    have := N.amplitude_nonzero _ hz
    rwa [amplitude_append N.amplitude p] at this
  simp only [logPowerWeight, amplitude_append N.amplitude p]
  intro h
  exact h1 (mul_left_cancel₀ (abs_pos.mpr hA).ne' h)

theorem ratio_varies {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε) :
    VariesOnFibers P (swapRatio N) := by
  refine variesOnFibers_of_clock P _ fun p z w hz _ h2 h1 => ?_
  have hA : N.amplitude p ≠ 0 := by
    have := N.amplitude_nonzero _ hz
    rwa [amplitude_append N.amplitude p] at this
  have hU := (N.positive_state _ hz).ne'
  simp only [swapRatio, amplitude_append N.amplitude p, h2]
  intro h
  exact h1 (mul_left_cancel₀ (abs_pos.mpr hA).ne' ((div_left_inj' hU).mp h))

end Hilbert16.PowerAnnuli
