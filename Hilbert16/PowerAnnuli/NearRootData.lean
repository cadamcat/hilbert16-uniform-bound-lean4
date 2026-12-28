import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.NearRootBase
import Hilbert16.PowerAnnuli.Pending.NearRootArgAnalytic
import Hilbert16.PowerAnnuli.Pending.NearRootArgReal
import Hilbert16.PowerAnnuli.Pending.NearRootDefinable
import Hilbert16.PowerAnnuli.Pending.NearRootFiberOpen
import Hilbert16.PowerAnnuli.Pending.NearRootScaleDefinable
import Hilbert16.PowerAnnuli.SwapBase
import Hilbert16.PowerAnnuli.UnitDefinable
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.StateScaling
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# The near-root piece and the near-root box factor

The near-root band of the power-swap annulus with positive amplitude, in the
coordinates `(T, z = U/(kT))`, and the bounded analytic box factor
`G = F(ω'/s₀, (Y + χ') z^β, 0) - z`.
Source: 10-terminal.tex:196-252, 404-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC)
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

theorem nearRootDomain_open (N : AnnulusData P ε) (s₀ : ℝ) : IsOpen (nearRootDomain N s₀) := by
  have hU : IsOpen {w : ComplexSpace (nrOrdCount N + N.profiles.count + 1) |
      w (Fin.last _) ∈ ball (1 : ℂ) (1 / 2)} :=
    isOpen_ball.preimage (continuous_apply (Fin.last _))
  have hc : ContinuousOn (nearRootArg N s₀) {w | w (Fin.last _) ∈ ball (1 : ℂ) (1 / 2)} :=
    fun w hw => (nearRootArg_analyticAt N s₀ w hw).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage hU N.factor.field.domain_open

/-- The bounded analytic box factor. -/
def nearRootField (N : AnnulusData P ε) (s₀ : ℝ) :
    BoundedAnalyticField (nrOrdCount N + N.profiles.count + 1) where
  domain := nearRootDomain N s₀
  domain_open := nearRootDomain_open N s₀
  value := nearRootValue N s₀
  analytic := by
    intro w hw
    have h1 : AnalyticAt ℂ (fun w => N.factor.field.value (nearRootArg N s₀ w)) w :=
      AnalyticAt.comp (g := N.factor.field.value) (N.factor.field.analytic _ hw.2)
        (nearRootArg_analyticAt N s₀ w hw.1)
    have h2 : AnalyticAt ℂ (fun w : ComplexSpace (nrOrdCount N + N.profiles.count + 1) =>
        w (Fin.last _)) w :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (nrOrdCount N + N.profiles.count + 1) =>
        ℂ) (Fin.last _)).analyticAt w
    exact h1.sub h2
  bound := N.factor.field.bound + 2
  bound_positive := by linarith [N.factor.field.bound_positive]
  bounded := by
    intro w hw
    have h1 := N.factor.field.bounded _ hw.2
    have h2 : ‖w (Fin.last _)‖ ≤ 2 := by
      have := hw.1
      rw [mem_ball, dist_eq_norm] at this
      have h3 := norm_le_norm_add_norm_sub' (w (Fin.last _)) 1
      rw [norm_one] at h3
      linarith
    calc ‖nearRootValue N s₀ w‖ ≤ ‖N.factor.field.value (nearRootArg N s₀ w)‖ +
          ‖w (Fin.last _)‖ := norm_sub_le _ _
      _ ≤ N.factor.field.bound + 2 := by linarith
  real_values := by
    intro x hx
    have hpos : 0 < x (Fin.last _) := by
      have := hx.1
      rw [mem_ball, dist_eq_norm] at this
      have h2 := Complex.abs_re_le_norm ((x (Fin.last _) : ℂ) - 1)
      rw [show ((x (Fin.last _) : ℂ) - 1).re = x (Fin.last _) - 1 by simp] at h2
      have h3 := abs_le.mp (le_trans h2 (le_of_lt this))
      linarith [h3.1]
    obtain ⟨y, hy⟩ := nearRootArg_real N s₀ x hpos
    have hdom : complexify y ∈ N.factor.field.domain := by
      have := hx.2
      rw [show (fun j => (x j : ℂ)) = complexify x from rfl, hy] at this
      exact this
    have h1 := N.factor.field.real_values y hdom
    show (N.factor.field.value (nearRootArg N s₀ (complexify x)) - (x (Fin.last _) : ℂ)).im = 0
    rw [hy, Complex.sub_im, Complex.ofReal_im]
    rw [show complexify y = fun j => (y j : ℂ) from rfl, h1]
    simp

/-- The domain of the near-root piece as a state-scaling domain. -/
def nearRootDomainData (N : AnnulusData P ε) (ρ₀ : ℝ) (hA : AmplitudeDefinable N) :
    StateScalingDomain P (nearRootScale N) where
  region := P.region ∩ nearRootSet N ρ₀
  subset := inter_subset_left
  fiber_open := nearRoot_fiber_open N ρ₀
  definable := nearRoot_definable hA ρ₀
  scale_analytic p z _ := by
    unfold nearRootScale
    exact analyticAt_const.mul analyticAt_id
  scale_definable := nearRootScale_definable hA ρ₀ (nearRoot_definable hA ρ₀)
  scale_nonzero x hx := by
    unfold nearRootScale
    exact mul_ne_zero hx.2.1.ne' (P.positive_clock x hx.1).ne'

/-- The near-root piece: the band with coordinates `(T, U/(kT))`. -/
def nearRootPiece (N : AnnulusData P ε) (ρ₀ : ℝ) (hA : AmplitudeDefinable N) :
    ScalarIdentityPiece A :=
  stateScalingPiece P (nearRootScale N) (nearRootDomainData N ρ₀ hA)

theorem nearRootPiece_region (N : AnnulusData P ε) (ρ₀ : ℝ) (hA : AmplitudeDefinable N) :
    (nearRootPiece N ρ₀ hA).region = P.region ∩ nearRootSet N ρ₀ := rfl

theorem nearRootPiece_coordinate (N : AnnulusData P ε) (ρ₀ : ℝ) (hA : AmplitudeDefinable N)
    (x : Space (a + 2)) :
    (nearRootPiece N ρ₀ hA).coordinate x =
      ((P.coordinate x).1, (P.coordinate x).2 /
        (N.amplitude (fun i => x (Fin.castAdd 2 i)) * (P.coordinate x).1)) := rfl

/-- The near-root box factor with a ball of radius `R` around the center. -/
def nearRootFactor (N : AnnulusData P ε) (s₀ : ℝ) (c : ComplexSpace N.factor.ordinaryCount)
    (R : ℝ) (hR : 0 < R) (hroom : ball (nearRootCenter N s₀ c) (2 * R) ⊆ nearRootDomain N s₀) :
    ScalarFactor a N.profiles.count where
  ordinaryCount := nrOrdCount N
  ordinary := nearRootOrdinary N s₀
  center := nearRootCenter N s₀ c
  radius := R
  radius_positive := hR
  field := nearRootField N s₀
  larger_room := hroom

end Hilbert16.PowerAnnuli
