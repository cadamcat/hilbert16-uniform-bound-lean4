import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.ClockChangeAfterScaling
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.PureScaleCalculus
import Hilbert16.ScalarSubdivision.PureStateScaling
import Hilbert16.ScalarSubdivision.StateScaling
/-! # Pure state scales in a shifted positive Euler clock -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

def shiftedPureScale (C c : Space a → ℝ) (σ : ℝ) (γ : ℚ) (p : Space a) (t : ℝ) : ℝ :=
  C p * Real.rpow (σ * (t - c p)) (γ : ℝ)

theorem shiftedPureScale_analytic (C c : Space a → ℝ) (σ : ℝ) (γ : ℚ) (p : Space a)
    {t : ℝ} (ht : 0 < σ * (t - c p)) : AnalyticAt ℝ (shiftedPureScale C c σ γ p) t := by
  have ha : AnalyticAt ℝ (fun x : ℝ => σ * (x - c p)) t := by fun_prop
  exact (pureScale_analyticAt (C p) (γ : ℝ) ht).comp
    (f := fun x : ℝ => σ * (x - c p)) ha

/-- The scale logarithmic derivative in the shifted Euler clock is
exactly its rational exponent. Source: 09-subdivision.tex:479–493. -/
theorem shiftedPureScale_logarithmic_derivative (C c : Space a → ℝ) (σ : ℝ) (γ : ℚ)
    (p : Space a) {t : ℝ} (hC : C p ≠ 0) (ht : 0 < σ * (t - c p)) :
    (t - c p) * deriv (shiftedPureScale C c σ γ p) t /
      shiftedPureScale C c σ γ p t = (γ : ℝ) := by
  have hclock : HasDerivAt (fun x : ℝ => σ * (x - c p)) σ t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).sub_const (c p)).const_mul σ
  have hpure := pureScale_hasDerivAt (C p) (γ : ℝ) ht
  have hderiv : deriv (shiftedPureScale C c σ γ p) t =
      deriv (fun x => C p * Real.rpow x (γ : ℝ)) (σ * (t - c p)) * σ := by
    change deriv ((fun x => C p * Real.rpow x (γ : ℝ)) ∘ (fun x => σ * (x - c p))) t = _
    rw [(hpure.comp t hclock).deriv, hpure.deriv]
  rw [hderiv]
  convert pureScale_logarithmic_derivative hC ht (γ : ℝ) using 1 <;> unfold shiftedPureScale <;> ring

theorem shiftedPureScale_slope_ratio (C c : Space a → ℝ) (σ : ℝ) (γ : ℚ)
    (p : Space a) {t L : ℝ} (hC : C p ≠ 0) (ht : 0 < σ * (t - c p))
    (htne : t ≠ 0) (hL : L ≠ 0) :
    (t * deriv (shiftedPureScale C c σ γ p) t / shiftedPureScale C c σ γ p t) / L =
      (γ : ℝ) / (((t - c p) / t) * L) := by
  have hgap : t - c p ≠ 0 := by
    intro h
    rw [h, mul_zero] at ht
    exact lt_irrefl 0 ht
  have hm := div_ne_zero hgap htne
  have hmul : ((t - c p) / t) *
      (t * deriv (shiftedPureScale C c σ γ p) t / shiftedPureScale C c σ γ p t) = (γ : ℝ) := by
    calc
      _ = (t - c p) * deriv (shiftedPureScale C c σ γ p) t /
          shiftedPureScale C c σ γ p t := by field_simp [htne]
      _ = _ := shiftedPureScale_logarithmic_derivative C c σ γ p hC ht
  apply (div_eq_div_iff hL (mul_ne_zero hm hL)).mpr
  calc
    _ = (((t - c p) / t) *
        (t * deriv (shiftedPureScale C c σ γ p) t / shiftedPureScale C c σ γ p t)) * L := by ring
    _ = _ := by rw [hmul]

def shiftedPureStateScalingDomain (C c : Space a → ℝ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (γ : ℚ) (E : ClockChangeDomain P c σ)
    (hC : GloballySubanalyticOn E.region (fun x => C (fun j => x (Fin.castAdd 2 j))))
    (hne : ∀ x ∈ E.region, C (fun j => x (Fin.castAdd 2 j)) ≠ 0) :
    StateScalingDomain P (shiftedPureScale C c σ γ) where
  region := E.region
  subset := E.subset
  fiber_open := E.fiber_open
  definable := E.definable
  scale_analytic p z hz := by
    apply shiftedPureScale_analytic
    simpa only [Fin.append_left] using E.positive_clock _ hz
  scale_definable := by
    let Q := clockChangePiece P c hσ E
    have ht : GloballySubanalyticOn E.region (fun x => (Q.coordinate x).1) := by
      simpa only [Q, clockChangePiece, ite_true] using Q.coordinate_definable 0
    exact globallySubanalyticOn_mul hC
      (globallySubanalyticOn_rpow_rat ht (fun x hx => (Q.positive_clock x hx).le) γ)
  scale_nonzero x hx := mul_ne_zero (hne x hx)
    (ne_of_gt (Real.rpow_pos_of_pos (E.positive_clock x hx) _))

/-- Scaling first in the old coordinates and then changing the clock
realizes the prepared pure state scale in an actual physical chart.
Source: 09-subdivision.tex:461–493. -/
def shiftedPureStatePiece (C c : Space a → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (γ : ℚ) (E : ClockChangeDomain P c σ)
    (hC : GloballySubanalyticOn E.region (fun x => C (fun j => x (Fin.castAdd 2 j))))
    (hne : ∀ x ∈ E.region, C (fun j => x (Fin.castAdd 2 j)) ≠ 0) : ScalarIdentityPiece A :=
  let D := shiftedPureStateScalingDomain C c hσ γ E hC hne
  clockChangePiece (stateScalingPiece P (shiftedPureScale C c σ γ) D) c hσ
    (clockChangeDomain_afterStateScaling _ D c σ E Subset.rfl)

theorem shiftedPureStatePiece_coordinate (C c : Space a → ℝ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (γ : ℚ) (E : ClockChangeDomain P c σ)
    (hC : GloballySubanalyticOn E.region (fun x => C (fun j => x (Fin.castAdd 2 j))))
    (hne : ∀ x ∈ E.region, C (fun j => x (Fin.castAdd 2 j)) ≠ 0) (x : Space (a + 2)) :
    let Q := shiftedPureStatePiece C c hσ γ E hC hne
    Q.coordinate x =
      (σ * ((P.coordinate x).1 - c (fun j => x (Fin.castAdd 2 j))),
        (P.coordinate x).2 /
          (C (fun j => x (Fin.castAdd 2 j)) * Real.rpow (Q.coordinate x).1 (γ : ℝ))) := rfl

theorem shiftedPureStatePiece_scalar_actual (C c : Space a → ℝ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (γ : ℚ) (E : ClockChangeDomain P c σ)
    (hC : GloballySubanalyticOn E.region (fun x => C (fun j => x (Fin.castAdd 2 j))))
    (hne : ∀ x ∈ E.region, C (fun j => x (Fin.castAdd 2 j)) ≠ 0)
    {x : Space (a + 2)} (hx : x ∈ E.region) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    let Q := shiftedPureStatePiece C c hσ γ E hC hne
    Q.scalar p (Q.coordinate x) =
      ((τ - c p) / τ) * P.scalar p (P.coordinate x) /
        (C p * Real.rpow (Q.coordinate x).1 (γ : ℝ)) - (γ : ℝ) * (Q.coordinate x).2 := by
  let D := shiftedPureStateScalingDomain C c hσ γ E hC hne
  have h := clockChange_afterStateScaling_scalar (shiftedPureScale C c σ γ) D c hσ E Subset.rfl hx
  dsimp only at h
  rw [shiftedPureScale_logarithmic_derivative C c σ γ _ (hne x hx) (E.positive_clock x hx)] at h
  exact h

#print axioms shiftedPureScale_analytic
#print axioms shiftedPureScale_logarithmic_derivative
#print axioms shiftedPureScale_slope_ratio
#print axioms shiftedPureStateScalingDomain
#print axioms shiftedPureStatePiece
#print axioms shiftedPureStatePiece_coordinate
#print axioms shiftedPureStatePiece_scalar_actual

end Hilbert16.ScalarSubdivision
