import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.PhysicalCharts
/-! # Exchanging clock and state

On a piece with positive state and nonvanishing scalar the state is a valid
new clock and the old clock a new state. The new scalar is `u' τ' / E(u', τ')`
in the exchanged coordinates `(τ', u') = (u, τ)`, and the new clock velocity is
the old one multiplied by `E / τ`.
Source: 09-subdivision.tex:597–650.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Set
open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The scalar in exchanged coordinates. -/
def swapScalar (Q : ScalarIdentityPiece A) (p : Space a) (q : Plane) : ℝ :=
  q.1 * q.2 / Q.scalar p (q.2, q.1)

/-- The clock velocity of the old state. -/
def swapClockVelocity (Q : ScalarIdentityPiece A) (x : Space (a + 2)) : ℝ :=
  Q.clockVelocity x * Q.scalar (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x) /
    (Q.coordinate x).1

theorem swap_append_param (p : Space a) (z : Plane) :
    (fun i => (Fin.append p (planeCoordinates z) : Space (a + 2)) (Fin.castAdd 2 i)) = p := by
  funext i
  simp [Fin.append_left]

/-- The piece with clock and state exchanged. -/
def swapPiece (Q : ScalarIdentityPiece A)
    (hpos : ∀ x ∈ Q.region, 0 < (Q.coordinate x).2)
    (hE : ∀ x ∈ Q.region, Q.scalar (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x) ≠ 0) :
    ScalarIdentityPiece A where
  region := Q.region
  region_fiber_open := Q.region_fiber_open
  region_definable := Q.region_definable
  coordinate x := (Q.coordinate x).swap
  coordinate_analytic p z hz := by
    have h := Q.coordinate_analytic p z hz
    exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp h).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp h)
  coordinate_definable j := by
    fin_cases j
    · simpa using Q.coordinate_definable 1
    · simpa using Q.coordinate_definable 0
  chart_regular p z hz := by
    have hφ := (Q.coordinate_analytic p z hz).differentiableAt.hasFDerivAt
    have hs := ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt
      (x := Q.coordinate (Fin.append p (planeCoordinates z)))).comp z hφ
    have heq : (fun w : Plane => (Q.coordinate (Fin.append p (planeCoordinates w))).swap) =
        (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) ∘
          (fun w : Plane => Q.coordinate (Fin.append p (planeCoordinates w))) := by
      funext w
      rfl
    rw [heq, hs.fderiv]
    exact (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).bijective.comp (Q.chart_regular p z hz)
  chart_injective p := by
    intro z hz w hw h
    exact Q.chart_injective p hz hw (Prod.swap_injective h)
  positive_clock x hx := hpos x hx
  scalar := swapScalar Q
  clockVelocity := swapClockVelocity Q
  clock_velocity p z hz := by
    have hφ := (Q.coordinate_analytic p z hz).differentiableAt.hasFDerivAt
    have hfield := Q.field_identity p z hz
    have hτ := Q.positive_clock _ hz
    rw [hφ.snd.fderiv] at hfield
    dsimp only at hfield
    have hd : (fun w : Plane => (Q.coordinate (Fin.append p (planeCoordinates w))).swap.1) =
        fun w => (Q.coordinate (Fin.append p (planeCoordinates w))).2 := rfl
    rw [hd, hφ.snd.fderiv]
    simp only [swapClockVelocity, swap_append_param]
    rw [div_eq_iff hτ.ne']
    linarith [hfield]
  clock_nonzero x hx := by
    unfold swapClockVelocity
    exact div_ne_zero (mul_ne_zero (Q.clock_nonzero x hx) (hE x hx))
      (Q.positive_clock x hx).ne'
  field_identity p z hz := by
    have hφ := (Q.coordinate_analytic p z hz).differentiableAt.hasFDerivAt
    have hclock := Q.clock_velocity p z hz
    have hτ := Q.positive_clock _ hz
    have hE' := hE _ hz
    rw [swap_append_param] at hE'
    rw [hφ.fst.fderiv] at hclock
    dsimp only
    have hd : (fun w : Plane => (Q.coordinate (Fin.append p (planeCoordinates w))).swap.2) =
        fun w => (Q.coordinate (Fin.append p (planeCoordinates w))).1 := rfl
    rw [hd, hφ.fst.fderiv, ← hclock]
    simp only [swapClockVelocity, swapScalar, swap_append_param, Prod.fst_swap, Prod.snd_swap,
      Prod.mk.eta]
    have hτ0 : (Q.coordinate (Fin.append p (planeCoordinates z))).1 ≠ 0 := hτ.ne'
    field_simp

theorem swapPiece_region (Q : ScalarIdentityPiece A) (hpos) (hE) :
    (swapPiece Q hpos hE).region = Q.region := rfl

theorem swapPiece_coordinate (Q : ScalarIdentityPiece A) (hpos) (hE) (x : Space (a + 2)) :
    (swapPiece Q hpos hE).coordinate x = ((Q.coordinate x).2, (Q.coordinate x).1) := rfl

theorem swapPiece_scalar (Q : ScalarIdentityPiece A) (hpos) (hE) :
    (swapPiece Q hpos hE).scalar = swapScalar Q := rfl

end Hilbert16.ResonantRedo
