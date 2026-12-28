import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.L3Cell
/-!
# Exchanging clock and state of a logarithmic annulus

On a logarithmic annulus the amplitude does not vanish and the factor stays
close to one, so the state moves strictly monotonically along every
trajectory. The same region with the two chart coordinates exchanged is
therefore again a prepared scalar piece: its clock is the old state, its
state the old clock, and its scalar field is the clock over the amplitude
times the factor.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The coordinate exchange of the plane. -/
def planeSwapL : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

@[simp] theorem planeSwapL_apply (w : Plane) : planeSwapL w = (w.2, w.1) := rfl

theorem planeSwapL_bijective : Function.Bijective planeSwapL := by
  refine ⟨fun w w' h => ?_, fun w => ⟨(w.2, w.1), rfl⟩⟩
  simp only [planeSwapL_apply, Prod.mk.injEq] at h
  exact Prod.ext h.2 h.1

/-- The factor value at an actual point. -/
def actualFactor {ε : ℝ} (N : AnnulusData P ε) (x : Space (a + 2)) : ℝ :=
  N.factor.value (fun j => x (Fin.castAdd 2 j))
    (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 (P.coordinate x).2) 0

theorem actualFactor_pos {ε : ℝ} (N : AnnulusData P ε) (hε : ε ≤ 1 / 2)
    (x : Space (a + 2)) (hx : x ∈ P.region) : 1 / 2 < actualFactor N x := by
  obtain ⟨-, -, h3⟩ := N.bounds x hx
  have h := (abs_lt.mp h3).1
  unfold actualFactor
  linarith

/-- The state velocity of a logarithmic annulus. -/
def swapVelocity {ε : ℝ} (N : AnnulusData P ε) (x : Space (a + 2)) : ℝ :=
  P.clockVelocity x * N.amplitude (fun j => x (Fin.castAdd 2 j)) * (P.coordinate x).2 *
    actualFactor N x / (P.coordinate x).1

/-- The scalar field of the exchanged piece. -/
def swapScalar {ε : ℝ} (N : AnnulusData P ε) (p : Space a) (w : Plane) : ℝ :=
  w.2 / (N.amplitude p * N.factor.value p (N.profiles.value p w.2 w.1) 0)

set_option maxHeartbeats 1000000 in
/-- The state derivative along the field is the state velocity. -/
theorem swap_velocity_eq {ε : ℝ} (N : AnnulusData P ε) (hm : N.statePower = 1)
    (hc : N.clockPower = 0) (p : Space a) (z : Plane)
    (hx : Fin.append p (planeCoordinates z) ∈ P.region) :
    swapVelocity N (Fin.append p (planeCoordinates z)) =
      fderiv ℝ (fun w : Plane => (P.coordinate (Fin.append p (planeCoordinates w))).2) z
        ((A.field p).toFun z) := by
  set x := Fin.append p (planeCoordinates z) with hxd
  have hpx : (fun j => x (Fin.castAdd 2 j)) = p := by rw [hxd]; funext j; simp
  have hτ : 0 < (P.coordinate x).1 := P.positive_clock x hx
  have hid := N.identity x hx
  simp only at hid
  rw [hpx, Prod.mk.eta, hm, hc] at hid
  simp only [Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero, mul_one, zpow_one] at hid
  have hfi := P.field_identity p z hx
  simp only at hfi
  rw [← hxd, hid, P.clock_velocity p z hx] at hfi
  rw [← P.clock_velocity p z hx] at hfi
  unfold swapVelocity actualFactor
  rw [hpx, div_eq_iff hτ.ne']
  linear_combination -hfi

/-- The piece with clock and state exchanged. -/
def swapPiece {ε : ℝ} (N : AnnulusData P ε) (hm : N.statePower = 1) (hc : N.clockPower = 0)
    (hε : ε ≤ 1 / 2) : ScalarIdentityPiece A where
  region := P.region
  region_fiber_open := P.region_fiber_open
  region_definable := P.region_definable
  coordinate := fun x => ((P.coordinate x).2, (P.coordinate x).1)
  coordinate_analytic := by
    intro p z hz
    have h := P.coordinate_analytic p z hz
    exact (analyticAt_snd.comp h).prod (analyticAt_fst.comp h)
  coordinate_definable := by
    intro j
    fin_cases j
    · have h := P.coordinate_definable 1
      simp only [Fin.isValue, one_ne_zero, ite_false] at h
      simpa using h
    · have h := P.coordinate_definable 0
      simp only [Fin.isValue, ite_true] at h
      simpa using h
  chart_regular := by
    intro p z hz
    have hg := (P.coordinate_analytic p z hz).differentiableAt.hasFDerivAt
    have hcomp := planeSwapL.hasFDerivAt.comp z hg
    have e : (fun w : Plane => ((P.coordinate (Fin.append p (planeCoordinates w))).2,
        (P.coordinate (Fin.append p (planeCoordinates w))).1)) =
        planeSwapL ∘ (fun w : Plane => P.coordinate (Fin.append p (planeCoordinates w))) := by
      funext w; rfl
    rw [e, hcomp.fderiv]
    exact planeSwapL_bijective.comp (P.chart_regular p z hz)
  chart_injective := by
    intro p z hz z' hz' h
    apply P.chart_injective p hz hz'
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  positive_clock := N.positive_state
  scalar := swapScalar N
  clockVelocity := swapVelocity N
  clock_velocity := fun p z hx => swap_velocity_eq N hm hc p z hx
  clock_nonzero := by
    intro x hx
    unfold swapVelocity
    have h1 := P.clock_nonzero x hx
    have h2 := N.amplitude_nonzero x hx
    have h3 := N.positive_state x hx
    have h4 := actualFactor_pos N hε x hx
    have h5 := P.positive_clock x hx
    have : actualFactor N x ≠ 0 := by linarith
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3.ne') this) h5.ne'
  field_identity := by
    intro p z hx
    simp only
    have hpx : (fun j => (Fin.append p (planeCoordinates z) : Space (a + 2)) (Fin.castAdd 2 j)) =
        p := by funext j; simp
    rw [← P.clock_velocity p z hx]
    unfold swapVelocity swapScalar actualFactor
    rw [hpx]
    have h2 := N.amplitude_nonzero _ hx
    rw [hpx] at h2
    have h4 := actualFactor_pos N hε _ hx
    unfold actualFactor at h4
    rw [hpx] at h4
    have h5 := P.positive_clock _ hx
    have : N.factor.value p (N.profiles.value p (P.coordinate (Fin.append p (planeCoordinates z))).1
      (P.coordinate (Fin.append p (planeCoordinates z))).2) 0 ≠ 0 := by linarith
    field_simp

#print axioms swapPiece

end Hilbert16.TerminalAnnuli
