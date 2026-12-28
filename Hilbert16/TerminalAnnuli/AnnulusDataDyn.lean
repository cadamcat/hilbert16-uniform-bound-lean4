import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.ClockBounds
import Hilbert16.TerminalAnnuli.FactorLipschitz
import Hilbert16.TerminalAnnuli.L2Orientation
import Hilbert16.TerminalAnnuli.L2Rates
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.PathClock
import Hilbert16.TerminalAnnuli.ReparamIcc
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Dynamics of logarithmic annulus data along actual paths

The logarithmic clock and state of an actual path inside logarithmic
annulus data satisfy the annulus equation; the state is a function of the
oriented clock with derivative the amplitude times the factor; along the
path the profiles stay below the tolerance and the factor deviation is
controlled by the profile norm through the local factor room.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Logarithmic dynamics of a linear zero-time-power annulus along a solution. -/
theorem annulus_log_dynamicsD (P : ScalarIdentityPiece A) {ε : ℝ} (N : AnnulusData P ε)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) (V : PolynomialVectorField)
    (hV : V.DegreeLE d) (curve : ℝ → Plane) (s : ℝ)
    (hsol : HasDerivAt curve (V.toFun (curve s)) s)
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region) :
    HasDerivAt (fun s => Real.log (chartAlong P V curve s).1)
      (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
        (chartAlong P V curve s).1) s ∧
    P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
        (chartAlong P V curve s).1 ≠ 0 ∧
    HasDerivAt (fun s => Real.log (chartAlong P V curve s).2)
      (N.amplitude (A.parameter V) * N.factor.value (A.parameter V)
        (N.profiles.value (A.parameter V) (chartAlong P V curve s).1
          (chartAlong P V curve s).2) 0 *
        (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
          (chartAlong P V curve s).1)) s := by
  obtain ⟨hτd, hud⟩ := chartAlong_hasDerivAt P V hV curve s hsol hs
  set x := Fin.append (A.parameter V) (planeCoordinates (curve s)) with hx
  have hτpos : 0 < (chartAlong P V curve s).1 := P.positive_clock x hs
  have hupos : 0 < (chartAlong P V curve s).2 := N.positive_state x hs
  have hcv : P.clockVelocity x ≠ 0 := P.clock_nonzero x hs
  refine ⟨hτd.log hτpos.ne', div_ne_zero hcv hτpos.ne', ?_⟩
  have hlog := hud.log hupos.ne'
  convert hlog using 1
  -- the field identity in annulus form
  have hp : (fun j => x (Fin.castAdd 2 j)) = A.parameter V := by
    rw [hx]; funext j; simp
  have hid := N.identity x hs
  simp only at hid
  rw [hp, Prod.mk.eta, hm, hc] at hid
  simp only [Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero, mul_one, zpow_one] at hid
  have hfi := P.field_identity (A.parameter V) (curve s) hs
  simp only at hfi
  rw [← hx, A.recovery V hV, hid] at hfi
  have hτx : (chartAlong P V curve s).1 = (P.coordinate x).1 := rfl
  have hux : (chartAlong P V curve s).2 = (P.coordinate x).2 := rfl
  rw [hux] at hupos
  rw [hτx] at hτpos
  rw [hτx, hux]
  field_simp
  linear_combination -hfi


/-- The clock-time profiles at a path point are the actual profiles. -/
theorem traj_profiles_eqD (P : ScalarIdentityPiece A) {ε : ℝ} (N : AnnulusData P ε)
    (V : PolynomialVectorField) (γ : ℝ → Plane) (σ : ℚ) (hσ : σ = 1 ∨ σ = -1) (W : ℝ → ℝ)
    (s : ℝ) (hs : Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (hW : W ((σ : ℝ) * logClockAlong P V γ s) = logStateAlong P V γ s) :
    logTrajProfiles (fun j => σ * N.profiles.clockPower j) N.profiles.statePower
      (annulusChiD N (A.parameter V)) ((σ : ℝ) * logClockAlong P V γ s)
      (W ((σ : ℝ) * logClockAlong P V γ s)) =
      N.profiles.value (A.parameter V) (chartAlong P V γ s).1 (chartAlong P V γ s).2 := by
  have hσ2 : (σ : ℝ) * σ = 1 := by rcases hσ with h | h <;> subst h <;> norm_num
  have hτ : 0 < (chartAlong P V γ s).1 := P.positive_clock _ hs
  have hu : 0 < (chartAlong P V γ s).2 := N.positive_state _ hs
  funext j
  rw [hW]
  simp only [logTrajProfiles, annulusChiD]
  rw [profiles_value_eq_exp N.profiles _ _ _ hτ hu j]
  congr 2
  push_cast
  calc (σ : ℝ) * (N.profiles.clockPower j : ℝ) * ((σ : ℝ) * logClockAlong P V γ s) +
      (N.profiles.statePower j : ℝ) * logStateAlong P V γ s =
      ((σ : ℝ) * σ) * ((N.profiles.clockPower j : ℝ) * logClockAlong P V γ s) +
      (N.profiles.statePower j : ℝ) * logStateAlong P V γ s := by ring
    _ = _ := by rw [hσ2, one_mul]; rfl

/-- The annulus bounds at a region point, in terms of the actual profiles. -/
theorem annulus_bounds_atD (P : ScalarIdentityPiece A) {ε : ℝ} (N : AnnulusData P ε)
    (V : PolynomialVectorField) (z : Plane)
    (hz : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region) :
    (∀ j, |N.profiles.value (A.parameter V)
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).1
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).2 j| < ε) ∧
      complexify (N.factor.arguments (A.parameter V) (N.profiles.value (A.parameter V)
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).1
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).2) 0) ∈
        ball (cellCenter (r := N.profiles.count) (N.factor.ordinary (A.parameter V)))
          N.factor.radius ∧
      |N.factor.value (A.parameter V) (N.profiles.value (A.parameter V)
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).1
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).2) 0 - 1| < ε := by
  have h := N.bounds _ hz
  simp only [append_castAdd_param] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, h2, h3⟩


/-- The signed version: with clock `s log τ`, `s = ±1`, the state solves the
logarithmic equation with amplitude `s A₀` and clock powers `s a`. -/
theorem path_log_clock_signedD (P : ScalarIdentityPiece A) {ε : ℝ} (N : AnnulusData P ε)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) (V : PolynomialVectorField)
    (hV : V.DegreeLE d) (γ : ℝ → Plane) {α β : ℝ} (hαβ : α < β)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (σ : ℚ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ W : ℝ → ℝ,
      (StrictMonoOn (fun t => (σ : ℝ) * logClockAlong P V γ t) (Icc α β) ∨
        StrictAntiOn (fun t => (σ : ℝ) * logClockAlong P V γ t) (Icc α β)) ∧
      (∀ s ∈ Icc α β, W ((σ : ℝ) * logClockAlong P V γ s) = logStateAlong P V γ s) ∧
      ∀ s ∈ Icc α β, HasDerivAt W
        ((σ : ℝ) * N.amplitude (A.parameter V) * N.factor.field.realValue (Fin.append
          (Fin.append (N.factor.ordinary (A.parameter V))
          (logTrajProfiles (fun j => σ * N.profiles.clockPower j) N.profiles.statePower
            (fun j => N.profiles.coefficient j (A.parameter V))
            ((σ : ℝ) * logClockAlong P V γ s) (W ((σ : ℝ) * logClockAlong P V γ s))))
          (fun _ : Fin 1 => (0 : ℝ)))) ((σ : ℝ) * logClockAlong P V γ s) := by
  have hσ2 : (σ : ℝ) * σ = 1 := by
    rcases hσ with h | h <;> subst h <;> norm_num
  set p := A.parameter V with hp
  set θ := logClockAlong P V γ with hθ
  set v := logStateAlong P V γ with hv
  set θ' : ℝ → ℝ := fun s =>
    P.clockVelocity (Fin.append p (planeCoordinates (γ s))) / (chartAlong P V γ s).1 with hθ'
  set G : ℝ → ℝ := fun s => N.amplitude p * N.factor.value p
    (N.profiles.value p (chartAlong P V γ s).1 (chartAlong P V γ s).2) 0 with hG
  have hdyn : ∀ s ∈ Icc α β,
      HasDerivAt θ (θ' s) s ∧ θ' s ≠ 0 ∧ HasDerivAt v (G s * θ' s) s := fun s hs =>
    annulus_log_dynamicsD P N hm hc V hV γ s (hγ s hs) (hreg s hs)
  have hσ0 : (σ : ℝ) ≠ 0 := by
    rcases hσ with h | h <;> subst h <;> norm_num
  obtain ⟨W, hmono, hleft, hder⟩ := clock_reparam_Icc (θ := fun t => (σ : ℝ) * θ t)
    (θ' := fun t => (σ : ℝ) * θ' t) (G := fun t => (σ : ℝ) * G t) hαβ
    (fun s hs => ((hdyn s hs).1).const_mul (σ : ℝ))
    (fun s hs => mul_ne_zero hσ0 (hdyn s hs).2.1)
    (fun s hs => by
      have h := (hdyn s hs).2.2
      convert h using 1
      calc (σ : ℝ) * G s * ((σ : ℝ) * θ' s) = ((σ : ℝ) * σ) * (G s * θ' s) := by ring
        _ = G s * θ' s := by rw [hσ2, one_mul])
  refine ⟨W, hmono, hleft, fun s hs => ?_⟩
  have hd := hder s hs
  have hτ : 0 < (chartAlong P V γ s).1 := P.positive_clock _ (hreg s hs)
  have hu : 0 < (chartAlong P V γ s).2 := N.positive_state _ (hreg s hs)
  have hX : logTrajProfiles (fun j => σ * N.profiles.clockPower j) N.profiles.statePower
      (fun j => N.profiles.coefficient j p) ((σ : ℝ) * θ s) (W ((σ : ℝ) * θ s)) =
      N.profiles.value p (chartAlong P V γ s).1 (chartAlong P V γ s).2 := by
    funext j
    rw [hleft s hs]
    simp only [logTrajProfiles]
    rw [profiles_value_eq_exp N.profiles p _ _ hτ hu j]
    have hcl : ((σ * N.profiles.clockPower j : ℚ) : ℝ) * ((σ : ℝ) * θ s) =
        (N.profiles.clockPower j : ℝ) * θ s := by
      push_cast
      calc (σ : ℝ) * (N.profiles.clockPower j : ℝ) * ((σ : ℝ) * θ s) =
          ((σ : ℝ) * σ) * ((N.profiles.clockPower j : ℝ) * θ s) := by ring
        _ = (N.profiles.clockPower j : ℝ) * θ s := by rw [hσ2, one_mul]
    rw [hcl]
    rfl
  convert hd using 1
  rw [hX, mul_assoc]
  rfl


/-- The factor along clock-time profiles. -/
def clockFactorD {ε : ℝ} {P : ScalarIdentityPiece A} (N : AnnulusData P ε) (p : Space a)
    (σ : ℚ) (W : ℝ → ℝ) (ϑ : ℝ) : ℝ :=
  N.factor.field.realValue (Fin.append (Fin.append (N.factor.ordinary p)
    (clockProfiles (fun j => ((σ * N.profiles.clockPower j : ℚ) : ℝ))
      (fun j => (N.profiles.statePower j : ℝ)) (annulusChiD N p) W ϑ)) (fun _ : Fin 1 => (0 : ℝ)))

theorem clockProfiles_eq_trajD {ε : ℝ} {P : ScalarIdentityPiece A} (N : AnnulusData P ε)
    (p : Space a) (σ : ℚ) (W : ℝ → ℝ) (ϑ : ℝ) :
    clockProfiles (fun j => ((σ * N.profiles.clockPower j : ℚ) : ℝ))
      (fun j => (N.profiles.statePower j : ℝ)) (annulusChiD N p) W ϑ =
    logTrajProfiles (fun j => σ * N.profiles.clockPower j) N.profiles.statePower
      (annulusChiD N p) ϑ (W ϑ) := rfl

/-- Clock-interval facts of an actual path. -/
theorem path_clock_factsD (P : ScalarIdentityPiece A) {ε : ℝ} (N : AnnulusData P ε)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) (V : PolynomialVectorField)
    (hV : V.DegreeLE d) (γ : ℝ → Plane) {α β : ℝ} (hαβ : α < β)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (σ : ℚ) (hσ : σ = 1 ∨ σ = -1) (hε : ε < N.factor.radius / 2) (W : ℝ → ℝ)
    (hleft : ∀ s ∈ Icc α β, W ((σ : ℝ) * logClockAlong P V γ s) = logStateAlong P V γ s)
    (hder : ∀ s ∈ Icc α β, HasDerivAt W
        ((σ : ℝ) * N.amplitude (A.parameter V) * N.factor.field.realValue (Fin.append
          (Fin.append (N.factor.ordinary (A.parameter V))
          (logTrajProfiles (fun j => σ * N.profiles.clockPower j) N.profiles.statePower
            (fun j => N.profiles.coefficient j (A.parameter V))
            ((σ : ℝ) * logClockAlong P V γ s) (W ((σ : ℝ) * logClockAlong P V γ s))))
          (fun _ : Fin 1 => (0 : ℝ)))) ((σ : ℝ) * logClockAlong P V γ s)) :
    ∀ ϑ ∈ uIcc ((σ : ℝ) * logClockAlong P V γ α) ((σ : ℝ) * logClockAlong P V γ β),
      HasDerivAt W ((σ : ℝ) * N.amplitude (A.parameter V) * clockFactorD N (A.parameter V) σ W ϑ)
        ϑ ∧
      (∀ j, |clockProfiles (fun j => ((σ * N.profiles.clockPower j : ℚ) : ℝ))
        (fun j => (N.profiles.statePower j : ℝ)) (annulusChiD N (A.parameter V)) W ϑ j| < ε) ∧
      |clockFactorD N (A.parameter V) σ W ϑ - 1| < ε ∧
      |clockFactorD N (A.parameter V) σ W ϑ - 1| ≤ (4 * N.factor.field.bound / N.factor.radius) *
        ‖clockProfiles (fun j => ((σ * N.profiles.clockPower j : ℚ) : ℝ))
          (fun j => (N.profiles.statePower j : ℝ)) (annulusChiD N (A.parameter V)) W ϑ‖ := by
  intro ϑ hϑ
  set p := A.parameter V with hp
  have hθc : ContinuousOn (fun t => (σ : ℝ) * logClockAlong P V γ t) (Icc α β) := fun s hs =>
    (((annulus_log_dynamicsD P N hm hc V hV γ s (hγ s hs) (hreg s hs)).1).const_mul
      (σ : ℝ)).continuousAt.continuousWithinAt
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc α β, (σ : ℝ) * logClockAlong P V γ s = ϑ := by
    rcases le_total ((σ : ℝ) * logClockAlong P V γ α) ((σ : ℝ) * logClockAlong P V γ β) with h | h
    · rw [uIcc_of_le h] at hϑ
      exact intermediate_value_Icc hαβ.le hθc hϑ
    · rw [uIcc_of_ge h] at hϑ
      exact intermediate_value_Icc' hαβ.le hθc hϑ
  set Xs := N.profiles.value p (chartAlong P V γ s).1 (chartAlong P V γ s).2 with hXs
  have hX : clockProfiles (fun j => ((σ * N.profiles.clockPower j : ℚ) : ℝ))
      (fun j => (N.profiles.statePower j : ℝ)) (annulusChiD N p) W
      ((σ : ℝ) * logClockAlong P V γ s) = Xs := by
    rw [clockProfiles_eq_trajD]
    exact traj_profiles_eqD P N V γ σ hσ W s (hreg s hs) (hleft s hs)
  obtain ⟨hb1, hb2, hb3⟩ := annulus_bounds_atD P N V (γ s) (hreg s hs)
  have hFv : clockFactorD N p σ W ((σ : ℝ) * logClockAlong P V γ s) = N.factor.value p Xs 0 := by
    simp only [clockFactorD]
    rw [hX]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hder s hs
  · intro j; rw [hX]; exact hb1 j
  · rw [hFv]; exact hb3
  · rw [hFv, hX]
    have hnorm : N.factor.value p 0 0 = 1 := by
      have h := N.normalized _ (hreg s hs)
      simp only [append_castAdd_param] at h
      exact h
    have hXn : ‖Xs‖ < N.factor.radius / 2 := by
      apply (pi_norm_lt_iff (by linarith [N.factor.radius_positive])).mpr
      intro j
      rw [Real.norm_eq_abs]
      exact (hb1 j).trans hε
    have hroom : ball (cellCenter (r := N.profiles.count) (N.factor.ordinary p))
        (2 * N.factor.radius) ⊆ N.factor.field.domain := by
      have h := N.room _ (hreg s hs)
      simp only [append_castAdd_param] at h
      exact h
    have hL := factor_lipschitz_zero N.factor.field
      (cellCenter (r := N.profiles.count) (N.factor.ordinary p)) N.factor.radius
      N.factor.radius_positive hroom (N.factor.ordinary p) Xs hb2 hXn
    have e1 : N.factor.value p Xs 0 = N.factor.field.realValue (Fin.append (Fin.append
          (N.factor.ordinary p) Xs) (fun _ : Fin 1 => (0 : ℝ))) := rfl
    have e0 : (1 : ℝ) = N.factor.field.realValue (Fin.append (Fin.append
        (N.factor.ordinary p) (0 : Space N.profiles.count)) (fun _ : Fin 1 => (0 : ℝ))) := by
      rw [← hnorm]; rfl
    rw [e1, e0]
    exact hL


/-- The signed clock at the ends of a subarc is strictly ordered. -/
theorem subarc_orientationD {P : ScalarIdentityPiece A} (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (hm : N.statePower = 1) (hc : N.clockPower = 0)
    (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish) :
    (C.sign : ℝ) * logClockAlong P V curve start <
      (C.sign : ℝ) * logClockAlong P V curve finish ∨
    (C.sign : ℝ) * logClockAlong P V curve finish <
      (C.sign : ℝ) * logClockAlong P V curve start := by
  obtain ⟨W, hmono, _, _⟩ := path_log_clock_signedD P N hm hc V hV curve h.ordered
    (fun s _ => h.solution s)
    (fun s hs => h.admissible s hs) C.sign C.sign_cases
  rcases hmono with hinc | hdec
  · left
    exact hinc (left_mem_Icc.mpr h.ordered.le) (right_mem_Icc.mpr h.ordered.le)
      h.ordered
  · right
    exact hdec (left_mem_Icc.mpr h.ordered.le) (right_mem_Icc.mpr h.ordered.le)
      h.ordered


/-- The state powers of annulus data fitting a frame are bounded by the
frame. -/
theorem l2_beta_boundD {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {ε : ℝ} (N : AnnulusData P ε) (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (j : Fin N.profiles.count) : |(N.profiles.statePower j : ℝ)| ≤ frameBetaMax F :=
  le_frameBetaMax F _ (hfit.1.2 j)

#print axioms annulus_log_dynamicsD
#print axioms path_log_clock_signedD
#print axioms path_clock_factsD
#print axioms subarc_orientationD

end Hilbert16.TerminalAnnuli
