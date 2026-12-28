import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.ReparamIcc
/-!
# Actual box paths in normalized clocks

Along an actual path of a nozero box with nonzero time exponent `λ`, the
chart clock `τ` moves with the clock velocity and the chart state with
`z' = (τ'/τ) B τ^λ f(η, X(τ), z)`. Normalizing any regular clock between two
times of the path to `[0, 1]` gives the state as a solution of the normalized
equation. For the power clock `v = B τ^λ` the normalized equation is the
power-clock passage, so the passage transfer between two times of an actual
path is the actual state.
Source: 10-terminal.tex:143-194.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter
open scoped Topology

/-- A regular clock between two times, normalized to `[0, 1]`: the state is a
solution of the normalized equation on the whole unit interval. -/
theorem normalized_clock {θ z θ' G : ℝ → ℝ} {t₁ t₂ : ℝ} (hne : t₁ ≠ t₂)
    (hθ : ∀ s ∈ uIcc t₁ t₂, HasDerivAt θ (θ' s) s) (hθ0 : ∀ s ∈ uIcc t₁ t₂, θ' s ≠ 0)
    (hz : ∀ s ∈ uIcc t₁ t₂, HasDerivAt z (G s * θ' s) s) :
    θ t₁ ≠ θ t₂ ∧ ∃ W : ℝ → ℝ, W 0 = z t₁ ∧ W 1 = z t₂ ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∃ s ∈ uIcc t₁ t₂, (θ s - θ t₁) / (θ t₂ - θ t₁) = u ∧ W u = z s ∧
        HasDerivAt W ((θ t₂ - θ t₁) * G s) u := by
  set a := min t₁ t₂ with ha
  set b := max t₁ t₂ with hb
  have hab : a < b := min_lt_max.mpr hne
  have hI : uIcc t₁ t₂ = Icc a b := rfl
  rw [hI] at hθ hθ0 hz
  have ht₁ : t₁ ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht₂ : t₂ ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨_, hmono, _, _⟩ := clock_reparam_Icc hab hθ hθ0 hz
  have hL : θ t₁ ≠ θ t₂ := by
    intro h
    rcases hmono with hm | hm
    · exact hne (hm.injOn ht₁ ht₂ h)
    · exact hne (hm.injOn ht₁ ht₂ h)
  refine ⟨hL, ?_⟩
  set L := θ t₂ - θ t₁ with hLdef
  have hL0 : L ≠ 0 := sub_ne_zero.mpr (Ne.symm hL)
  set σ : ℝ → ℝ := fun s => (θ s - θ t₁) / L with hσ
  have hσd : ∀ s ∈ Icc a b, HasDerivAt σ (θ' s / L) s := fun s hs =>
    ((hθ s hs).sub_const (θ t₁)).div_const L
  have hσ0 : ∀ s ∈ Icc a b, θ' s / L ≠ 0 := fun s hs => div_ne_zero (hθ0 s hs) hL0
  have hzd : ∀ s ∈ Icc a b, HasDerivAt z ((L * G s) * (θ' s / L)) s := by
    intro s hs
    have e : (L * G s) * (θ' s / L) = G s * θ' s := by field_simp
    rw [e]; exact hz s hs
  obtain ⟨W, _, hW, hWd⟩ := clock_reparam_Icc hab hσd hσ0 hzd
  have hσ1 : σ t₁ = 0 := by simp [hσ]
  have hσ2 : σ t₂ = 1 := by simp only [hσ]; exact div_self hL0
  refine ⟨W, ?_, ?_, fun u hu => ?_⟩
  · rw [← hσ1]; exact hW t₁ ht₁
  · rw [← hσ2]; exact hW t₂ ht₂
  · have hσc : ContinuousOn σ (uIcc t₁ t₂) := by
      rw [hI]
      exact fun s hs => (hσd s hs).continuousAt.continuousWithinAt
    have hivt := intermediate_value_uIcc hσc
    have hu' : u ∈ uIcc (σ t₁) (σ t₂) := by
      rw [hσ1, hσ2, uIcc_of_le zero_le_one]; exact hu
    obtain ⟨s, hs, hsu⟩ := hivt hu'
    rw [hI] at hs
    refine ⟨s, hs, hsu, ?_, ?_⟩
    · rw [← hsu]; exact hW s hs
    · rw [← hsu]; exact hWd s hs

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The prepared scalar of a box at a region point. -/
theorem box_scalar_eq {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (p : Space a) (z : Plane) (hz : Fin.append p (planeCoordinates z) ∈ P.region) :
    P.scalar p (P.coordinate (Fin.append p (planeCoordinates z))) =
      N.amplitude p * Real.rpow (P.coordinate (Fin.append p (planeCoordinates z))).1
        (N.clockPower : ℝ) *
      N.factor.value p (N.profiles.value p (P.coordinate (Fin.append p (planeCoordinates z))).1 1)
        (P.coordinate (Fin.append p (planeCoordinates z))).2 := by
  have h := N.identity _ hz
  simp only at h
  rw [append_castAdd_param p z] at h
  exact h

/-- Chart dynamics of a box along an actual path. -/
theorem box_chart_dynamics {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane) (s : ℝ)
    (hsol : HasDerivAt curve (V.toFun (curve s)) s)
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region) :
    HasDerivAt (fun s => (chartAlong P V curve s).1)
      (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s)))) s ∧
    P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) ≠ 0 ∧
    HasDerivAt (fun s => (chartAlong P V curve s).2)
      (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
        (chartAlong P V curve s).1 *
        (N.amplitude (A.parameter V) * Real.rpow (chartAlong P V curve s).1 (N.clockPower : ℝ) *
          N.factor.value (A.parameter V)
            (N.profiles.value (A.parameter V) (chartAlong P V curve s).1 1)
            (chartAlong P V curve s).2)) s := by
  obtain ⟨hτd, hzd⟩ := chartAlong_hasDerivAt P V hV curve s hsol hs
  set p := A.parameter V with hp
  set x := Fin.append p (planeCoordinates (curve s)) with hx
  refine ⟨hτd, P.clock_nonzero x hs, ?_⟩
  have hτ : 0 < (chartAlong P V curve s).1 := P.positive_clock x hs
  have hbal := P.field_identity p (curve s) hs
  simp only at hbal
  have hrec : A.field p = V := A.recovery V hV
  rw [hrec] at hbal
  have hval : fderiv ℝ (fun w : Plane => (P.coordinate (Fin.append p (planeCoordinates w))).2)
      (curve s) (V.toFun (curve s)) =
      P.clockVelocity x / (chartAlong P V curve s).1 * P.scalar p (chartAlong P V curve s) := by
    have hτ' : (P.coordinate x).1 ≠ 0 := hτ.ne'
    field_simp
    have : (chartAlong P V curve s) = P.coordinate x := rfl
    rw [this]
    linarith [hbal]
  rw [hval, show chartAlong P V curve s = P.coordinate x from rfl, box_scalar_eq N p (curve s) hs]
  at hzd
  exact hzd

/-- The power clock `B τ^λ` along a curve. -/
def powerClockAlong {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ) : ℝ :=
  N.amplitude (A.parameter V) * Real.rpow (chartAlong P V curve s).1 (N.clockPower : ℝ)

/-- Power-clock dynamics: `v' = λ v τ'/τ` and `z' = (f/λ) v'`. -/
theorem box_power_dynamics {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (hlam : N.clockPower ≠ 0)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane) (s : ℝ)
    (hsol : HasDerivAt curve (V.toFun (curve s)) s)
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region) :
    HasDerivAt (powerClockAlong N V curve)
      ((N.clockPower : ℝ) * powerClockAlong N V curve s *
        (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
          (chartAlong P V curve s).1)) s ∧
    (N.clockPower : ℝ) * powerClockAlong N V curve s *
        (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
          (chartAlong P V curve s).1) ≠ 0 ∧
    HasDerivAt (fun s => (chartAlong P V curve s).2)
      (N.factor.value (A.parameter V)
          (N.profiles.value (A.parameter V) (chartAlong P V curve s).1 1)
          (chartAlong P V curve s).2 / (N.clockPower : ℝ) *
        ((N.clockPower : ℝ) * powerClockAlong N V curve s *
          (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
            (chartAlong P V curve s).1))) s := by
  obtain ⟨hτd, hcv, hzd⟩ := box_chart_dynamics N V hV curve s hsol hs
  set x := Fin.append (A.parameter V) (planeCoordinates (curve s)) with hx
  have hτ : 0 < (chartAlong P V curve s).1 := P.positive_clock x hs
  have hB : 0 < N.amplitude (A.parameter V) := by
    have := N.amplitude_positive x hs
    rwa [hx, append_castAdd_param] at this
  have hlam' : (N.clockPower : ℝ) ≠ 0 := by exact_mod_cast hlam
  set τ := (chartAlong P V curve s).1 with hτdef
  set q : ℝ := (N.clockPower : ℝ) with hq
  have hrp : HasDerivAt (fun s => Real.rpow (chartAlong P V curve s).1 q)
      (q * Real.rpow τ (q - 1) * P.clockVelocity x) s := by
    exact (Real.hasDerivAt_rpow_const (x := τ) (p := q) (Or.inl hτ.ne')).comp s hτd
  have hv : HasDerivAt (powerClockAlong N V curve)
      (N.amplitude (A.parameter V) * (q * Real.rpow τ (q - 1) * P.clockVelocity x)) s :=
    hrp.const_mul _
  have hpow : Real.rpow τ (q - 1) = Real.rpow τ q / τ := by
    rw [Real.rpow_eq_pow, Real.rpow_eq_pow, Real.rpow_sub hτ, Real.rpow_one]
  have hvpos : 0 < powerClockAlong N V curve s := by
    unfold powerClockAlong
    exact mul_pos hB (Real.rpow_pos_of_pos hτ _)
  refine ⟨?_, ?_, ?_⟩
  · convert hv using 1
    unfold powerClockAlong
    rw [hpow]
    field_simp
    rfl
  · exact mul_ne_zero (mul_ne_zero hlam' hvpos.ne') (div_ne_zero hcv hτ.ne')
  · convert hzd using 1
    unfold powerClockAlong
    field_simp
    rfl

#print axioms normalized_clock
#print axioms box_chart_dynamics
#print axioms box_power_dynamics

end Hilbert16.BoxKernels
