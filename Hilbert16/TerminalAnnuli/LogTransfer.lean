import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
import Hilbert16.TerminalAnnuli.MixedUnique
import Hilbert16.TerminalAnnuli.ReparamIcc
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# The mixed transfer computes logarithmic state displacements

Along any solution path inside a linear zero-time-power annulus, known on a
closed time interval, the logarithmic state is a function of the
logarithmic clock solving `v' = A₀ F(X)`. For admitted mixed arguments built
from its clock-ordered ends, the chosen mixed passage ends at the normalized
state displacement `v_R - v_L - A₀ L`.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The logarithmic state of a path known on a closed interval, as a function
of the logarithmic clock. -/
theorem path_log_clock (P : ScalarIdentityPiece A) {ε : ℝ} (N : AnnulusForm P ε)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) (V : PolynomialVectorField)
    (hV : V.DegreeLE d) (γ : ℝ → Plane) {α β : ℝ} (hαβ : α < β)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region) :
    ∃ W : ℝ → ℝ,
      (StrictMonoOn (logClockAlong P V γ) (Icc α β) ∨
        StrictAntiOn (logClockAlong P V γ) (Icc α β)) ∧
      (∀ s ∈ Icc α β, W (logClockAlong P V γ s) = logStateAlong P V γ s) ∧
      ∀ s ∈ Icc α β, HasDerivAt W
        (N.amplitude (A.parameter V) * N.factor.field.realValue (Fin.append (Fin.append
          (N.factor.ordinary (A.parameter V))
          (logTrajProfiles N.profiles.clockPower N.profiles.statePower
            (fun j => N.profiles.coefficient j (A.parameter V))
            (logClockAlong P V γ s) (W (logClockAlong P V γ s))))
          (fun _ : Fin 1 => (0 : ℝ)))) (logClockAlong P V γ s) := by
  set p := A.parameter V with hp
  set θ := logClockAlong P V γ with hθ
  set v := logStateAlong P V γ with hv
  set θ' : ℝ → ℝ := fun s =>
    P.clockVelocity (Fin.append p (planeCoordinates (γ s))) / (chartAlong P V γ s).1 with hθ'
  set G : ℝ → ℝ := fun s => N.amplitude p * N.factor.value p
    (N.profiles.value p (chartAlong P V γ s).1 (chartAlong P V γ s).2) 0 with hG
  have hdyn : ∀ s ∈ Icc α β,
      HasDerivAt θ (θ' s) s ∧ θ' s ≠ 0 ∧ HasDerivAt v (G s * θ' s) s := fun s hs =>
    annulus_log_dynamics P N hm hc V hV γ s (hγ s hs) (hreg s hs)
  obtain ⟨W, hmono, hleft, hder⟩ := clock_reparam_Icc hαβ (fun s hs => (hdyn s hs).1)
    (fun s hs => (hdyn s hs).2.1) (fun s hs => (hdyn s hs).2.2)
  refine ⟨W, hmono, hleft, fun s hs => ?_⟩
  have hd := hder s hs
  have hτ : 0 < (chartAlong P V γ s).1 := P.positive_clock _ (hreg s hs)
  have hu : 0 < (chartAlong P V γ s).2 := N.positive_state _ (hreg s hs)
  have hX : logTrajProfiles N.profiles.clockPower N.profiles.statePower
      (fun j => N.profiles.coefficient j p) (θ s) (W (θ s)) =
      N.profiles.value p (chartAlong P V γ s).1 (chartAlong P V γ s).2 := by
    funext j
    rw [hleft s hs]
    simp only [logTrajProfiles]
    rw [profiles_value_eq_exp N.profiles p _ _ hτ hu j]
    rfl
  convert hd using 1
  rw [hX]
  rfl

/-- The signed version: with clock `s log τ`, `s = ±1`, the state solves the
logarithmic equation with amplitude `s A₀` and clock powers `s a`. -/
theorem path_log_clock_signed (P : ScalarIdentityPiece A) {ε : ℝ} (N : AnnulusForm P ε)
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
    annulus_log_dynamics P N hm hc V hV γ s (hγ s hs) (hreg s hs)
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

variable {nL nR r k : ℕ}

/-- The chosen mixed passage ends at the normalized logarithmic displacement. -/
theorem log_transfer_eq (D : LogSpecData nL nR r k) (M : MixedRoom D.spec) (ord : Space k)
    (A₀ : ℝ) (hκ : (D.κ : ℝ) * |A₀| = A₀) (χ : Fin r → ℝ) (W : ℝ → ℝ) (θL L : ℝ)
    (hL : 0 < L)
    (hv : ∀ θ ∈ Icc θL (θL + L), HasDerivAt W
      (A₀ * D.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles D.a D.β χ θ (W θ))) (fun _ : Fin 1 => (0 : ℝ)))) θ)
    (hnorm : D.factor.realValue (Fin.append (Fin.append ord (0 : Space r))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (x : MixedPoint D.spec) (hx : x ∈ M.domain)
    (hxL : mixedLength _ _ _ x = L) (hxW : mixedSlope _ _ _ x = |A₀| * L)
    (hxE : mixedLeft _ _ _ x = fun i => logTrajProfiles D.a D.β χ θL (W θL) (D.σ (.inl i)))
    (hxH : mixedRight _ _ _ x = fun i =>
      logTrajProfiles D.a D.β χ (θL + L) (W (θL + L)) (D.σ (.inr i)) *
        Real.exp (-(D.β (D.σ (.inr i)) : ℝ) * (W (θL + L) - W θL - A₀ * L)))
    (hxP : mixedParam _ _ _ x = Fin.snoc (α := fun _ => ℝ) ord A₀)
    (hxz : mixedInput _ _ _ x = 0) :
    M.solution x 1 = W (θL + L) - W θL - A₀ * L := by
  have hy := log_recovery D ord A₀ hκ χ W θL L hL hv hnorm x hxL hxW hxE hxH hxP
  have heq := M.actual_unique x hx (fun t => W (θL + L * t) - W θL - A₀ * L * t)
    (by simp [hxz]) hy
  have h1 := heq (right_mem_Icc.mpr zero_le_one)
  simp only [mul_one] at h1
  exact h1.symm

#print axioms path_log_clock
#print axioms log_transfer_eq
#print axioms path_log_clock_signed

end Hilbert16.TerminalAnnuli
