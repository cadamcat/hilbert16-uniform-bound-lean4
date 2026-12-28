import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LogField
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedSolution
/-!
# Logarithmic trajectories are undamped mixed passages

Let `v` solve `v' = A₀ F(X(θ))` on `[θ_L, θ_L + L]`, with profiles
`X_j(θ) = χ_j exp(a_j θ + β_j v(θ))` and `F(0) = 1`. The normalized state
`z(t) = v(θ_L + L t) - v(θ_L) - A₀ L t` solves the undamped mixed equation of
the logarithmic spec, at length `L`, clock `W = |A₀| L`, left amplitudes
`X_j(θ_L)` and right amplitudes `X_j(θ_R) e^{-β_j z(1)}`. The right
amplitudes therefore depend only on `τ_R`, `u_L` and `A₀ L` (right-amplitude
cancellation).
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {nL nR r k : ℕ}

/-- Logarithmic profiles along a trajectory. -/
def logTrajProfiles (a β : Fin r → ℚ) (χ : Fin r → ℝ) (θ v : ℝ) : Space r :=
  fun j => χ j * Real.exp ((a j : ℝ) * θ + (β j : ℝ) * v)

theorem logProfilesReal_inl (σ : Fin nL ⊕ Fin nR ≃ Fin r) (β : Fin r → ℚ)
    (E : Space nL) (H : Space nR) (z : ℝ) (i : Fin nL) :
    logProfilesReal σ β E H z (σ (.inl i)) = E i * Real.exp ((β (σ (.inl i)) : ℝ) * z) := by
  simp [logProfilesReal]

theorem logProfilesReal_inr (σ : Fin nL ⊕ Fin nR ≃ Fin r) (β : Fin r → ℚ)
    (E : Space nL) (H : Space nR) (z : ℝ) (i : Fin nR) :
    logProfilesReal σ β E H z (σ (.inr i)) = H i * Real.exp ((β (σ (.inr i)) : ℝ) * z) := by
  simp [logProfilesReal]

/-- The recovery identity. -/
theorem log_recovery (D : LogSpecData nL nR r k) (ord : Space k) (A₀ : ℝ)
    (hκ : (D.κ : ℝ) * |A₀| = A₀) (χ : Fin r → ℝ) (v : ℝ → ℝ) (θL L : ℝ) (hL : 0 < L)
    (hv : ∀ θ ∈ Icc θL (θL + L), HasDerivAt v
      (A₀ * D.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles D.a D.β χ θ (v θ))) (fun _ : Fin 1 => (0 : ℝ)))) θ)
    (hnorm : D.factor.realValue (Fin.append (Fin.append ord (0 : Space r))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (x : MixedPoint D.spec)
    (hxL : mixedLength _ _ _ x = L) (hxW : mixedSlope _ _ _ x = |A₀| * L)
    (hxE : mixedLeft _ _ _ x = fun i => logTrajProfiles D.a D.β χ θL (v θL) (D.σ (.inl i)))
    (hxH : mixedRight _ _ _ x = fun i =>
      logTrajProfiles D.a D.β χ (θL + L) (v (θL + L)) (D.σ (.inr i)) *
        Real.exp (-(D.β (D.σ (.inr i)) : ℝ) * (v (θL + L) - v θL - A₀ * L)))
    (hxP : mixedParam _ _ _ x = Fin.snoc (α := fun _ => ℝ) ord A₀) :
    ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => v (θL + L * t) - v θL - A₀ * L * t)
      (mixedField D.spec x t (v (θL + L * t) - v θL - A₀ * L * t)) t := by
  intro t ht
  have hθ : θL + L * t ∈ Icc θL (θL + L) := by
    constructor
    · nlinarith [ht.1]
    · nlinarith [ht.2]
  have hlin : HasDerivAt (fun t : ℝ => θL + L * t) L t := by
    simpa using ((hasDerivAt_id t).const_mul L).const_add θL
  have hcomp := (hv _ hθ).comp t hlin
  have hd := (hcomp.sub_const (v θL)).sub ((hasDerivAt_id t).const_mul (A₀ * L))
  have hfun : ((fun x => (v ∘ fun t => θL + L * t) x - v θL) - fun y => A₀ * L * id y) =
      (fun t => v (θL + L * t) - v θL - A₀ * L * t) := by
    funext s; simp
  rw [hfun] at hd
  convert hd using 1
  -- the field value
  have hc : (D.κ : ℝ) * (mixedSlope _ _ _ x / mixedLength _ _ _ x) = A₀ := by
    rw [hxW, hxL, mul_div_assoc, div_self hL.ne', mul_one, hκ]
  set z : ℝ := v (θL + L * t) - v θL - A₀ * L * t with hz
  have hprof : logProfilesReal D.σ D.β
      (mixedProfiles D.spec.left (mixedLength _ _ _ x) (mixedSlope _ _ _ x) t
        (mixedLeft _ _ _ x))
      (mixedProfiles D.spec.right (mixedLength _ _ _ x) (mixedSlope _ _ _ x) (1 - t)
        (mixedRight _ _ _ x)) z =
      logTrajProfiles D.a D.β χ (θL + L * t) (v (θL + L * t)) := by
    funext j
    rcases hj : D.σ.symm j with i | i
    · obtain rfl : j = D.σ (.inl i) := by rw [← hj, Equiv.apply_symm_apply]
      erw [logProfilesReal_inl]
      have hr : D.spec.left.rate (mixedSlope _ _ _ x / mixedLength _ _ _ x) i =
          -((D.a (D.σ (.inl i)) : ℝ) + (D.β (D.σ (.inl i)) : ℝ) * A₀) := by
        show (logLeftRates D.σ D.a D.β D.κ).rate _ i = _
        rw [logLeftRates_rate, hc]
      show mixedLeft _ _ _ x i * Real.exp (-D.spec.left.rate
          (mixedSlope _ _ _ x / mixedLength _ _ _ x) i * mixedLength _ _ _ x * t) *
          Real.exp ((D.β (D.σ (.inl i)) : ℝ) * z) = _
      rw [hr, hxL, hxE]
      simp only [logTrajProfiles]
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      rw [hz]; ring
    · obtain rfl : j = D.σ (.inr i) := by rw [← hj, Equiv.apply_symm_apply]
      erw [logProfilesReal_inr]
      have hr : D.spec.right.rate (mixedSlope _ _ _ x / mixedLength _ _ _ x) i =
          (D.a (D.σ (.inr i)) : ℝ) + (D.β (D.σ (.inr i)) : ℝ) * A₀ := by
        show (logRightRates D.σ D.a D.β D.κ).rate _ i = _
        rw [logRightRates_rate, hc]
      show mixedRight _ _ _ x i * Real.exp (-D.spec.right.rate
          (mixedSlope _ _ _ x / mixedLength _ _ _ x) i * mixedLength _ _ _ x * (1 - t)) *
          Real.exp ((D.β (D.σ (.inr i)) : ℝ) * z) = _
      rw [hr, hxL, hxH]
      simp only [logTrajProfiles]
      rw [mul_assoc, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 2
      rw [hz]; ring
  have hfield : mixedField D.spec x t z = L * (A₀ * D.factor.realValue (Fin.append
      (Fin.append ord (logTrajProfiles D.a D.β χ (θL + L * t) (v (θL + L * t))))
      (fun _ : Fin 1 => (0 : ℝ))) - A₀) := by
    have key := logField_realValue D.σ D.β D.factor D.Amax D.Amax_pos
      (mixedProfiles D.spec.left (mixedLength _ _ _ x) (mixedSlope _ _ _ x) t
        (mixedLeft _ _ _ x))
      (mixedProfiles D.spec.right (mixedLength _ _ _ x) (mixedSlope _ _ _ x) (1 - t)
        (mixedRight _ _ _ x)) z (mixedParam _ _ _ x)
    unfold mixedField
    erw [key, hprof, hxP, hxL]
    have h1 : (fun i : Fin k => (Fin.snoc (α := fun _ => ℝ) ord A₀ : Space (k + 1))
        (Fin.castSucc i)) = ord := by
      funext i; simp
    have h2 : (Fin.snoc (α := fun _ => ℝ) ord A₀ : Space (k + 1)) (Fin.last k) = A₀ := by
      simp
    rw [h1, h2, hnorm]
    ring
  rw [hfield]
  ring

#print axioms log_recovery

end Hilbert16.TerminalAnnuli
