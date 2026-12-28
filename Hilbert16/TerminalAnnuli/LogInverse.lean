import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LogField
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.LogTransfer
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
/-!
# Mixed passages are logarithmic trajectories

The converse of the recovery identity: with left amplitudes at `(θ_L, v_L)`
and right amplitudes after cancellation, the reassembled profiles at every
normalized state `z` are the logarithmic profiles at clock `θ_L + L t` and
state `v_L + A₀ L t + z`. Hence the chosen mixed passage, shifted by the
mean drift, solves the logarithmic equation on the whole clock interval.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {nL nR r k : ℕ}

/-- The profile identity at every normalized state. -/
theorem log_profiles_identity (D : LogSpecData nL nR r k) (A₀ : ℝ)
    (hκ : (D.κ : ℝ) * |A₀| = A₀) (χ : Fin r → ℝ) (θL vL L : ℝ) (hL : 0 < L)
    (x : MixedPoint D.spec)
    (hxL : mixedLength _ _ _ x = L) (hxW : mixedSlope _ _ _ x = |A₀| * L)
    (hxE : mixedLeft _ _ _ x = fun i => logTrajProfiles D.a D.β χ θL vL (D.σ (.inl i)))
    (hxH : mixedRight _ _ _ x = fun i => χ (D.σ (.inr i)) *
      Real.exp ((D.a (D.σ (.inr i)) : ℝ) * (θL + L) + (D.β (D.σ (.inr i)) : ℝ) * vL +
        (D.β (D.σ (.inr i)) : ℝ) * (A₀ * L)))
    (t z : ℝ) :
    logProfilesReal D.σ D.β
      (mixedProfiles D.spec.left (mixedLength _ _ _ x) (mixedSlope _ _ _ x) t
        (mixedLeft _ _ _ x))
      (mixedProfiles D.spec.right (mixedLength _ _ _ x) (mixedSlope _ _ _ x) (1 - t)
        (mixedRight _ _ _ x)) z =
      logTrajProfiles D.a D.β χ (θL + L * t) (vL + A₀ * L * t + z) := by
  have hc : (D.κ : ℝ) * (mixedSlope _ _ _ x / mixedLength _ _ _ x) = A₀ := by
    rw [hxW, hxL, mul_div_assoc, div_self hL.ne', mul_one, hκ]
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
    ring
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
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring

/-- The chosen mixed passage, shifted by the mean drift, is a logarithmic
trajectory on the whole clock interval. -/
theorem log_inverse_recovery (D : LogSpecData nL nR r k) (M : MixedRoom D.spec) (ord : Space k)
    (A₀ : ℝ) (hκ : (D.κ : ℝ) * |A₀| = A₀) (χ : Fin r → ℝ) (θL vL L : ℝ) (hL : 0 < L)
    (hnorm : D.factor.realValue (Fin.append (Fin.append ord (0 : Space r))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (x : MixedPoint D.spec) (hx : x ∈ M.domain)
    (hxL : mixedLength _ _ _ x = L) (hxW : mixedSlope _ _ _ x = |A₀| * L)
    (hxE : mixedLeft _ _ _ x = fun i => logTrajProfiles D.a D.β χ θL vL (D.σ (.inl i)))
    (hxH : mixedRight _ _ _ x = fun i => χ (D.σ (.inr i)) *
      Real.exp ((D.a (D.σ (.inr i)) : ℝ) * (θL + L) + (D.β (D.σ (.inr i)) : ℝ) * vL +
        (D.β (D.σ (.inr i)) : ℝ) * (A₀ * L)))
    (hxP : mixedParam _ _ _ x = Fin.snoc (α := fun _ => ℝ) ord A₀) :
    ∀ ϑ ∈ Icc θL (θL + L), HasDerivAt
      (fun ϑ => vL + A₀ * (ϑ - θL) + M.solution x ((ϑ - θL) / L))
      (A₀ * D.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles D.a D.β χ ϑ (vL + A₀ * (ϑ - θL) + M.solution x ((ϑ - θL) / L))))
        (fun _ : Fin 1 => (0 : ℝ)))) ϑ := by
  intro ϑ hϑ
  set t := (ϑ - θL) / L with ht
  have htI : t ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by linarith [hϑ.1]) hL.le
    · rw [div_le_one hL]; linarith [hϑ.2]
  have hz := ((M.solution_spec x hx).2 t htI).1
  have hlin : HasDerivAt (fun ϑ : ℝ => (ϑ - θL) / L) (1 / L) ϑ := by
    simpa using ((hasDerivAt_id ϑ).sub_const θL).div_const L
  have hcomp := hz.comp ϑ hlin
  have hd := ((hasDerivAt_const ϑ vL).add (((hasDerivAt_id ϑ).sub_const θL).const_mul A₀)).add
    hcomp
  have hfun : (((fun _ : ℝ => vL) + fun y => A₀ * (id y - θL)) +
      M.solution x ∘ fun ϑ => (ϑ - θL) / L) =
      fun ϑ => vL + A₀ * (ϑ - θL) + M.solution x ((ϑ - θL) / L) := by
    funext s; simp
  rw [hfun] at hd
  convert hd using 1
  -- value of the field
  have hspec : D.spec.field = logField D.σ D.β D.factor D.Amax D.Amax_pos := rfl
  have hfield : mixedField D.spec x t (M.solution x t) = L * (A₀ * (D.factor.realValue
      (Fin.append (Fin.append ord (logTrajProfiles D.a D.β χ (θL + L * t)
        (vL + A₀ * L * t + M.solution x t))) (fun _ : Fin 1 => (0 : ℝ))) - 1)) := by
    have key := logField_realValue D.σ D.β D.factor D.Amax D.Amax_pos
      (mixedProfiles D.spec.left (mixedLength _ _ _ x) (mixedSlope _ _ _ x) t
        (mixedLeft _ _ _ x))
      (mixedProfiles D.spec.right (mixedLength _ _ _ x) (mixedSlope _ _ _ x) (1 - t)
        (mixedRight _ _ _ x)) (M.solution x t) (mixedParam _ _ _ x)
    unfold mixedField
    erw [key, log_profiles_identity D A₀ hκ χ θL vL L hL x hxL hxW hxE hxH, hxP, hxL]
    have h1 : (fun i : Fin k => (Fin.snoc (α := fun _ => ℝ) ord A₀ : Space (k + 1))
        (Fin.castSucc i)) = ord := by funext i; simp
    have h2 : (Fin.snoc (α := fun _ => ℝ) ord A₀ : Space (k + 1)) (Fin.last k) = A₀ := by simp
    rw [h1, h2, hnorm]
  have hθt : θL + L * t = ϑ := by rw [ht]; field_simp; ring
  have hAt : A₀ * L * t = A₀ * (ϑ - θL) := by rw [ht]; field_simp
  rw [hfield, hθt, hAt]
  field_simp
  ring

#print axioms log_profiles_identity
#print axioms log_inverse_recovery

end Hilbert16.TerminalAnnuli
