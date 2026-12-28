import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LogField
import Hilbert16.TerminalAnnuli.LogInverse
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogSpec
/-!
# The logarithmic spec in the reversed clock

In the clock `-θ` the clock powers and the amplitude change sign, every
profile rate changes sign, so the left and right layer lists are exchanged
and `κ` changes sign. The bounded field is the same up to exchanging the two
layer blocks, and the parameter center changes the sign of its amplitude
coordinate. Logarithmic trajectories reverse accordingly.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {nL nR r k : ℕ}

theorem logProfiles_swap (σ : Fin nL ⊕ Fin nR ≃ Fin r) (β : Fin r → ℚ)
    (E : ComplexSpace nR) (H : ComplexSpace nL) (z : ℂ) :
    logProfiles ((Equiv.sumComm (Fin nR) (Fin nL)).trans σ) β E H z =
      logProfiles σ β H E z := by
  funext j
  simp only [logProfiles, Equiv.symm_trans_apply, Equiv.sumComm_symm, Equiv.sumComm_apply]
  rcases σ.symm j with i | i <;> rfl

theorem logLeftRates_swap (σ : Fin nL ⊕ Fin nR ≃ Fin r) (a β : Fin r → ℚ) (κ : ℚ) (c : ℝ)
    (i : Fin nR) :
    (logLeftRates ((Equiv.sumComm (Fin nR) (Fin nL)).trans σ) (fun j => -a j) β (-κ)).rate c i =
      (logRightRates σ a β κ).rate c i := by
  simp only [MixedRateList.rate, logLeftRates, logRightRates, Equiv.trans_apply,
    Equiv.sumComm_apply, Sum.swap_inl]
  push_cast
  ring

theorem logRightRates_swap (σ : Fin nL ⊕ Fin nR ≃ Fin r) (a β : Fin r → ℚ) (κ : ℚ) (c : ℝ)
    (i : Fin nL) :
    (logRightRates ((Equiv.sumComm (Fin nR) (Fin nL)).trans σ) (fun j => -a j) β (-κ)).rate c i =
      (logLeftRates σ a β κ).rate c i := by
  simp only [MixedRateList.rate, logLeftRates, logRightRates, Equiv.trans_apply,
    Equiv.sumComm_apply, Sum.swap_inr]
  push_cast
  ring

/-- Change the sign of the amplitude coordinate of a parameter block. -/
def ampFlip (q : Space (k + 1)) : Space (k + 1) :=
  Fin.snoc (α := fun _ => ℝ) (fun i => q (Fin.castSucc i)) (-q (Fin.last k))

/-- Change the sign of the amplitude coordinate of a complex parameter block. -/
def campFlip (η : ComplexSpace (k + 1)) : ComplexSpace (k + 1) :=
  Fin.snoc (α := fun _ => ℂ) (fun i => η (Fin.castSucc i)) (-η (Fin.last k))

@[simp] theorem campFlip_castSucc (η : ComplexSpace (k + 1)) (i : Fin k) :
    campFlip η (Fin.castSucc i) = η (Fin.castSucc i) := by
  simp [campFlip]

@[simp] theorem campFlip_last (η : ComplexSpace (k + 1)) :
    campFlip η (Fin.last k) = -η (Fin.last k) := by
  simp [campFlip]

theorem campFlip_dist_lt (η : ComplexSpace (k + 1)) (c : Space (k + 1)) {R : ℝ}
    (h : ‖η - complexify (ampFlip c)‖ < R) :
    ‖campFlip η - complexify c‖ < R := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) h
  have hc := (pi_norm_lt_iff hR).mp h
  refine (pi_norm_lt_iff hR).mpr (fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have h1 := hc (Fin.last k)
    simp only [Pi.sub_apply, complexify, ampFlip, Fin.snoc_last, Complex.ofReal_neg,
      sub_neg_eq_add] at h1
    simp only [Pi.sub_apply, campFlip_last, complexify]
    rw [show -η (Fin.last k) - (c (Fin.last k) : ℂ) = -(η (Fin.last k) + (c (Fin.last k) : ℂ))
      by ring, norm_neg]
    exact h1
  · have h1 := hc (Fin.castSucc j)
    simp only [Pi.sub_apply, complexify, ampFlip, Fin.snoc_castSucc] at h1
    simp only [Pi.sub_apply, campFlip_castSucc, complexify]
    exact h1

/-- The logarithmic spec data in the reversed clock. -/
def LogSpecData.reverse (D : LogSpecData nL nR r k) : LogSpecData nR nL r k where
  σ := (Equiv.sumComm (Fin nR) (Fin nL)).trans D.σ
  a := fun j => -D.a j
  β := D.β
  κ := -D.κ
  factor := D.factor
  Amax := D.Amax
  Amax_pos := D.Amax_pos
  slope := D.slope
  slope_nonneg := D.slope_nonneg
  lower := D.lower
  lower_pos := D.lower_pos
  fastL := D.fastR
  fastR := D.fastL
  left_fast := fun i hi => by
    have h := logLeftRates_swap D.σ D.a D.β D.κ D.slope i
    rw [h]; exact D.right_fast i hi
  right_fast := fun i hi => by
    have h := logRightRates_swap D.σ D.a D.β D.κ D.slope i
    rw [h]; exact D.left_fast i hi
  limit_pos := fun hs => ⟨fun i => by
      rw [logLeftRates_swap D.σ D.a D.β D.κ D.slope i]; exact (D.limit_pos hs).2 i,
    fun i => by
      rw [logRightRates_swap D.σ D.a D.β D.κ D.slope i]; exact (D.limit_pos hs).1 i⟩
  zero_rates := fun hs => by
    obtain ⟨hL, hR⟩ := D.zero_rates hs
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := hR i
      have e : ((Equiv.sumComm (Fin nR) (Fin nL)).trans D.σ) (Sum.inl i) = D.σ (Sum.inr i) := rfl
      simp only [logLeftRates, logRightRates, e] at this ⊢
      simpa using this
    · have := hL i
      have e : ((Equiv.sumComm (Fin nR) (Fin nL)).trans D.σ) (Sum.inr i) = D.σ (Sum.inl i) := rfl
      simp only [logLeftRates, logRightRates, e] at this ⊢
      simpa using this
  stateRadius := D.stateRadius
  stateRadius_pos := D.stateRadius_pos
  parameterCenter := ampFlip D.parameterCenter
  parameterRadius := D.parameterRadius
  parameterRadius_pos := D.parameterRadius_pos
  profileRadius := D.profileRadius
  profileRadius_pos := D.profileRadius_pos
  room := by
    intro E H z η hE hH hz hη
    have h := D.room H E z (campFlip η) hH hE hz (campFlip_dist_lt η _ hη)
    obtain ⟨h0, h1, h2⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · simpa [wAmp_append] using h0
    · show logArgs ((Equiv.sumComm (Fin nR) (Fin nL)).trans D.σ) D.β _ ∈ D.factor.domain
      have e : logArgs ((Equiv.sumComm (Fin nR) (Fin nL)).trans D.σ) D.β
          (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) =
          logArgs D.σ D.β (Fin.append (Fin.append (Fin.append H E) (fun _ : Fin 1 => z))
            (campFlip η)) := by
        simp only [logArgs, wLeft_append, wRight_append, wState_append, wOrd_append,
          logProfiles_swap, campFlip_castSucc]
      rw [e]; exact h1
    · show logArgs0 _ ∈ D.factor.domain
      have e : logArgs0 (nL := nR) (nR := nL) (r := r)
          (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) =
          logArgs0 (nL := nL) (nR := nR) (r := r)
            (Fin.append (Fin.append (Fin.append H E) (fun _ : Fin 1 => z)) (campFlip η)) := by
        simp only [logArgs0, wOrd_append, campFlip_castSucc]
      rw [e]; exact h2
  flat := by
    intro E H z η hE hH hz hη hEf hHf
    have h := D.flat H E z (campFlip η) hH hE hz (campFlip_dist_lt η _ hη) hHf hEf
    rw [logField_value] at h ⊢
    have e1 : logProfiles ((Equiv.sumComm (Fin nR) (Fin nL)).trans D.σ) D.β E H z =
        logProfiles D.σ D.β H E z := logProfiles_swap D.σ D.β E H z
    have e2 : (fun i => campFlip η (Fin.castSucc i)) = fun i => η (Fin.castSucc i) := by
      funext i; simp
    rw [campFlip_last, e2] at h
    rw [e1]
    have h' := congrArg (fun w => -w) h
    simp only [neg_mul, neg_zero, neg_neg] at h'
    exact h'

/-- Logarithmic trajectories reversed in the clock. -/
theorem log_trajectory_reverse (D : LogSpecData nL nR r k) (ord : Space k) (A₀ : ℝ)
    (χ : Fin r → ℝ) (W : ℝ → ℝ) (θ₁ θ₂ : ℝ)
    (hv : ∀ ϑ ∈ Icc θ₁ θ₂, HasDerivAt W
      (A₀ * D.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles D.a D.β χ ϑ (W ϑ))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ) :
    ∀ ϑ ∈ Icc (-θ₂) (-θ₁), HasDerivAt (fun ϑ => W (-ϑ))
      ((-A₀) * D.reverse.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles D.reverse.a D.reverse.β χ ϑ (W (-ϑ))))
        (fun _ : Fin 1 => (0 : ℝ)))) ϑ := by
  intro ϑ hϑ
  have h0 := (hv (-ϑ) ⟨by linarith [hϑ.2], by linarith [hϑ.1]⟩).comp ϑ (hasDerivAt_neg ϑ)
  have h : HasDerivAt (fun ϑ => W (-ϑ)) _ ϑ := h0
  have hX : logTrajProfiles D.reverse.a D.reverse.β χ ϑ (W (-ϑ)) =
      logTrajProfiles D.a D.β χ (-ϑ) (W (-ϑ)) := by
    funext j
    simp [logTrajProfiles, LogSpecData.reverse]
  rw [hX]
  convert h using 1
  show (-A₀) * D.factor.realValue _ = _
  ring

#print axioms campFlip_dist_lt
#print axioms LogSpecData.reverse
#print axioms log_trajectory_reverse

end Hilbert16.TerminalAnnuli
