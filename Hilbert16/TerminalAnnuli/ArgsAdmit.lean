import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-!
# Admission of logarithmic passage arguments

Passage arguments are admitted by a room when the passage has positive clock
length, the amplitude sign agrees with `κ`, the slope `|A₀|` is below the
maximal slope, every rate at `|A₀|` exceeds half the fast lower bound, the
left and right amplitudes are below the room amplitude, and the ordinary
block lies in the parameter ball.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {nL nR r k : ℕ}

theorem argsFrom_mem_domain (D : LogSpecData nL nR r k) (M : MixedRoom D.spec) (ord : Space k)
    (A₀ : ℝ) (χ : Space r) (θL vL θR : ℝ) (hL : θL < θR)
    (hκ' : (D.κ : ℝ) * A₀ = |A₀|) (hA : A₀ ≠ 0) (hslope : |A₀| < M.maxSlope)
    (hleft : ∀ i, D.lower / 2 < -((D.a (D.σ (.inl i)) : ℝ) + (D.β (D.σ (.inl i)) : ℝ) * A₀))
    (hright : ∀ i, D.lower / 2 < (D.a (D.σ (.inr i)) : ℝ) + (D.β (D.σ (.inr i)) : ℝ) * A₀)
    (hE : ∀ i, |χ (D.σ (.inl i)) *
      Real.exp ((D.a (D.σ (.inl i)) : ℝ) * θL + (D.β (D.σ (.inl i)) : ℝ) * vL)| < M.amp)
    (hH : ∀ i, |χ (D.σ (.inr i)) *
      Real.exp ((D.a (D.σ (.inr i)) : ℝ) * θR + (D.β (D.σ (.inr i)) : ℝ) * vL +
        (D.β (D.σ (.inr i)) : ℝ) * (A₀ * (θR - θL)))| < M.amp)
    (hη : ‖(Fin.snoc (α := fun _ => ℝ) ord A₀ : Space (k + 1)) - D.parameterCenter‖ < M.pSlack) :
    argsFrom D ord A₀ χ θL vL θR ∈ M.domain := by
  have hLpos : 0 < θR - θL := sub_pos.mpr hL
  have hAabs : 0 < |A₀| := abs_pos.mpr hA
  have hc : (D.κ : ℝ) * A₀ * (θR - θL) / (θR - θL) = |A₀| := by
    rw [mul_div_assoc, div_self hLpos.ne', mul_one, hκ']
  have hcκ : (D.κ : ℝ) * |A₀| = A₀ := by
    rcases lt_or_gt_of_ne hA with h | h
    · have : (D.κ : ℝ) * A₀ = -A₀ := by rw [hκ', abs_of_neg h]
      have hk : (D.κ : ℝ) = -1 := by
        have := mul_right_cancel₀ hA (this.trans (by ring : -A₀ = (-1) * A₀))
        exact this
      rw [hk, abs_of_neg h]; ring
    · have : (D.κ : ℝ) * A₀ = A₀ := by rw [hκ', abs_of_pos h]
      have hk : (D.κ : ℝ) = 1 := by
        have := mul_right_cancel₀ hA (this.trans (by ring : A₀ = 1 * A₀))
        exact this
      rw [hk, abs_of_pos h]; ring
  have hrateL : ∀ i : Fin nL, D.spec.left.rate |A₀| i =
      -((D.a (D.σ (.inl i)) : ℝ) + (D.β (D.σ (.inl i)) : ℝ) * A₀) := by
    intro i
    show (logLeftRates D.σ D.a D.β D.κ).rate _ i = _
    rw [logLeftRates_rate, hcκ]
  have hrateR : ∀ i : Fin nR, D.spec.right.rate |A₀| i =
      (D.a (D.σ (.inr i)) : ℝ) + (D.β (D.σ (.inr i)) : ℝ) * A₀ := by
    intro i
    show (logRightRates D.σ D.a D.β D.κ).rate _ i = _
    rw [logRightRates_rate, hcκ]
  have hlow := D.lower_pos
  rw [MixedRoom.domain_iff M rfl]
  have hW : (D.κ : ℝ) * A₀ * (θR - θL) = |A₀| * (θR - θL) := by rw [hκ']
  rw [argsFrom_length, argsFrom_slope, argsFrom_input, argsFrom_param, hc, hW]
  refine ⟨hLpos, by positivity, fun _ => hslope, fun i => ?_, fun i => ?_, fun i _ => ?_,
    fun i _ => ?_, ?_, ?_, ?_, hη⟩
  · erw [hrateL]; linarith [hleft i]
  · erw [hrateR]; linarith [hright i]
  · erw [hrateL]; exact hleft i
  · erw [hrateR]; exact hright i
  · rw [argsFrom_left]
    apply (pi_norm_lt_iff M.amp_pos).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact hE i
  · rw [argsFrom_right]
    apply (pi_norm_lt_iff M.amp_pos).mpr
    intro i
    rw [Real.norm_eq_abs, show θL + (θR - θL) = θR by ring]
    exact hH i
  · show |0 - (0 : ℝ)| < M.inRad
    simpa using M.inRad_pos

theorem argsFrom_mem_domain_fast (D : LogSpecData nL nR r k) (M : MixedRoom D.spec) (ord : Space k)
    (A₀ : ℝ) (χ : Space r) (θL vL θR : ℝ) (hL : θL < θR)
    (hκ' : (D.κ : ℝ) * A₀ = |A₀|) (hA : A₀ ≠ 0) (hslope : |A₀| < M.maxSlope)
    (hleftP : ∀ i, 0 < -((D.a (D.σ (.inl i)) : ℝ) + (D.β (D.σ (.inl i)) : ℝ) * A₀))
    (hrightP : ∀ i, 0 < (D.a (D.σ (.inr i)) : ℝ) + (D.β (D.σ (.inr i)) : ℝ) * A₀)
    (hleft : ∀ i ∈ D.fastL, D.lower / 2 < -((D.a (D.σ (.inl i)) : ℝ) + (D.β (D.σ (.inl i)) : ℝ) * A₀))
    (hright : ∀ i ∈ D.fastR, D.lower / 2 < (D.a (D.σ (.inr i)) : ℝ) + (D.β (D.σ (.inr i)) : ℝ) * A₀)
    (hE : ∀ i, |χ (D.σ (.inl i)) *
      Real.exp ((D.a (D.σ (.inl i)) : ℝ) * θL + (D.β (D.σ (.inl i)) : ℝ) * vL)| < M.amp)
    (hH : ∀ i, |χ (D.σ (.inr i)) *
      Real.exp ((D.a (D.σ (.inr i)) : ℝ) * θR + (D.β (D.σ (.inr i)) : ℝ) * vL +
        (D.β (D.σ (.inr i)) : ℝ) * (A₀ * (θR - θL)))| < M.amp)
    (hη : ‖(Fin.snoc (α := fun _ => ℝ) ord A₀ : Space (k + 1)) - D.parameterCenter‖ < M.pSlack) :
    argsFrom D ord A₀ χ θL vL θR ∈ M.domain := by
  have hLpos : 0 < θR - θL := sub_pos.mpr hL
  have hAabs : 0 < |A₀| := abs_pos.mpr hA
  have hc : (D.κ : ℝ) * A₀ * (θR - θL) / (θR - θL) = |A₀| := by
    rw [mul_div_assoc, div_self hLpos.ne', mul_one, hκ']
  have hcκ : (D.κ : ℝ) * |A₀| = A₀ := by
    rcases lt_or_gt_of_ne hA with h | h
    · have : (D.κ : ℝ) * A₀ = -A₀ := by rw [hκ', abs_of_neg h]
      have hk : (D.κ : ℝ) = -1 := by
        have := mul_right_cancel₀ hA (this.trans (by ring : -A₀ = (-1) * A₀))
        exact this
      rw [hk, abs_of_neg h]; ring
    · have : (D.κ : ℝ) * A₀ = A₀ := by rw [hκ', abs_of_pos h]
      have hk : (D.κ : ℝ) = 1 := by
        have := mul_right_cancel₀ hA (this.trans (by ring : A₀ = 1 * A₀))
        exact this
      rw [hk, abs_of_pos h]; ring
  have hrateL : ∀ i : Fin nL, D.spec.left.rate |A₀| i =
      -((D.a (D.σ (.inl i)) : ℝ) + (D.β (D.σ (.inl i)) : ℝ) * A₀) := by
    intro i
    show (logLeftRates D.σ D.a D.β D.κ).rate _ i = _
    rw [logLeftRates_rate, hcκ]
  have hrateR : ∀ i : Fin nR, D.spec.right.rate |A₀| i =
      (D.a (D.σ (.inr i)) : ℝ) + (D.β (D.σ (.inr i)) : ℝ) * A₀ := by
    intro i
    show (logRightRates D.σ D.a D.β D.κ).rate _ i = _
    rw [logRightRates_rate, hcκ]
  have hlow := D.lower_pos
  rw [MixedRoom.domain_iff M rfl]
  have hW : (D.κ : ℝ) * A₀ * (θR - θL) = |A₀| * (θR - θL) := by rw [hκ']
  rw [argsFrom_length, argsFrom_slope, argsFrom_input, argsFrom_param, hc, hW]
  refine ⟨hLpos, by positivity, fun _ => hslope, fun i => ?_, fun i => ?_, fun i hi => ?_,
    fun i hi => ?_, ?_, ?_, ?_, hη⟩
  · erw [hrateL]; exact hleftP i
  · erw [hrateR]; exact hrightP i
  · erw [hrateL]; exact hleft i hi
  · erw [hrateR]; exact hright i hi
  · rw [argsFrom_left]
    apply (pi_norm_lt_iff M.amp_pos).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact hE i
  · rw [argsFrom_right]
    apply (pi_norm_lt_iff M.amp_pos).mpr
    intro i
    rw [Real.norm_eq_abs, show θL + (θR - θL) = θR by ring]
    exact hH i
  · show |0 - (0 : ℝ)| < M.inRad
    simpa using M.inRad_pos

#print axioms argsFrom_mem_domain
#print axioms argsFrom_mem_domain_fast

end Hilbert16.TerminalAnnuli
