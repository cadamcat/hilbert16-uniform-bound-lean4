import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ArgsAdmit
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.LogField
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
/-!
# Admission of straightened mixed passages

For the small-slope spec of a straightening cell, passage arguments at a
nonzero slope of the cell sign, below the cell slope, are admitted by a
mixed room as soon as the left and right amplitudes, the maximal slope and
the ordinary parameter are within the room: fast rates stay above half the
clock margin and slow rates are `|β|` times the slope.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {k r : ℕ} {S0 : Finset (Fin r)}

/-- Admission of straightened mixed passages. -/
theorem l3_args_admit (T : L3Setup k r S0) {aq βq : Fin r → ℚ} {κ : ℚ}
    (R : L3Rates S0 aq βq κ) (hβq : ∀ j, (βq j : ℝ) = T.β j)
    (o0r : Space k) (ho0r : ‖complexify o0r - T.o0‖ ≤ T.δ / 4) (pc : ℝ)
    (Amax : ℝ) (hA : 0 < Amax) (Rz ρη ρX : ℝ) (hRz : 0 < Rz) (hρη0 : 0 < ρη) (hρX0 : 0 < ρX)
    (hρη : ρη ≤ T.δ / 4)
    (hρX : ρX * Real.exp (T.βmax * Rz) ≤ min T.r0 T.rF) (hAmax : |pc| + ρη ≤ Amax)
    (M : MixedRoom (l3SpecData T R hβq o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX
      hAmax).spec)
    (ord : Space k) (χ : Space r) (θ1 v1 θ2 : ℝ) (hθ : θ1 < θ2) (s : ℝ) (hs : 0 < s)
    (hsR : s ≤ R.slope) (hslope : s < M.maxSlope)
    (hE : ∀ i, |χ (partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i)) *
      Real.exp ((aq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i)) : ℝ) * θ1 +
        (βq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i)) : ℝ) * v1)| < M.amp)
    (hH : ∀ i, |χ (partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i)) *
      Real.exp ((aq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i)) : ℝ) * θ2 +
        (βq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i)) : ℝ) * v1 +
        (βq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i)) : ℝ) *
          ((κ : ℝ) * s * (θ2 - θ1)))| < M.amp)
    (hη : ‖(Fin.snoc (α := fun _ => ℝ) ord ((κ : ℝ) * s) : Space (k + 1)) -
      Fin.snoc (α := fun _ => ℝ) o0r pc‖ < M.pSlack) :
    argsFrom (l3SpecData T R hβq o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX hAmax)
      ord ((κ : ℝ) * s) χ θ1 v1 θ2 ∈ M.domain := by
  have hκa := R.κ_abs
  have hκ2 : (κ : ℝ) * κ = 1 := by rcases R.κ_cases with h | h <;> simp [h]
  have hp0 : (κ : ℝ) * s ≠ 0 := mul_ne_zero (by intro h; rw [h] at hκa; simp at hκa) hs.ne'
  have habs : |(κ : ℝ) * s| = s := by rw [abs_mul, hκa, one_mul, abs_of_pos hs]
  have hlow : R.am / 2 / 2 < R.am / 2 := by linarith [R.am_pos]
  refine argsFrom_mem_domain_fast _ M ord ((κ : ℝ) * s) χ θ1 v1 θ2 hθ ?_ hp0 ?_ ?_ ?_ ?_ ?_
    hE hH hη
  · show (κ : ℝ) * ((κ : ℝ) * s) = |(κ : ℝ) * s|
    rw [habs, ← mul_assoc, hκ2, one_mul]
  · rw [habs]; exact hslope
  · intro i
    show 0 < -((aq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i)) : ℝ) +
      (βq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i)) : ℝ) * ((κ : ℝ) * s))
    have hj := partitionEquiv_inl (l3LeftSet S0 aq βq κ) i
    by_cases hjs : partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i) ∈ S0
    · rw [(R.left_slow_rate _ hj hjs s).1]
      have hβ0 : (βq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i)) : ℝ) ≠ 0 := by
        exact_mod_cast R.β_slow _ hjs
      exact mul_pos (abs_pos.mpr hβ0) hs
    · linarith [R.left_fast_rate _ hj hjs s hs.le hsR, R.am_pos]
  · intro i
    show 0 < (aq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i)) : ℝ) +
      (βq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i)) : ℝ) * ((κ : ℝ) * s)
    have hj := partitionEquiv_inr (l3LeftSet S0 aq βq κ) i
    by_cases hjs : partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i) ∈ S0
    · rw [(R.right_slow_rate _ hj hjs s).1]
      have hβ0 : (βq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i)) : ℝ) ≠ 0 := by
        exact_mod_cast R.β_slow _ hjs
      exact mul_pos (abs_pos.mpr hβ0) hs
    · linarith [R.right_fast_rate _ hj hjs s hs.le hsR, R.am_pos]
  · intro i hi
    show R.am / 2 / 2 < -((aq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i)) : ℝ) +
      (βq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i)) : ℝ) * ((κ : ℝ) * s))
    have hjs : partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i) ∉ S0 := by
      have hi' : i ∈ l3FastL (S0 := S0) aq βq κ := hi
      simpa [l3FastL] using hi'
    linarith [R.left_fast_rate _ (partitionEquiv_inl _ i) hjs s hs.le hsR]
  · intro i hi
    show R.am / 2 / 2 < (aq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i)) : ℝ) +
      (βq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i)) : ℝ) * ((κ : ℝ) * s)
    have hjs : partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i) ∉ S0 := by
      have hi' : i ∈ l3FastR (S0 := S0) aq βq κ := hi
      simpa [l3FastR] using hi'
    linarith [R.right_fast_rate _ (partitionEquiv_inr _ i) hjs s hs.le hsR]

#print axioms l3_args_admit

/-- Admission of straightened backward mixed passages. -/
theorem l3_args_admit_rev (T : L3Setup k r S0) {aq βq : Fin r → ℚ} {κ : ℚ}
    (R : L3Rates S0 aq βq κ) (hβq : ∀ j, (βq j : ℝ) = T.β j)
    (o0r : Space k) (ho0r : ‖complexify o0r - T.o0‖ ≤ T.δ / 4) (pc : ℝ)
    (Amax : ℝ) (hA : 0 < Amax) (Rz ρη ρX : ℝ) (hRz : 0 < Rz) (hρη0 : 0 < ρη) (hρX0 : 0 < ρX)
    (hρη : ρη ≤ T.δ / 4)
    (hρX : ρX * Real.exp (T.βmax * Rz) ≤ min T.r0 T.rF) (hAmax : |pc| + ρη ≤ Amax)
    (M : MixedRoom (l3SpecData T R hβq o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX
      hAmax).reverse.spec)
    (ord : Space k) (χ : Space r) (θ1 v1 θ2 : ℝ) (hθ : θ1 < θ2) (s : ℝ) (hs : 0 < s)
    (hsR : s ≤ R.slope) (hslope : s < M.maxSlope)
    (hE : ∀ i, |χ (partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i)) *
      Real.exp ((-(aq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i)) : ℚ) : ℝ) * θ1 +
        (βq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i)) : ℝ) * v1)| < M.amp)
    (hH : ∀ i, |χ (partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i)) *
      Real.exp ((-(aq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i)) : ℚ) : ℝ) * θ2 +
        (βq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i)) : ℝ) * v1 +
        (βq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i)) : ℝ) *
          (-((κ : ℝ) * s) * (θ2 - θ1)))| < M.amp)
    (hη : ‖(Fin.snoc (α := fun _ => ℝ) ord (-((κ : ℝ) * s)) : Space (k + 1)) -
      ampFlip (Fin.snoc (α := fun _ => ℝ) o0r pc)‖ < M.pSlack) :
    argsFrom (l3SpecData T R hβq o0r ho0r pc Amax hA Rz ρη ρX hRz hρη0 hρX0 hρη hρX
      hAmax).reverse ord (-((κ : ℝ) * s)) χ θ1 v1 θ2 ∈ M.domain := by
  have hκa := R.κ_abs
  have hκ2 : (κ : ℝ) * κ = 1 := by rcases R.κ_cases with h | h <;> simp [h]
  have hp0 : -((κ : ℝ) * s) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (by intro h; rw [h] at hκa; simp at hκa) hs.ne')
  have habs : |-((κ : ℝ) * s)| = s := by rw [abs_neg, abs_mul, hκa, one_mul, abs_of_pos hs]
  refine argsFrom_mem_domain_fast _ M ord (-((κ : ℝ) * s)) χ θ1 v1 θ2 hθ ?_ hp0 ?_ ?_ ?_ ?_ ?_
    (fun i => by have := hE i; simp only [LogSpecData.reverse, l3SpecData, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, Rat.cast_neg]; simpa using this)
    (fun i => by have := hH i; simp only [LogSpecData.reverse, l3SpecData, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, Rat.cast_neg]; simpa using this) hη
  · show ((-κ : ℚ) : ℝ) * (-((κ : ℝ) * s)) = |-((κ : ℝ) * s)|
    rw [habs]; push_cast
    calc -(κ : ℝ) * -((κ : ℝ) * s) = ((κ : ℝ) * κ) * s := by ring
      _ = s := by rw [hκ2, one_mul]
  · rw [habs]; exact hslope
  · intro i
    simp only [LogSpecData.reverse, l3SpecData, Equiv.trans_apply, Equiv.sumComm_apply,
      Sum.swap_inl, Sum.swap_inr, Rat.cast_neg]
    have hj := partitionEquiv_inr (l3LeftSet S0 aq βq κ) i
    by_cases hjs : partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i) ∈ S0
    · have h := (R.right_slow_rate _ hj hjs s).1
      have hβ0 : (βq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i)) : ℝ) ≠ 0 := by
        exact_mod_cast R.β_slow _ hjs
      have := mul_pos (abs_pos.mpr hβ0) hs
      linarith
    · linarith [R.right_fast_rate _ hj hjs s hs.le hsR, R.am_pos]
  · intro i
    simp only [LogSpecData.reverse, l3SpecData, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, Rat.cast_neg]
    have hj := partitionEquiv_inl (l3LeftSet S0 aq βq κ) i
    by_cases hjs : partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i) ∈ S0
    · have h := (R.left_slow_rate _ hj hjs s).1
      have hβ0 : (βq (partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i)) : ℝ) ≠ 0 := by
        exact_mod_cast R.β_slow _ hjs
      have := mul_pos (abs_pos.mpr hβ0) hs
      linarith
    · linarith [R.left_fast_rate _ hj hjs s hs.le hsR, R.am_pos]
  · intro i hi
    have hi' : i ∈ l3FastR (S0 := S0) aq βq κ := hi
    have hjs : partitionEquiv (l3LeftSet S0 aq βq κ) (.inr i) ∉ S0 := by
      simpa [l3FastR] using hi'
    simp only [LogSpecData.reverse, l3SpecData, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, Rat.cast_neg]
    linarith [R.right_fast_rate _ (partitionEquiv_inr _ i) hjs s hs.le hsR, R.am_pos]
  · intro i hi
    have hi' : i ∈ l3FastL (S0 := S0) aq βq κ := hi
    have hjs : partitionEquiv (l3LeftSet S0 aq βq κ) (.inl i) ∉ S0 := by
      simpa [l3FastL] using hi'
    simp only [LogSpecData.reverse, l3SpecData, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, Rat.cast_neg]
    linarith [R.left_fast_rate _ (partitionEquiv_inl _ i) hjs s hs.le hsR, R.am_pos]

#print axioms l3_args_admit_rev

end Hilbert16.TerminalAnnuli
