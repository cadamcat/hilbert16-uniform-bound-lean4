import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.BoundedActionPhysicalField
import Hilbert16.TerminalModels.BoundedActionTime
/-! # The original damped additive trajectory in independent action time -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

/-- The full source field retains every old slow and ordinary argument. -/
def additiveAActionRemainder (S : AdditiveASpec)
    (w : Space S.ordinaryDimension × Space S.slow.count × ℝ) : ℝ :=
  S.field.realValue (Fin.append (Fin.append w.2.1 (fun _ : Fin 1 => w.2.2)) w.1)

def additiveAActionIndependentField (S : AdditiveASpec) :
    Space (S.ordinaryDimension + S.slow.count + 3) × ℝ × Space 1 → Space 1 :=
  actionNormalizedField S.sign (additiveAActionReverse S)
    (fun j => (S.slow.exponent j : ℝ)) (additiveAActionRemainder S)

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

/-- The action length and the ratio occupy distinct independent slots. -/
def additiveAActionParameters (x : Space a) :
    Space (S.ordinaryDimension + S.slow.count + 3) :=
  actionParameter (C.layout x).2.2.2.2.2 (C.layout x).2.2.2.1
    (C.layout x).2.2.1 (additiveAActionLength C x / (C.layout x).1) (additiveAActionLength C x)

theorem additiveAActionProfiles_physical (x : Space a) (w : ℝ) :
    actionPhysicalProfiles (fun j => (S.slow.exponent j : ℝ)) (C.layout x).2.2.2.1
      (C.layout x).1 (additiveAActionLength C x) w =
      slowProfiles S.slow (C.layout x).1 (C.layout x).2.1 w (C.layout x).2.2.2.1 := by
  have hQ : (C.layout x).1 + additiveAActionLength C x = (C.layout x).2.1 := by
    dsimp only [additiveAActionLength]
    ring
  ext j
  have hne : (S.slow.exponent j : ℝ) ≠ 0 := by exact_mod_cast S.slow.nonzero j
  simp only [actionPhysicalProfiles, slowProfiles, hQ]
  by_cases hn : S.slow.exponent j < 0
  · have hn' : (S.slow.exponent j : ℝ) ≤ 0 := by exact_mod_cast hn.le
    simp only [if_pos hn, if_pos hn', Real.rpow_eq_pow]
  · have hn' : ¬ (S.slow.exponent j : ℝ) ≤ 0 := by
      have hnonneg : (0 : ℝ) ≤ (S.slow.exponent j : ℝ) := by exact_mod_cast le_of_not_gt hn
      exact not_le.mpr (lt_of_le_of_ne hnonneg (Ne.symm hne))
    simp only [if_neg hn, if_neg hn', Real.rpow_eq_pow]

/-- This identity is valid on the original open independent argument
domain. Both time orientations give the same negative damping coefficient.
Source: 10-terminal.tex:333–347,890–945. -/
theorem additiveAActionState_derivative {x : Space a} (hx : x ∈ K.domain) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (additiveAActionState C x)
      (additiveAActionIndependentField S
        (additiveAActionParameters C x, s, fun _ => additiveAActionState C x s) 0) s := by
  have h := additiveAAction_admitted C hx
  have ht := additiveAActionTime_mem C hx hs
  have he : (C.layout x).1 < C.outerEndpoint x := (C.endpoint x hx).1
  have hspan : C.outerEndpoint x - (C.layout x).1 ≠ 0 := (sub_pos.mpr he).ne'
  have hδ : (C.layout x).2.2.1 * (C.layout x).1 / (C.layout x).1 =
      (C.layout x).2.2.1 := mul_div_cancel_right₀ _ h.1.ne'
  have hd := (K.solution_derivative x hx _ ht).comp s (additiveAActionTime_derivative C hx hs)
  have hf := C.field_identity x _ _ (K.solution_room x hx _ ht) hx
  dsimp only at hf
  rw [additiveAActionTime_physical C hx s] at hf
  have hnormalized := actionNormalizedField_physical S.sign (additiveAActionReverse S)
    (fun j => (S.slow.exponent j : ℝ)) (additiveAActionRemainder S)
    (C.layout x).2.2.2.2.2 (C.layout x).2.2.2.1 (C.layout x).1
    ((C.layout x).2.2.1 * (C.layout x).1) (additiveAActionLength C x) s
    (additiveAActionState C x s) h.1 h.2.2.le (by rw [hδ]; exact h.2.1) hs
  rw [additiveAActionOrientation, hδ, additiveAActionProfiles_physical] at hnormalized
  change _ = additiveAActionIndependentField S
    (additiveAActionParameters C x, s, fun _ => additiveAActionState C x s) 0 at hnormalized
  rw [← hnormalized]
  apply hd.congr_deriv
  rw [hf]
  change (-S.sign * (C.outerEndpoint x - (C.layout x).1) *
    (S.sign * (1 + (C.layout x).2.2.1 * (C.layout x).1 / additiveAActionPoint C x s) *
      additiveAActionState C x s +
      S.field.realValue (Fin.append (Fin.append
        (slowProfiles S.slow (C.layout x).1 (C.layout x).2.1 (additiveAActionPoint C x s)
          (C.layout x).2.2.2.1) (fun _ : Fin 1 => additiveAActionState C x s))
        (C.layout x).2.2.2.2.2) / additiveAActionPoint C x s)) *
      (additiveAActionLength C x * additiveAActionPoint C x s /
        (additiveAActionPoint C x s + (C.layout x).2.2.1 * (C.layout x).1) /
        (C.outerEndpoint x - (C.layout x).1)) = _
  dsimp only [additiveAActionRemainder, additiveAActionPoint]
  field_simp [hspan]
  <;> ring

/-- The explicit normalized field separates its independent large damping
clock from its bounded forcing and ratio coordinates. -/
theorem additiveAActionIndependentField_damping
    (η : Space S.ordinaryDimension) (χ : Space S.slow.count) (δ M T s v : ℝ) :
    additiveAActionIndependentField S (actionParameter η χ δ M T, s, fun _ => v) 0 =
      -T * v - S.sign * boundedActionForcingCoefficient ((δ, M), actionClock (additiveAActionReverse S) s) *
        additiveAActionRemainder S (η,
          actionProfiles (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
            (actionParameter η χ δ M T, s, fun _ => v), v) := by
  simp only [additiveAActionIndependentField, actionNormalizedField, additiveAActionOrientation,
    actionControl_parameter, Matrix.cons_val_two, actionProfileArgument,
    actionOrdinary_parameter, actionTimeArgument, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply]
  rcases S.sign_choice with h | h <;> rw [h] <;> ring

end Hilbert16.RawPackets
