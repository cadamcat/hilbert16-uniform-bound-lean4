import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LayerKernel
/-!
# The zero regular base flow

The regular base flow with vanishing field has the identity flow. Its larger
domain is the state tube; the state bound exceeds the tube radius by twice
the time slack.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

/-- The zero bounded analytic field. -/
def zeroField (n : ℕ) : BoundedAnalyticField n where
  domain := univ
  domain_open := isOpen_univ
  value := fun _ => 0
  analytic := fun _ _ => analyticAt_const
  bound := 1
  bound_positive := one_pos
  bounded := fun _ _ => by simp
  real_values := fun _ _ => by simp

theorem zeroField_realValue (n : ℕ) (x : Space n) : (zeroField n).realValue x = 0 := by
  simp [BoundedAnalyticField.realValue, zeroField]

/-- The zero regular base flow. -/
def zeroBase (p : ℕ) (sc sR slack : ℝ) (hsR : 0 < sR) (hslack : 0 < slack) (pc : Space p)
    (pR : ℝ) (hpR : 0 < pR) : RegularBaseFlow p where
  stateCenter := sc
  stateRadius := sR
  stateRadius_positive := hsR
  parameterCenter := pc
  parameterRadius := pR
  parameterRadius_positive := hpR
  stateBound := sR + 2 * slack
  stateBound_positive := by linarith
  stateSlack := slack
  stateSlack_positive := hslack
  field := zeroField (1 + 1 + p)
  field_room := fun _ _ _ _ _ _ => mem_univ _
  flow := fun w => w.2.2
  largerDomain := {w | |w.2.2 - sc| < sR}
  larger_open := isOpen_lt ((continuous_snd.comp continuous_snd).sub continuous_const).abs
    continuous_const
  flow_analytic := fun w _ => analyticAt_snd.comp analyticAt_snd
  room := fun _ _ _ _ hz _ => hz
  trajectory_room := fun _ _ _ h => by
    show |_ - sc| + slack < sR + 2 * slack
    have : |_ - sc| < sR := h
    linarith
  initial := fun _ _ _ => rfl
  solution := fun η z t _ => by
    rw [zeroField_realValue]
    exact hasDerivAt_const _ _
  regular := fun η z t _ => by
    show deriv (fun v => v) z ≠ 0
    rw [deriv_id'']; exact one_ne_zero

theorem zeroBase_field (p : ℕ) (sc sR slack : ℝ) (hsR : 0 < sR) (hslack : 0 < slack)
    (pc : Space p) (pR : ℝ) (hpR : 0 < pR) (w : Space (1 + 1 + p)) :
    (zeroBase p sc sR slack hsR hslack pc pR hpR).field.realValue w = 0 :=
  zeroField_realValue _ w

#print axioms zeroBase
#print axioms zeroBase_field

end Hilbert16.TerminalAnnuli
