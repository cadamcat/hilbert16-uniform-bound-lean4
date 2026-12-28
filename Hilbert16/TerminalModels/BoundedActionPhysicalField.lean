import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AdditiveActionCoordinate
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.BoundedActionPhysicalTies
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Exact physical fields in the independent bounded-action clock -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set

def actionPhysicalClock (q gamma S : ℝ) (reverse : Bool) (s : ℝ) : ℝ :=
  q * boundedActionTime (gamma / q, S / q) (actionClock reverse s)

def actionPhysicalProfiles {n : ℕ} (r : Fin n → ℝ) (amplitude : Space n)
    (q S w : ℝ) : Space n := fun j =>
  amplitude j * (if r j ≤ 0 then (w / q) ^ r j else (w / (q + S)) ^ r j)

theorem hasDerivAt_actionClock (reverse : Bool) (s : ℝ) :
    HasDerivAt (actionClock reverse) (actionOrientation reverse) s := by
  cases reverse
  · exact hasDerivAt_id s
  · simpa only [actionClock, actionOrientation] using! (hasDerivAt_id s).const_sub (1 : ℝ)

theorem actionPhysicalClock_bounds (q gamma S : ℝ) (reverse : Bool) (s : ℝ)
    (hq : 0 < q) (hS : 0 ≤ S) (hd : |gamma / q| < 1 / 4)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    q ≤ actionPhysicalClock q gamma S reverse s ∧
      0 < actionPhysicalClock q gamma S reverse s + gamma := by
  have hclock := actionClock_mem reverse hs
  have hy := boundedActionTime_ge_one (gamma / q) (S / q) (actionClock reverse s)
    hd (div_nonneg hS hq.le) hclock.1
  have hfirst : q ≤ actionPhysicalClock q gamma S reverse s := by
    change q ≤ q * _
    nlinarith only [mul_le_mul_of_nonneg_left hy hq.le]
  refine ⟨hfirst, ?_⟩
  have hdelta := (abs_lt.mp hd).1
  have hgamma : -(1 / 4 : ℝ) * q < gamma := (lt_div_iff₀ hq).mp hdelta
  linarith only [hfirst, hq, hgamma]

/-- The actual clock derivative retains the total physical action length
and its orientation. Source: 10-terminal.tex:333–346. -/
theorem hasDerivAt_actionPhysicalClock (q gamma S : ℝ) (reverse : Bool) (s : ℝ)
    (hq : 0 < q) (hS : 0 ≤ S) (hd : |gamma / q| < 1 / 4)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (actionPhysicalClock q gamma S reverse)
      (actionOrientation reverse * S * actionPhysicalClock q gamma S reverse s /
        (actionPhysicalClock q gamma S reverse s + gamma)) s := by
  have hclock := actionClock_mem reverse hs
  have hnonneg := mul_nonneg (div_nonneg hS hq.le) hclock.1
  have hu : (3 / 4 : ℝ) < 1 + (S / q) * actionClock reverse s := by
    linarith only [hnonneg]
  have hder := ((hasDerivAt_boundedActionTime (gamma / q) (S / q)
    (actionClock reverse s) hd hu).scomp s (hasDerivAt_actionClock reverse s)).const_mul q
  simp only [smul_eq_mul, Function.comp_def] at hder
  change HasDerivAt (actionPhysicalClock q gamma S reverse)
    (q * (actionOrientation reverse *
      (S / q * boundedActionTime (gamma / q, S / q) (actionClock reverse s) /
        (boundedActionTime (gamma / q, S / q) (actionClock reverse s) + gamma / q)))) s at hder
  convert hder using 1
  have hden : actionPhysicalClock q gamma S reverse s + gamma ≠ 0 :=
    (actionPhysicalClock_bounds q gamma S reverse s hq hS hd hs).2.ne'
  have hdiv : boundedActionTime (gamma / q, S / q) (actionClock reverse s) + gamma / q ≠ 0 :=
    (lt_trans (by norm_num) (boundedActionTime_spec (gamma / q) (S / q)
      (actionClock reverse s) hd hu).2.2).ne'
  dsimp only [actionPhysicalClock] at hden ⊢
  field_simp [hq.ne', hden, hdiv]
  <;> ring

theorem actionProfiles_physical {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (p : Space a) (amplitude : Space n) (q gamma S s z : ℝ)
    (hq : 0 < q) (hS : 0 ≤ S) :
    actionProfiles reverse r
      (actionParameter p amplitude (gamma / q) (S / q) S, s, fun _ => z) =
      actionPhysicalProfiles r amplitude q S (actionPhysicalClock q gamma S reverse s) := by
  have harg : actionTimeArgument reverse
      (actionParameter p amplitude (gamma / q) (S / q) S, s, fun _ : Fin 1 => z) =
      ((gamma / q, S / q), actionClock reverse s) := by
    simp [actionTimeArgument]
  have hsum : q + S ≠ 0 := (lt_of_lt_of_le hq (le_add_of_nonneg_right hS)).ne'
  have hratio : 1 + S / q ≠ 0 := (by positivity : (0 : ℝ) < 1 + S / q).ne'
  have hstart : actionPhysicalClock q gamma S reverse s / q =
      boundedActionTime (gamma / q, S / q) (actionClock reverse s) := by
    simp [actionPhysicalClock, hq.ne']
  have hend : actionPhysicalClock q gamma S reverse s / (q + S) =
      boundedActionTime (gamma / q, S / q) (actionClock reverse s) / (1 + S / q) := by
    dsimp only [actionPhysicalClock]
    field_simp [hq.ne', hsum, hratio]
    <;> ring
  funext j
  simp only [actionProfiles, actionAmplitude_parameter, harg, actionPhysicalProfiles]
  by_cases hr : r j ≤ 0
  · simp only [if_pos hr, boundedActionStartProfile, hstart]
  · simp only [if_neg hr, boundedActionEndProfile, hend]

/-- The composed physical additive field is exactly the full independent
normalized field, with no endpoint matching equation assumed.
Source: 10-terminal.tex:333–346. -/
theorem actionNormalizedField_physical {a n : ℕ} (sigma : ℝ) (reverse : Bool)
    (r : Fin n → ℝ) (g : Space a × Space n × ℝ → ℝ)
    (p : Space a) (amplitude : Space n) (q gamma S s z : ℝ)
    (hq : 0 < q) (hS : 0 ≤ S) (hd : |gamma / q| < 1 / 4)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (sigma * (1 + gamma / actionPhysicalClock q gamma S reverse s) * z +
      g (p, actionPhysicalProfiles r amplitude q S (actionPhysicalClock q gamma S reverse s), z) /
        actionPhysicalClock q gamma S reverse s) *
      (actionOrientation reverse * S * actionPhysicalClock q gamma S reverse s /
        (actionPhysicalClock q gamma S reverse s + gamma)) =
      actionNormalizedField sigma reverse r g
        (actionParameter p amplitude (gamma / q) (S / q) S, s, fun _ => z) 0 := by
  let w := actionPhysicalClock q gamma S reverse s
  have hw := actionPhysicalClock_bounds q gamma S reverse s hq hS hd hs
  have hwpos : 0 < w := lt_of_lt_of_le hq hw.1
  have hfield := additive_bounded_action_field q gamma w S sigma z
    (g (p, actionPhysicalProfiles r amplitude q S w, z)) hq.ne' hwpos.ne' hw.2.ne'
  have harg : actionTimeArgument reverse
      (actionParameter p amplitude (gamma / q) (S / q) S, s, fun _ : Fin 1 => z) =
      ((gamma / q, S / q), actionClock reverse s) := by
    simp [actionTimeArgument]
  have hcoeff : boundedActionForcingCoefficient ((gamma / q, S / q), actionClock reverse s) =
      (S / q) / (w / q + gamma / q) := by
    simp [boundedActionForcingCoefficient, w, actionPhysicalClock, hq.ne']
  simp only [actionNormalizedField, actionControl_parameter, Matrix.cons_val_two,
    actionProfileArgument, actionOrdinary_parameter, actionProfiles_physical reverse r p amplitude
      q gamma S s z hq hS, harg, hcoeff]
  change _ = actionOrientation reverse * (sigma * S * z +
    ((S / q) / (w / q + gamma / q)) * g (p, actionPhysicalProfiles r amplitude q S w, z))
  rw [← hfield]
  dsimp only [w]
  ring

#print axioms hasDerivAt_actionPhysicalClock
#print axioms actionProfiles_physical
#print axioms actionNormalizedField_physical

end Hilbert16.TerminalModels
