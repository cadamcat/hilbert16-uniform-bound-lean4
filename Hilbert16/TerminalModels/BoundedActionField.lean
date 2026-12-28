import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.BoundedActionBounds
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.BoundedActionTime
import Hilbert16.TerminalModels.ScalarDependence
/-! # Independent normalized fields for the bounded-action alternatives -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set

def actionOrdinary {a n : ℕ} (p : Space (a + n + 3)) : Space a :=
  fun j => p ((j.castAdd n).castAdd 3)

def actionAmplitude {a n : ℕ} (p : Space (a + n + 3)) : Space n :=
  fun j => p ((j.natAdd a).castAdd 3)

def actionControl {a n : ℕ} (p : Space (a + n + 3)) (j : Fin 3) : ℝ :=
  p (j.natAdd (a + n))

def actionParameter {a n : ℕ} (p : Space a) (amplitude : Space n)
    (delta M S : ℝ) : Space (a + n + 3) :=
  Fin.append (Fin.append p amplitude) ![delta, M, S]

@[simp] theorem actionOrdinary_parameter {a n : ℕ} (p : Space a) (amplitude : Space n)
    (delta M S : ℝ) : actionOrdinary (actionParameter p amplitude delta M S) = p := by
  funext j
  simp [actionOrdinary, actionParameter]

@[simp] theorem actionAmplitude_parameter {a n : ℕ} (p : Space a) (amplitude : Space n)
    (delta M S : ℝ) : actionAmplitude (actionParameter p amplitude delta M S) = amplitude := by
  funext j
  simp [actionAmplitude, actionParameter]

@[simp] theorem actionControl_parameter {a n : ℕ} (p : Space a) (amplitude : Space n)
    (delta M S : ℝ) (j : Fin 3) :
    actionControl (actionParameter p amplitude delta M S) j = ![delta, M, S] j := by
  simp [actionControl, actionParameter]

def actionClock (reverse : Bool) (s : ℝ) : ℝ := if reverse then 1 - s else s

def actionOrientation (reverse : Bool) : ℝ := if reverse then -1 else 1

theorem actionClock_mem (reverse : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    actionClock reverse s ∈ Icc (0 : ℝ) 1 := by
  cases reverse <;> simp only [actionClock, Bool.false_eq_true, ite_false, ite_true]
  · exact hs
  · constructor <;> linarith only [hs.1, hs.2]

def actionTimeArgument {a n : ℕ} (reverse : Bool)
    (x : Space (a + n + 3) × ℝ × Space 1) : (ℝ × ℝ) × ℝ :=
  ((actionControl x.1 0, actionControl x.1 1), actionClock reverse x.2.1)

theorem analyticAt_actionTimeArgument {a n : ℕ} (reverse : Bool)
    (x : Space (a + n + 3) × ℝ × Space 1) :
    AnalyticAt ℝ (actionTimeArgument reverse) x := by
  have hcontrol (j : Fin 3) : AnalyticAt ℝ
      (fun w : Space (a + n + 3) × ℝ × Space 1 => actionControl w.1 j) x :=
    ((ContinuousLinearMap.proj (j.natAdd (a + n)) :
      Space (a + n + 3) →L[ℝ] ℝ).analyticAt x.1).comp analyticAt_fst
  have ht : AnalyticAt ℝ (fun w : Space (a + n + 3) × ℝ × Space 1 =>
      actionClock reverse w.2.1) x := by
    cases reverse
    · exact analyticAt_fst.comp analyticAt_snd
    · exact analyticAt_const.sub (analyticAt_fst.comp analyticAt_snd)
  exact (hcontrol 0 |>.prod (hcontrol 1)).prod ht

def actionProfiles {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (x : Space (a + n + 3) × ℝ × Space 1) : Space n := fun j =>
  actionAmplitude x.1 j *
    (if r j ≤ 0 then boundedActionStartProfile (r j) (actionTimeArgument reverse x)
      else boundedActionEndProfile (r j) (actionTimeArgument reverse x))

def actionProfileArgument {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (x : Space (a + n + 3) × ℝ × Space 1) : Space a × Space n × ℝ :=
  (actionOrdinary x.1, actionProfiles reverse r x, x.2.2 0)

theorem analyticAt_actionProfileArgument {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (x : Space (a + n + 3) × ℝ × Space 1)
    (hx : actionTimeArgument reverse x ∈ boundedActionProfileDomain) :
    AnalyticAt ℝ (actionProfileArgument reverse r) x := by
  have hclock := analyticAt_actionTimeArgument reverse x
  have hord : AnalyticAt ℝ (fun w : Space (a + n + 3) × ℝ × Space 1 =>
      actionOrdinary w.1) x := by
    apply AnalyticAt.pi
    intro j
    exact ((ContinuousLinearMap.proj ((j.castAdd n).castAdd 3) :
      Space (a + n + 3) →L[ℝ] ℝ).analyticAt x.1).comp analyticAt_fst
  have hprofiles : AnalyticAt ℝ (actionProfiles reverse r) x := by
    apply AnalyticAt.pi
    intro j
    have hamp : AnalyticAt ℝ (fun w : Space (a + n + 3) × ℝ × Space 1 =>
        actionAmplitude w.1 j) x :=
      ((ContinuousLinearMap.proj ((j.natAdd a).castAdd 3) :
        Space (a + n + 3) →L[ℝ] ℝ).analyticAt x.1).comp analyticAt_fst
    unfold actionProfiles
    split_ifs with hr
    · exact hamp.mul ((analyticOnNhd_boundedActionStartProfile (r j) _ hx.1).comp hclock)
    · exact hamp.mul ((analyticOnNhd_boundedActionEndProfile (r j) _ hx).comp hclock)
  have hz : AnalyticAt ℝ (fun w : Space (a + n + 3) × ℝ × Space 1 => w.2.2 0) x :=
    analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_snd) 0
  exact hord.prod (hprofiles.prod hz)

def actionFieldDomain {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (G : Set (Space a × Space n × ℝ)) (R : ℝ) : Set (Space (a + n + 3) × ℝ × Space 1) :=
  (actionTimeArgument reverse ⁻¹' boundedActionProfileDomain ∩
    actionProfileArgument reverse r ⁻¹' G) ∩ {x | |x.2.2 0| < R}

theorem actionFieldDomain_open {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (G : Set (Space a × Space n × ℝ)) (hG : IsOpen G) (R : ℝ) :
    IsOpen (actionFieldDomain reverse r G R) := by
  have ht : IsOpen (actionTimeArgument (a := a) (n := n) reverse ⁻¹'
      boundedActionProfileDomain) := boundedActionProfileDomain_open.preimage
    (continuous_iff_continuousAt.mpr fun x => (analyticAt_actionTimeArgument reverse x).continuousAt)
  have hp : ContinuousOn (actionProfileArgument (a := a) reverse r)
      (actionTimeArgument (a := a) (n := n) reverse ⁻¹' boundedActionProfileDomain) :=
    fun x hx => (analyticAt_actionProfileArgument reverse r x hx).continuousAt.continuousWithinAt
  exact (hp.isOpen_inter_preimage ht hG).inter
    (isOpen_lt (by fun_prop) continuous_const)

/-- The full forward or reversed normalized field retains the action length,
the independent ratio and every endpoint-anchored profile amplitude.
Source: 10-terminal.tex:333–347. -/
def actionNormalizedField {a n : ℕ} (sigma : ℝ) (reverse : Bool) (r : Fin n → ℝ)
    (g : Space a × Space n × ℝ → ℝ)
    (x : Space (a + n + 3) × ℝ × Space 1) : Space 1 := fun _ =>
  actionOrientation reverse * (sigma * actionControl x.1 2 * x.2.2 0 +
    boundedActionForcingCoefficient (actionTimeArgument reverse x) *
      g (actionProfileArgument reverse r x))

theorem analyticOnNhd_actionNormalizedField {a n : ℕ}
    (sigma : ℝ) (reverse : Bool) (r : Fin n → ℝ)
    (G : Set (Space a × Space n × ℝ)) (g : Space a × Space n × ℝ → ℝ)
    (hg : AnalyticOnNhd ℝ g G) (R : ℝ) :
    AnalyticOnNhd ℝ (actionNormalizedField sigma reverse r g)
      (actionFieldDomain reverse r G R) := by
  intro x hx
  have hS : AnalyticAt ℝ (fun w : Space (a + n + 3) × ℝ × Space 1 =>
      actionControl w.1 2) x :=
    ((ContinuousLinearMap.proj ((2 : Fin 3).natAdd (a + n)) :
      Space (a + n + 3) →L[ℝ] ℝ).analyticAt x.1).comp analyticAt_fst
  have hz : AnalyticAt ℝ (fun w : Space (a + n + 3) × ℝ × Space 1 => w.2.2 0) x :=
    analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_snd) 0
  have hc := (analyticOnNhd_boundedActionForcingCoefficient _ hx.1.1.1).comp
    (analyticAt_actionTimeArgument reverse x)
  have hgp := (hg _ hx.1.2).comp (analyticAt_actionProfileArgument reverse r x hx.1.1)
  exact AnalyticAt.pi fun _ =>
    analyticAt_const.mul (((analyticAt_const.mul hS).mul hz).add (hc.mul hgp))

theorem actionProfiles_zero {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (p : Space a) (delta M S s z : ℝ) :
    actionProfiles reverse r (actionParameter p 0 delta M S, s, fun _ => z) = 0 := by
  funext j
  simp [actionProfiles]

#print axioms analyticAt_actionProfileArgument
#print axioms actionFieldDomain_open
#print axioms analyticOnNhd_actionNormalizedField

end Hilbert16.TerminalModels
