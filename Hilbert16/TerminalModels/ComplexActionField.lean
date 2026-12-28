import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.ComplexActionProfiles
import Hilbert16.TerminalModels.ComplexActionTime
import Hilbert16.TerminalModels.HolomorphicStableRoom
/-! # The full holomorphic bounded-action remainder with independent inputs -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set

def slowActionParameter {𝕜 : Type*} {a n : ℕ} (p : Fin a → 𝕜) (amplitude : Fin n → 𝕜)
    (delta M : 𝕜) : Fin (a + n + 2) → 𝕜 :=
  Fin.append (Fin.append p amplitude) ![delta, M]

def slowActionOrdinary {𝕜 : Type*} {a n : ℕ} (x : Fin (2 + (a + n + 2)) → 𝕜) : Fin a → 𝕜 :=
  fun j => x (((j.castAdd n).castAdd 2).natAdd 2)

def slowActionAmplitude {𝕜 : Type*} {a n : ℕ} (x : Fin (2 + (a + n + 2)) → 𝕜) : Fin n → 𝕜 :=
  fun j => x (((j.natAdd a).castAdd 2).natAdd 2)

def slowActionControl {𝕜 : Type*} {a n : ℕ}
    (x : Fin (2 + (a + n + 2)) → 𝕜) (j : Fin 2) : 𝕜 :=
  x ((j.natAdd (a + n)).natAdd 2)

def slowActionTime {𝕜 : Type*} {a n : ℕ} (x : Fin (2 + (a + n + 2)) → 𝕜) : 𝕜 :=
  x ((0 : Fin 2).castAdd (a + n + 2))

def slowActionState {𝕜 : Type*} {a n : ℕ} (x : Fin (2 + (a + n + 2)) → 𝕜) : 𝕜 :=
  x ((1 : Fin 2).castAdd (a + n + 2))

def slowComplexActionArgument {a n : ℕ} (reverse : Bool)
    (x : ComplexSpace (2 + (a + n + 2))) : (ℂ × ℂ) × ℂ :=
  ((slowActionControl x 0, slowActionControl x 1),
    if reverse then 1 - slowActionTime x else slowActionTime x)

theorem analyticAt_slowComplexActionArgument {a n : ℕ} (reverse : Bool)
    (x : ComplexSpace (2 + (a + n + 2))) :
    AnalyticAt ℂ (slowComplexActionArgument reverse) x := by
  have hc (j : Fin 2) : AnalyticAt ℂ
      (fun w : ComplexSpace (2 + (a + n + 2)) => slowActionControl w j) x := by
    simpa only [slowActionControl] using!
      (ContinuousLinearMap.proj ((j.natAdd (a + n)).natAdd 2) :
        ComplexSpace (2 + (a + n + 2)) →L[ℂ] ℂ).analyticAt x
  have ht : AnalyticAt ℂ (slowActionTime (a := a) (n := n)) x := by
    simpa only [slowActionTime] using!
      (ContinuousLinearMap.proj ((0 : Fin 2).castAdd (a + n + 2)) :
        ComplexSpace (2 + (a + n + 2)) →L[ℂ] ℂ).analyticAt x
  exact (hc 0 |>.prod (hc 1)).prod (by cases reverse; exact ht; exact analyticAt_const.sub ht)

def slowComplexActionProfiles {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (x : ComplexSpace (2 + (a + n + 2))) : ComplexSpace n := fun j =>
  slowActionAmplitude x j * (if r j ≤ 0 then
    complexActionStartProfile (r j) (slowComplexActionArgument reverse x) else
    complexActionEndProfile (r j) (slowComplexActionArgument reverse x))

def slowComplexSourceArgument {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (x : ComplexSpace (2 + (a + n + 2))) : ComplexSpace (a + n + 1) :=
  Fin.append (Fin.append (slowActionOrdinary x) (slowComplexActionProfiles reverse r x))
    (fun _ : Fin 1 => slowActionState x)

theorem analyticAt_slowComplexSourceArgument {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (x : ComplexSpace (2 + (a + n + 2)))
    (hx : slowComplexActionArgument reverse x ∈ complexActionProfileDomain) :
    AnalyticAt ℂ (slowComplexSourceArgument reverse r) x := by
  have hprofiles : AnalyticAt ℂ (slowComplexActionProfiles reverse r) x := by
    apply AnalyticAt.pi
    intro j
    have ha : AnalyticAt ℂ
        (fun w : ComplexSpace (2 + (a + n + 2)) => slowActionAmplitude w j) x := by
      simpa only [slowActionAmplitude] using!
        (ContinuousLinearMap.proj (((j.natAdd a).castAdd 2).natAdd 2) :
          ComplexSpace (2 + (a + n + 2)) →L[ℂ] ℂ).analyticAt x
    unfold slowComplexActionProfiles
    split_ifs
    · exact ha.mul ((analyticOnNhd_complexActionStartProfile (r j) _ hx.1.1).comp
        (analyticAt_slowComplexActionArgument reverse x))
    · exact ha.mul ((analyticOnNhd_complexActionEndProfile (r j) _ hx).comp
        (analyticAt_slowComplexActionArgument reverse x))
  apply AnalyticAt.pi
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simpa only [slowComplexSourceArgument, Fin.append_left, slowActionOrdinary] using!
        (ContinuousLinearMap.proj (((k.castAdd n).castAdd 2).natAdd 2) :
          ComplexSpace (2 + (a + n + 2)) →L[ℂ] ℂ).analyticAt x
    · simpa only [slowComplexSourceArgument, Fin.append_left, Fin.append_right] using
        analyticAt_pi_iff.mp hprofiles k
  · simpa only [slowComplexSourceArgument, Fin.append_right, slowActionState] using!
      (ContinuousLinearMap.proj ((1 : Fin 2).castAdd (a + n + 2)) :
        ComplexSpace (2 + (a + n + 2)) →L[ℂ] ℂ).analyticAt x

def slowComplexActionDomain {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (g : BoundedAnalyticField (a + n + 1)) : Set (ComplexSpace (2 + (a + n + 2))) :=
  slowComplexActionArgument reverse ⁻¹' complexActionProfileDomain ∩
    slowComplexSourceArgument reverse r ⁻¹' g.domain

theorem slowComplexActionDomain_open {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (g : BoundedAnalyticField (a + n + 1)) : IsOpen (slowComplexActionDomain reverse r g) := by
  have htime : IsOpen (slowComplexActionArgument (a := a) (n := n) reverse ⁻¹'
      complexActionProfileDomain) := complexActionProfileDomain_open.preimage
    (continuous_iff_continuousAt.mpr fun x => (analyticAt_slowComplexActionArgument reverse x).continuousAt)
  have harg : ContinuousOn (slowComplexSourceArgument (a := a) reverse r)
      (slowComplexActionArgument (a := a) (n := n) reverse ⁻¹' complexActionProfileDomain) :=
    fun x hx => (analyticAt_slowComplexSourceArgument reverse r x hx).continuousAt.continuousWithinAt
  exact harg.isOpen_inter_preimage htime g.domain_open

/-- The damping clock does not occur in the bounded forcing. The exact
coefficient and both endpoint-anchored profile families remain independent.
Source: 10-terminal.tex:333–347. -/
def slowComplexActionForcing {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (g : BoundedAnalyticField (a + n + 1)) (x : ComplexSpace (2 + (a + n + 2))) : ℂ :=
  (actionOrientation reverse : ℂ) *
    complexActionForcingCoefficient (slowComplexActionArgument reverse x) *
      g.value (slowComplexSourceArgument reverse r x)

theorem analyticOnNhd_slowComplexActionForcing {a n : ℕ} (reverse : Bool) (r : Fin n → ℝ)
    (g : BoundedAnalyticField (a + n + 1)) :
    AnalyticOnNhd ℂ (slowComplexActionForcing reverse r g) (slowComplexActionDomain reverse r g) := by
  intro x hx
  exact (analyticAt_const.mul
    ((analyticOnNhd_complexActionForcingCoefficient _ hx.1.1.1).comp
      (analyticAt_slowComplexActionArgument reverse x))).mul
    ((g.analytic _ hx.2).comp (analyticAt_slowComplexSourceArgument reverse r x hx.1))

#print axioms analyticAt_slowComplexSourceArgument
#print axioms analyticOnNhd_slowComplexActionForcing

end Hilbert16.TerminalModels
