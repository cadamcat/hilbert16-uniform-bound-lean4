import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.Center
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTrialResidualBound
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.LocalTubeSheets
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagCalculus.TubeComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TubeRootWith
/-! # The real reference of a comparison tube

A tube for the wide branch gives the same contracted sheet on the cut chart,
using the germ of the cut branch as the real reference of its working trial.
Source: `04-calculus.tex:675–687,825–925`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
  {Q : PacketRequest m n k b} {T : PacketTest F n b Q} {sign : Bool} {j : Fin m}
  {z : ℂ} {mark : Tag} {N broad : ℕ} {radius C : ℝ} {value : ComplexSpace (n + k) → ComplexSpace q}

/-- Change the real reference at the comparison point to the cut branch, preserving the
Taylor centre, the residual certificate and the contracted root. -/
theorem TubeRootWith.toComparison {f : Space (n + k) → Space q} {J : Space q ≃L[ℝ] Space q}
    (h : TubeRootWith S f J T sign j z mark N broad radius C value)
    (linear : J.toContinuousLinearMap = R.problem.linearization.toContinuousLinearMap)
    (same : ∀ᶠ s in 𝓝 z.re, B.value (packetRealSourcePath T s) = f (packetRealSourcePath T s)) :
    TubeRootAt B T sign j z mark N broad radius C value := by
  classical
  obtain ⟨E, jacobian, trial, residual, root, chart, source, tube, linearization, real,
    reference, anchor, height, trialBound, residualBound, germ, _, _⟩ := h
  let reference' : ComplexSpace (n + k) → ℝ → Space q :=
    fun y => if y = T.input z then (fun s => B.value (packetRealSourcePath T s)) else trial.reference y
  have refGerm (y : ComplexSpace (n + k)) : reference' y =ᶠ[𝓝 (trial.anchor y)] trial.reference y := by
    by_cases atTarget : y = T.input z
    · subst y
      change ∀ᶠ s in 𝓝 (trial.anchor (T.input z)), reference' (T.input z) s = trial.reference (T.input z) s
      rw [anchor]
      filter_upwards [same] with s hs
      simpa [reference', reference] using hs
    · rw [show reference' y = trial.reference y by simp only [reference', if_neg atTarget]]
  have centers (y : ComplexSpace (n + k)) :
      (fun l => realTaylor (N - 1) (fun s => (reference' y s l : ℂ)) (trial.anchor y) (trial.height y)) =
        trial.center y := by
    funext l
    have coord :
        (fun s => (reference' y s l : ℂ)) =ᶠ[𝓝 (trial.anchor y)] fun s => (trial.reference y s l : ℂ) :=
      (refGerm y).mono fun s hs => congrArg (fun x : Space q => (x l : ℂ)) hs
    exact congrFun (realTaylor_congr_nhds coord (N - 1)) _
  let trial' : ComplexTubeTrial E N :=
    { trial with
      reference := reference'
      reference_smooth := fun y hy => (trial.reference_smooth y hy).congr_of_eventuallyEq (refGerm y)
      trial_room := by
        intro y hy x hx
        apply trial.trial_room y hy x
        change ‖x - trial.center y‖ ≤ _
        rw [← centers y]
        exact hx }
  have centerEq (y : ComplexSpace (n + k)) : trial'.center y = trial.center y := centers y
  let residual' : ComplexTrialResidualBound trial' :=
    { residual with
      bound := fun y hy => (centerEq y).symm ▸ residual.bound y hy }
  let root' : ComplexTubeRoot trial' :=
    { root with
      inside := fun y hy => (centerEq y).symm ▸ root.inside y hy }
  refine ⟨E, jacobian, trial', residual', root', chart, source, ?_, linearization, ?_, ?_,
    anchor, height, trialBound, residualBound, germ⟩
  · intro x hx
    rw [branchTaylor_congr same (broad - 1)] at hx
    exact tube x hx
  · intro v
    exact (real v).trans (congrArg (fun A : Space q →L[ℝ] Space q => fun l => (A v l : ℂ)) linear)
  · change reference' (T.input z) = _
    simp only [reference', if_pos rfl]

#print axioms TubeRootWith.toComparison

end Hilbert16.CleanRoom
