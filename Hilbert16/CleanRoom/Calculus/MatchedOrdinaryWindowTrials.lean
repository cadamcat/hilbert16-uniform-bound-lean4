import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.GraphFrameTrials
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.RealNeighbourhoods
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Window trials through the ordinary tests of the same chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped ContDiff Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Matching finitely many ordinary jets on the same free path matches the
same real background jets. The resulting trial keeps the reference
family's anchor and ordinary window controls.
Source: `02-flags.tex:352–364,735–772`; `04-calculus.tex:46–77,795–819`. -/
def WindowFrameTrials.ofMatchedOrdinary {near : Set (ComplexSpace n)} {order : ℕ}
    (A : ControlledPacketTests F b R ι) (references : FrameReferences C A)
    (O : StripTests n b ι) {box : Set (ComplexSpace n)} (compact : IsCompact box)
    (nearRoom : RealNeighbourhood C near) (fit : box ⊆ near)
    (range : ∀ i, MapsTo (O.value i) (interpolationStrip O.width) box)
    (sign : ι → Bool) (band : ι → Fin m) (point : ι → ℂ)
    (usable : ∀ i, point i ∈ usablePacketBand (A.test i) (sign i) (band i))
    (upward : ∀ i, 0 ≤ signedHeight (sign i) (point i))
    (start : ι → ℝ) (before : ∀ i, start i < (point i).re)
    (after : ∀ i, (A.test i).workingAnchor - R.backstep ≤ start i)
    (stripStarted : ∀ i, O.start i ≤ start i)
    (slow : O.SlowAbout (fun i => (A.test i).path.anchor) start)
    (ray : ∀ i, FreeRay C (A.test i).path (start i))
    (jets : ∀ i e, e ≤ order → ∀ j,
      realJet e (fun s => (O.reference i s j : ℂ)) (point i).re =
        realJet e (fun s => ((A.test i).ordinary.real_reference s j : ℂ)) (point i).re) :
    WindowFrameTrials C near order A where
  tests := O
  box := box
  box_compact := compact
  box_near := fit
  range := range
  sign := sign
  band := band
  point := point
  usable := usable
  upward := upward
  start := start
  start_before := before
  start_after := after
  tests_started := stripStarted
  slow := slow
  real_room i _ past := freePathInput_mem nearRoom fit range (ray i) i past
  background_jets i l e he := by
    let T := A.test i
    let u := (point i).re
    have past : T.workingAnchor - R.backstep < u := (after i).trans_lt (before i)
    have sourceSmooth : ContDiffAt ℝ order (packetRealSourcePath T) u :=
      (realTestPath_analyticAt_backstep T ⟨0, T.path.smallestNode.pos⟩ rfl past).contDiffAt
    have trialSmooth : ContDiffAt ℝ order (freePathInput T.path (O.reference i)) u := by
      refine contDiffAt_pi.mpr fun j => Fin.addCases (fun l => ?_) (fun l => ?_) j
      · simpa only [freePathInput, Fin.append_left] using (contDiffAt_pi.mp (O.reference_contDiffAt i order u) l)
      · simpa only [freePathInput, packetRealSourcePath, Fin.append_right] using
          (contDiffAt_pi.mp sourceSmooth (Fin.natAdd n l))
    have same : ∀ a ≤ order, ∀ j, realJet a (fun x => (packetRealSourcePath T x j : ℂ)) u =
        realJet a (fun x => (freePathInput T.path (O.reference i) x j : ℂ)) u := by
      intro a ha j
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · simpa only [packetRealSourcePath, freePathInput, Fin.append_left] using (jets i a ha l).symm
      · simp only [packetRealSourcePath, freePathInput, Fin.append_right]
    let g (x : Space (n + k)) : ℂ := (C.realBackgroundFunction x l : ℂ)
    have outer : ContDiffAt ℝ order g (packetRealSourcePath T u) := by
      have h := (analyticAt_pi_iff.mp (C.realBackground_analytic _ (references i u past).1) l).contDiffAt (n := order)
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ h
    have old : (fun t => (T.path.referenceBackground t l : ℂ)) =ᶠ[𝓝 u]
        fun t => g (packetRealSourcePath T t) := by
      filter_upwards [Ioi_mem_nhds past] with t late
      have ref := congrFun (references i t late).2 l
      exact congrArg (fun x : ℝ => (x : ℂ)) ref
    have oldJets : realJet e (fun t => (T.path.referenceBackground t l : ℂ)) u =
        realJet e (fun t => g (packetRealSourcePath T t)) u := by
      simpa only [realJet, ← iteratedDeriv_eq_iterate] using old.iteratedDeriv_eq e
    exact (realJet_comp_eq sourceSmooth trialSmooth outer same e he).symm.trans oldJets.symm

#print axioms WindowFrameTrials.ofMatchedOrdinary

end Hilbert16.CleanRoom
