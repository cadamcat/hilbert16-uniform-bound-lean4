import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedTransitionFormula
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.CleanedReads
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveTargetsAfter
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Canonical cleaned steps on a selected bounded angular reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b W ι} {seed : ∀ i, PacketFlagEvaluation K (A.test i)}
  {O : FlagPacketResponse A seed} {lead : ℝ} {d : ℕ}

/-- Read the canonical cleaned sum at the original marked input of a clear trial point.
The reply's lead allows the owning fringe and its source cut to be used at every requested
transition of the family. Source: `03-separation.tex:91–147`; `04-calculus.tex:42–77,494–537`. -/
theorem cleanedSteps_of_boundedReply
    (keeps : O.KeepsJoins) (cleaned : TargetCleanedTransitionsAfter (sourceCleanupCut K R) lead O)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ R.derivatives) :
    ∃ (far : RateThreshold m) (M : ℝ), CommonFar A far ∧ 0 < M ∧
      ∀ (i : ι) (t : TransitionRequest m) (ht : t ∈ R.transitions) (zero : t.prefixValues = 0) (z : ℂ),
        ClearPoint (A.test i) t.sign t.band z →
        ((A.test i).geometry.room t.sign t.band).good z.re < signedHeight t.sign z →
        (A.test i).workingAnchor - W.backstep + lead < z.re →
        ForwardTarget A far i z →
        StepAt (K.raw t.sign ⟨t.band.castSucc, 0⟩)
          (fun a => K.raw t.sign (PacketLabel.child t.band 0 a)) (K.logarithm t.sign t.band t.band)
          (((sourceCleanupCut K R) t ht zero).terms.filter (0 ≤ ·))
          ((seed i).lift t.sign t.band) (nextTag (seed i).lift (O.evaluation i).terminalLift t.sign t.band)
          ((A.test i).input z) d
          (M * Real.exp (-t.budget * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)) := by
  classical
  obtain ⟨M, far, L, positive, _, leadFit, named, starts, paid⟩ := cleaned
  refine ⟨far, M, named, positive, fun i t ht zero z clear high late ready => ?_⟩
  have after : (A.test i).workingAnchor - (W.backstep - L) < z.re := by linarith
  have atTarget : ForwardTargetFrom A (W.backstep - L) far i z := ⟨after.le, ready.2.1, ready.2.2⟩
  obtain ⟨_, onFringe⟩ := clear.narrow O ((starts i z atTarget).1 after) keeps
  have fringe := onFringe high
  obtain ⟨V, bound⟩ := paid t ht zero i
  have region : z ∈ {z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe |
      ForwardTargetFrom A (W.backstep - L) far i z} := ⟨fringe, atTarget⟩
  have lift (j : Fin m) : (O.evaluation i).lift t.sign j = (seed i).lift t.sign j := O.lifts i t.sign j
  have next (a : ℝ) : ((O.evaluation i).raw t.sign (PacketLabel.child t.band 0 a)).lift =
      nextTag (seed i).lift (O.evaluation i).terminalLift t.sign t.band := by
    rw [raw_nextLift]
    unfold nextLift nextTag
    split_ifs with h
    · exact lift _
    · rfl
  have scale : ((O.family.test i).geometry.determination t.sign t.band).scale t.band z =
      ((A.test i).geometry.determination t.sign t.band).scale t.band z := by
    simp only [BandDetermination.scale, O.family_logarithm i t.sign t.band z fringe.1]
  have input : (O.family.test i).input z = (A.test i).input z := by
    obtain ⟨free, _, _, _, _, value⟩ := O.same_inputs i
    simp only [PacketTest.input, free, value]
  have step := stepAt_of_formula (p := .raw t.sign ⟨t.band.castSucc, 0⟩) (L := .logarithm t.sign t.band t.band)
    (c := fun a => .raw t.sign (PacketLabel.child t.band 0 a))
    (terms := ((sourceCleanupCut K R) t ht zero).terms.filter (0 ≤ ·)) V region
    (((O.evaluation i).raw_lift _ _ _).trans (lift _)) (((O.evaluation i).logarithm_lift _ _ _).trans (lift _))
    (fun a _ => next a) fringe.1 (fun w hw => bound w (words w hw) z region)
  simpa only [PacketAtom.function, input, scale] using step

#print axioms cleanedSteps_of_boundedReply

end Hilbert16.CleanRoom.Series
