import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedTransitionFormula
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.AngularReadyJoins
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The cleaned transitions which an angular answer pays

At the zero prefix of a positive scalar the negative children are deleted from the truncation. The angular answer to a request bounds
these cleaned transitions on every family of its working request, at the clear points above the good contour of the owning band. The
angular law of a scalar now answers at every band for each bound of the orders (`AskedAllBands`), and its readers take the answers there.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–109,494–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.ScaleLoss
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore Tag F n b}

/-- The determination of the next band, or the terminal one. -/
def nextTag (mark : Bool → Fin m → Tag) (last : Bool → Tag) (sign : Bool) (j : Fin m) : Tag :=
  if h : j.val + 1 < m then mark sign ⟨j.val + 1, h⟩ else last sign

open Hilbert16.InversePackets.DatumEstimates in
/-- One angular answer pays the cleaned transitions of its request at the zero prefix.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–109,494–605`. -/
theorem cleaned_steps_of_answer {D : PacketData K} {continuation : RoomComplexPathSupply K D} (full : FullForwardData D)
    (R : PacketRequest m n k b) {demand prepared : PacketRequest m n k b} {cut : CleanupTruncations K R}
    (answer : TargetAngularAnswer K D continuation R demand prepared cut) {d : ℕ}
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ R.derivatives)
    (keptJoins : ∀ l, l ∈ (D.plan prepared).working.retainedJoins) :
    let W := (D.plan prepared).working
    R.Refines W ∧ (∀ j ∈ R.retainedJoins, W.maximumJoinEpsilon j = R.maximumJoinEpsilon j) ∧
      ∀ {ι : Type} (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation K (A.test i)),
        Nonempty (OrdinaryTaylorControl A W.taylorOrder) → D.Admits prepared A →
        ∃ (H : RateThreshold m) (M : ℝ) (last : ι → Bool → Tag), CommonFar A H ∧ 0 < M ∧
          ∀ Z : List (TransitionRequest m), (∀ t ∈ Z, t ∈ R.transitions ∧ t.prefixValues = 0) →
            StepsPaid A (fun i => (seed i).lift) (fun i => nextTag (seed i).lift (last i)) (fun sign j => K.logarithm sign j j)
              K.toPacketAtlas true Z d H M := by
  classical
  obtain ⟨⟨refines, ready, working, _, _, _, _, _, serve⟩, small⟩ := answer
  intro W
  have into : R.Refines W := refines.trans (continuation.refines _ _ ready)
  refine ⟨into, fun j held => working.retained_epsilon j held, fun {ι} A seed taylor admission => ?_⟩
  obtain ⟨control⟩ := taylor
  obtain ⟨O, _, _, _, _, _, _, _, _, _, cleaned⟩ := serve ι A seed (full.covers prepared A) admission.1 A.cap_control
    (continuation.rooms.selected_angular prepared ι A admission seed) control
  obtain ⟨M, far, M0, common, starts, all⟩ := cleaned
  have input (i : ι) (z : ℂ) : (O.family.test i).input z = (A.test i).input z := by
    obtain ⟨free, _, _, _, _, value⟩ := O.same_inputs i
    simp only [PacketTest.input, free, value]
  refine ⟨far, M, fun i => (O.evaluation i).terminalLift, common, M0, fun Z asked i t ht z clear high target => ?_⟩
  obtain ⟨listed, zero⟩ := asked t ht
  obtain ⟨_, onFringe⟩ := clear.narrow O ((starts i z target).1 clear.past) (O.keepsJoins_of_retained keptJoins)
  have fringe := onFringe high
  obtain ⟨V, bound⟩ := all t listed zero i
  have region : z ∈ {z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe | ForwardTarget A far i z} := ⟨fringe, target⟩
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
  have step := stepAt_of_formula (p := .raw t.sign ⟨t.band.castSucc, 0⟩) (L := .logarithm t.sign t.band t.band)
    (c := fun a => .raw t.sign (PacketLabel.child t.band 0 a)) (terms := (cut t listed zero).terms.filter (0 ≤ ·)) V region
    (((O.evaluation i).raw_lift _ _ _).trans (lift _)) (((O.evaluation i).logarithm_lift _ _ _).trans (lift _)) (fun a _ => next a) fringe.1
    fun w hw => bound w (into.2.2.1 (words w hw)) z region
  rw [input, scale] at step
  have move : ∀ (α : Space t.band.val) (T : Finset ℝ) (L L' : Tag) (x : ComplexSpace (n + k)) (B : ℝ), α = 0 →
      StepAt (K.raw t.sign ⟨t.band.castSucc, 0⟩) (fun a => K.raw t.sign (PacketLabel.child t.band 0 a)) (K.logarithm t.sign t.band t.band)
        T L L' x d B → StepAt (K.raw t.sign ⟨t.band.castSucc, α⟩) (fun a => K.raw t.sign (PacketLabel.child t.band α a))
          (K.logarithm t.sign t.band t.band) T L L' x d B := by
    rintro _ _ _ _ _ _ rfl h
    exact h
  exact ⟨cut t listed zero, small t listed zero, move _ _ _ _ _ _ zero step⟩

#print axioms cleaned_steps_of_answer

end Hilbert16.CleanRoom.Series
