import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedTransitionFormula
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularAccuracyLead
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Retest.FormalArray
/-!
# Angular positive estimates with leads chosen after the family

The estimates which a request asks of a response, with the lead, the bound and the decay chosen after the family and
the response, common to all members (`TargetAngularPacketBoundsAfter`, `TargetCleanedTransitionsAfter`). On one family
they are the form which a contradiction along sequences of its members gives; the forms with leads fixed by the controls
(`TargetAngularPacketBoundsFrom`, `TargetCleanedTransitionsFrom`) follow on a family which contains every member within
the controls.
Source: `03-separation.tex:91–101,132–141,263–265`; `04-calculus.tex:40–43,46–77,101–109,197–205,494–605`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The angular positive estimates of `TargetAngularPacketBounds` which a request asks of a response at a later working
request: for its derivative words, at every band, at the forward targets which lie a lead `L ≥ 0` beyond the backstep of
the working request, at most a lead `lead` given before the family. The lead `L` is chosen after the family and the
response and is common to all members: constants and sufficiently far starts may depend on the finite request,
uniformly as the anchors recede.
Source: `03-separation.tex:91–101,132–141,263–265`; `04-calculus.tex:40–43,46–77,197–205,540–605`. -/
def TargetAngularPacketBoundsAfter (asked : PacketRequest m n k b) (lead : ℝ) {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {tests : ControlledPacketTests F b R ι}
    {flags : ∀ i, PacketFlagEvaluation C (tests.test i)} (O : FlagPacketResponse tests flags)
    (fixed : Option ℝ := none) : Prop :=
  let limit := (C.coefficient true 0).value
  ∃ (M p : ℝ) (far : RateThreshold m) (L : ℝ), 0 < M ∧ 0 < p ∧ 0 ≤ L ∧ L ≤ lead ∧ CommonFar tests far ∧
    ResponseAtTargetsFrom (R.backstep - L) O far ∧
    (∀ i sign (j : Fin m), ∀ z, z ∈ usablePacketBand (O.family.test i) sign j →
      ForwardTargetFrom tests (R.backstep - L) far i z → z ∈ (O.evaluation i).domain sign ⟨j.castSucc, 0⟩) ∧
    (∀ i sign (j : Fin m), ∀ z, z ∈ ((O.family.test i).geometry.room sign j).fringe →
      ForwardTargetFrom tests (R.backstep - L) far i z →
      ∀ h : j.val + 1 < m, z ∈ (O.evaluation i).domain sign ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩) ∧
    (∀ word ∈ asked.derivatives, OrdinaryDerivativeWord word →
      ∀ i sign (j : Fin m), ∀ z, z ∈ usablePacketBand (O.family.test i) sign j →
      ForwardTargetFrom tests (R.backstep - L) far i z → ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z‖ ≤ M) ∧
    (∀ word ∈ asked.derivatives, OrdinaryDerivativeWord word → ∀ η : ℝ, 0 < η →
      ∃ (H : RateThreshold m) (L' : AngularAccuracyLead fixed), 0 ≤ AngularAccuracyLead.value fixed L' ∧ CommonFar tests H ∧
        ∀ i sign (j : Fin m), ∀ z, z ∈ usablePacketBand (O.family.test i) sign j →
          ForwardTargetFrom tests (R.backstep - AngularAccuracyLead.value fixed L') far i z → H.Ready (tests.test i).path z.re →
          ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
            complexIndependentJet word (ordinaryCoefficientExtension limit) ((O.family.test i).input z)‖ ≤ η) ∧
    (∀ word ∈ asked.derivatives, ∀ l : Fin k, EarliestFreeDerivative (F := F) word l →
      ∀ weight η : ℝ, 0 < η →
      ∃ (H : RateThreshold m) (L' : AngularAccuracyLead fixed), 0 ≤ AngularAccuracyLead.value fixed L' ∧ CommonFar tests H ∧
        ∀ i sign (j : Fin m), j ≤ F.freeNode l → ∀ z, z ∈ usablePacketBand (O.family.test i) sign j →
          ForwardTargetFrom tests (R.backstep - AngularAccuracyLead.value fixed L') far i z → H.Ready (tests.test i).path z.re →
          Real.exp (weight * (O.family.test i).path.referenceLog (F.freeNode l) z.re) *
            ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z‖ ≤ η) ∧
    ∀ word ∈ asked.derivatives, ∀ i sign (j : Fin m), ∀ z,
      z ∈ ((O.family.test i).geometry.room sign j).fringe →
      ForwardTargetFrom tests (R.backstep - L) far i z →
      ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
        nextZeroPrefixJet (O.evaluation i) limit sign j word z‖ ≤ M * Real.exp
          (-p * (((O.family.test i).geometry.determination sign j).scale j z).re)

/-- The cleaned transitions of `TargetCleanedTransitions` which the request of the cuts asks: for its derivative words,
at every band, on the fringes at the forward targets which lie a lead `L ≥ 0` beyond the backstep of the working
request, the lead chosen after the family and the response, at most a lead `lead` given before it, and common to all
members.
Source: `03-separation.tex:91–101,132–141,263–265`; `04-calculus.tex:40–43,46–77,101–109,494–537`. -/
def TargetCleanedTransitionsAfter {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
    (cut : CleanupTruncations C R) (lead : ℝ) {ι : Type} {tests : ControlledPacketTests F b W ι}
    {flags : ∀ i, PacketFlagEvaluation C (tests.test i)} (O : FlagPacketResponse tests flags) : Prop :=
  ∃ (M : ℝ) (far : RateThreshold m) (L : ℝ), 0 < M ∧ 0 ≤ L ∧ L ≤ lead ∧ CommonFar tests far ∧
    ResponseAtTargetsFrom (W.backstep - L) O far ∧
    ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions) (hzero : t.prefixValues = 0), ∀ i,
      let region := {z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe |
        ForwardTargetFrom tests (W.backstep - L) far i z}
      ∃ V : FormulaEvaluation (O.evaluation i) (cleanedTransitionFormula C t (cut t ht hzero).terms) region,
        ∀ word ∈ R.derivatives, ∀ z ∈ region,
          ‖V.jet word z‖ ≤ M * Real.exp
            (-t.budget * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re)

/-- The angular estimates at leads at most `lead` hold at leads at most any larger lead. -/
theorem TargetAngularPacketBoundsAfter.mono {asked : PacketRequest m n k b} {lead lead' : ℝ}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type} {tests : ControlledPacketTests F b R ι}
    {flags : ∀ i, PacketFlagEvaluation C (tests.test i)} {O : FlagPacketResponse tests flags}
    (h : TargetAngularPacketBoundsAfter asked lead O) (hle : lead ≤ lead') :
    TargetAngularPacketBoundsAfter asked lead' O := by
  obtain ⟨M, p, far, L, hM, hp, hL, hLe, rest⟩ := h
  exact ⟨M, p, far, L, hM, hp, hL, hLe.trans hle, rest⟩

/-- The cleaned transitions at leads at most `lead` hold at leads at most any larger lead. -/
theorem TargetCleanedTransitionsAfter.mono {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
    {cut : CleanupTruncations C R} {lead lead' : ℝ} {ι : Type} {tests : ControlledPacketTests F b W ι}
    {flags : ∀ i, PacketFlagEvaluation C (tests.test i)} {O : FlagPacketResponse tests flags}
    (h : TargetCleanedTransitionsAfter cut lead O) (hle : lead ≤ lead') :
    TargetCleanedTransitionsAfter cut lead' O := by
  obtain ⟨M, far, L, hM, hL, hLe, rest⟩ := h
  exact ⟨M, far, L, hM, hL, hLe.trans hle, rest⟩

#print axioms TargetAngularPacketBoundsAfter
#print axioms TargetCleanedTransitionsAfter
#print axioms TargetAngularPacketBoundsAfter.mono
#print axioms TargetCleanedTransitionsAfter.mono

end Hilbert16.CleanRoom
