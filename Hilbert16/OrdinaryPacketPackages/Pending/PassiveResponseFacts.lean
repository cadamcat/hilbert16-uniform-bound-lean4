import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Push
import Hilbert16.OrdinaryPacketPackages.Passive.PushFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.ResponseFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveJetFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveWordFacts
/-! # Facts of a lifted planned response -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

private theorem passivePulledEvaluation_jet_eq_zero {Tag : Type} {n q k : ℕ}
    {g : LiftedFunction Tag (n + k)} {D : Set ℂ}
    {input : ℂ → ComplexSpace ((n + q) + k)}
    (V : LiftedEvaluation (passivePull n q k g) D input) {z : ℂ} (hz : z ∈ D)
    {word : List (ComplexDerivativeSlot ((n + q) + k))}
    (hword : passiveUnliftWord n q k word = none) : V.jet word z = 0 := by
  obtain ⟨U, rep, _, hzU, _, hrep⟩ := V.locally_represented z hz
  have hdom : input z ∈ (passivePull n q k g).domain rep := (hrep z ⟨hzU, hz⟩).1
  have hprojected : passiveInputProjection (𝕜 := ℂ) n q k (input z) ∈ g.domain rep := by
    simpa [passivePull, LiftedFunction.linearPullback] using hdom
  have hzero := ((passiveJetFacts n q k).2.2 (g.value rep) (g.domain rep)
    (g.domain_open rep) (g.smooth rep) (input z) hprojected).2 word hword
  calc
    V.jet word z = complexIndependentJet word
        ((passivePull n q k g).value rep) (input z) := (hrep z ⟨hzU, hz⟩).2 word
    _ = 0 := by
      exact hzero

/-- The facts of `PassiveResponseFacts` (Passive/ResponseFacts.lean).
Source: 03-separation.tex:78–105; 04-calculus.tex:46–77,93–96,108–122,
1089–1144. -/
theorem passiveResponseFacts {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}
    {b : Space n} {r : Space q} {P : RealPacketField Tag F n b} {W : PacketRequest m n k b}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    (hW : (passivePushRequest r R).Refines W) {ι : Type}
    (A : ControlledPacketTests F (Fin.append b r) (passiveWorkingRequest r R W) ι)
    (E : ∀ i, PacketFlagEvaluation (passiveCore P q r) (A.test i))
    (O : FlagPacketResponse (passivePushControlled A) (fun i => passivePushFlagEvaluation (E i))) :
    PassiveResponseFacts hW A E O := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i sign j z hz
    have hroom := O.domain_subset i sign j hz
    have hA := (A.test i).room_ordinary_range hroom
    have hO := (O.family.test i).room_ordinary_range hz
    exact ⟨⟨hA.1, hO.1⟩, hA.2⟩
  · intro i
    have hAbase := (A.test i).backstep_room
    have hA : (A.test i).ordinary.start ≤ (A.test i).workingAnchor - W.backstep := by
      change (A.test i).ordinary.start ≤ (A.test i).workingAnchor - W.backstep
        at hAbase
      exact hAbase
    have hO := (O.family.test i).backstep_room
    calc
      max (A.test i).ordinary.start (O.family.test i).ordinary.start ≤
          max ((A.test i).workingAnchor - W.backstep)
            ((O.family.test i).workingAnchor - W.backstep) := max_le_max hA hO
      _ = max (A.test i).workingAnchor (O.family.test i).workingAnchor - W.backstep := by
        rw [max_sub_sub_right]
  · intro i z
    exact congrFun (O.same_inputs i).2.2.2.2.2 z
  · intro v hv
    apply hW.2.2.1
    exact ((passiveWordFacts n q k).2.1 R.derivatives v).2 hv
  · intro i c word z hzO hzE
    cases hword : passiveUnliftWord n q k word with
    | none =>
        simp [passiveLiftedJet, hword,
          passivePulledEvaluation_jet_eq_zero ((E i).cutoff c) hzE hword]
    | some v =>
        have hlift : passiveLiftWord n q k v = word :=
          (passiveJetFacts n q k).2.1 word v hword
        have hoverlap := O.cutoff_overlap i c v z hzO hzE
        rw [show passiveLiftedJet n q k ((O.evaluation i).cutoff c).jet word z =
          ((O.evaluation i).cutoff c).jet v z by simp [passiveLiftedJet, hword]]
        rw [← hlift]
        simpa [passivePushFlagEvaluation, passivePushLifted] using hoverlap

end Hilbert16.OrdinaryPacketPackages
