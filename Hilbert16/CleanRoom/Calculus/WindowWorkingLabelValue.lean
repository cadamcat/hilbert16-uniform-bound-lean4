import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.TerminalWorkingDonor
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingDonorValues
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelValues
import Hilbert16.CleanRoom.Calculus.WindowRaySamplesWithSide
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Calculus.NumberEarlierUpgrades
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.Calculus.TerminalTrackedAdvance
import Hilbert16.CleanRoom.Calculus.TerminalPreciseWorkingChild
import Hilbert16.CleanRoom.Calculus.PreparedWindowHistoryClass
import Hilbert16.CleanRoom.Calculus.GoodContourPhaseTransfer
import Hilbert16.CleanRoom.Calculus.SelectedRoomWeightTail
/-! # The value of one negative raw on the original working family

The selected starting answer, all donor choices, and the numerical
lead are fixed before the carried family. The lift and the donor
estimates refer to the same original values and marks.
Source: 03-separation.tex:91–112,1211–1299,1335–1392;
04-calculus.tex:46–77,93–122,494–537.
-/

noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Read one fixed raw on any family within the chosen room and controls. -/
def WindowNegativeLabelValues (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ)
    (lead angle weight power decay : ℝ) (sign : Bool) (p : Fin m) (α : Space (p.val + 1))
    (carrier : FamilyCarrier C) : Prop :=
  ∀ (W : PacketRequest m n k b), jets ≤ W.jetOrder → jets ≤ W.taylorOrder →
    side ≤ W.minimumSideWeight → (∀ j, W.maximumJoinEpsilon j ≤ ceil j) → W.ordinary.larger ⊆ U →
  ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (controls : FamilyControls m), A.WithinWindowControls controls → carrier.Carries A →
    (∀ i, (E i).lift = mark (A.test i).path.freeLog) → ∀ far : RateThreshold m,
    (∀ i, (A.test i).admittedRegion far sign p .fringe ⊆
      (E i).domain sign ⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, α⟩) →
    ∃ q : ℕ, LabelValueDecayInnerPastPower A E sign p ⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, α⟩
      angle weight power decay ((q : ℝ) + 1) (leafThreshold far q) lead

/-- Read the raw on the response at points past the seed's physical cut. -/
def WindowNegativeLabelValuesFromWhere (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ)
    (lead angle weight power decay : ℝ) (sign : Bool) (p : Fin m) (α : Space (p.val + 1))
    (admission : ∀ {W : PacketRequest m n k b} {ι : Type},
      ControlledPacketTests F b W ι → (ι → Bool → Fin m → Tag) → Prop) : Prop :=
  ∀ (W : PacketRequest m n k b), jets ≤ W.jetOrder → jets ≤ W.taylorOrder →
    side ≤ W.minimumSideWeight → (∀ j, W.maximumJoinEpsilon j ≤ ceil j) → W.ordinary.larger ⊆ U →
  ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (marks : ι → Bool → Fin m → Tag)
    (controls : FamilyControls m), A.WithinWindowControls controls → admission A marks →
    (∀ i, marks i = mark (A.test i).path.freeLog) →
  ∀ {W' : PacketRequest m n k b} (B : ControlledPacketTests F b W' ι)
    (E : ∀ i, PacketEvaluation C (B.test i)),
    (∀ i, (A.test i).SameInputs (B.test i)) → (∀ i, marks i = (E i).lift) →
    (∀ i, ((B.test i).geometry.room sign p).domain ⊆ ((A.test i).geometry.room sign p).domain) →
    (∀ i u, ((B.test i).geometry.room sign p).start < u → ((A.test i).geometry.room sign p).start < u →
      ((B.test i).geometry.room sign p).side u = ((A.test i).geometry.room sign p).side u) →
    ∀ far : RateThreshold m,
    (∀ i, (B.test i).admittedRegion far sign p .fringe ⊆
      (E i).domain sign ⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, α⟩) →
    ∃ q : ℕ, LabelValueDecayInnerPastPowerFrom B E sign p ⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, α⟩
      angle weight power decay ((q : ℝ) + 1) (leafThreshold far q) (fun i => (A.test i).workingAnchor - W.backstep) lead

end Hilbert16.CleanRoom.Cleanup

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "H" => (P.windowTrackedHistories service regime within)

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
