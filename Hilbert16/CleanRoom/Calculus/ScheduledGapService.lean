import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PreparedWindowBandSeams
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.ScheduledChildTargets
import Hilbert16.CleanRoom.Calculus.ScheduledGapAssembly
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.ScheduledNonnegativeChildren
import Hilbert16.CleanRoom.Calculus.ScheduledScalarGeometry
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The common scalar window from the differentiated estimates

The growth on the fixed transition inventory is independent of the
backstep and of the working answer. Its side price and the cost of
reading negative children can therefore be paid together. If all
nonterminal children are nonnegative, the only estimates needed in
addition to the scheduled list are the interior estimates.
Source: `03-separation.tex:91–147,191–205,1335–1374`,
`04-calculus.tex:34–77,223–231,494–605,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {K C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {U : Set (ComplexSpace n)}
  {V : ServedChart C} {Y : Fin v → FrameAtom C} {g : Fin v → PacketRequest m n k b → ℝ}
  {D : PreparedListAnswerData V Y g} {delay : ℝ}

/-- The deleted children at a fixed pair of transitions on each
band. The order and side requirements can depend on the words. -/
def GapChildren (K : PacketCore Tag F n b) (V : ServedChart C) : Prop :=
  ∃ (area : Set (ComplexSpace n)) (cap : Fin m → ℝ) (rate : ℝ),
    IsOpen area ∧ Blueprint.complexify b ∈ area ∧ (∀ j, 0 < cap j) ∧ 0 < rate ∧
    ∀ words, ∃ (needed : ℕ) (lead : ℝ) (side : ℝ → ℝ), 0 ≤ lead ∧ ∀ {paid}, needed ≤ paid →
      ∀ (back : ℝ) {angles : Fin m → ℝ} (low : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
      ∀ (O : OrdinaryRoom n b), closure O.larger ⊆ area →
        let R := (windowWordRequest m k b words paid back Finset.univ low).withRoom O
        ∀ W, (gapInventory K R).Refines W → W.ordinary = O → W.maximumJoinEpsilon = angles →
          W.safeIntervalLength ≤ 1 → side W.backstep ≤ W.minimumSideWeight →
          ∀ (reserve : ℝ) (pos : 0 ≤ reserve), lead ≤ reserve → GapChildrenAt K V R W rate lead reserve pos

theorem gapChildren_of_nonnegative (clean : NonnegativeInnerChildren K.tree) : GapChildren K V := by
  refine ⟨univ, fun _ => 1, 1, isOpen_univ, mem_univ _, fun _ => one_pos, one_pos, fun _ =>
    ⟨0, 0, 0, le_rfl, ?_⟩⟩
  intro _ _ _ _ _ _ _ _ R W _ _ _ _ _ _ _ _
  intro ι B A seed hard _ _ _ _ _ _ O _ ready
  obtain ⟨far, common, targets⟩ := ready
  refine ⟨0, far, le_rfl, common, targets, ?_⟩
  intro i s j z earlier _ _ _ a ha neg
  exact (not_lt_of_ge (clean s j earlier a ha)) neg |>.elim

theorem _root_.Hilbert16.CleanRoom.AngularPreparedWindowReadsLed.ofWords
    {power reserve lead : ℝ} {pos : 0 ≤ reserve} {Q : PacketRequest m n k b}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} (sub : Q.derivatives ⊆ R.derivatives)
    (read : AngularPreparedWindowReadsLed K C power mark R W reserve pos lead) :
    AngularPreparedWindowReadsLed K C power mark Q W reserve pos lead := by
  intro ι B A seed hard tests angular held within marks rates
  obtain ⟨M, p, M0, p0, estimate⟩ := read B A seed tests angular held within marks rates
  refine ⟨M, p, M0, p0, fun weight ε hε => ?_⟩
  obtain ⟨far, common, bound⟩ := estimate weight ε hε
  refine ⟨far, common, fun i s j z clear start ready => ?_⟩
  obtain ⟨r, value, seam⟩ := bound i s j z clear start ready
  exact ⟨r, value.ofWords sub, fun high => (seam high).ofWords sub⟩

#print axioms AngularPreparedWindowReadsLed.ofWords
#print axioms gapChildren_of_nonnegative

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
