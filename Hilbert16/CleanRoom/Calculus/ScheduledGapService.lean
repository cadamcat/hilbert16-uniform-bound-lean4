import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PreparedWindowBandSeams
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.ScheduledChildTargets
import Hilbert16.CleanRoom.Calculus.ScheduledGapAssembly
import Hilbert16.CleanRoom.Calculus.ScheduledScalarGeometry
/-! # The common scalar window from the differentiated estimates

The growth on the fixed transition inventory is independent of the
backstep and of the working answer. Its side price and the cost of
reading negative children can therefore be paid together. If all
nonterminal children are nonnegative, the only estimates needed in
addition to the scheduled list are the interior estimates.
Source: `03-separation.tex:91–147,191–205,1335–1374`,
`04-calculus.tex:34–77,223–231,494–605,795–817`. -/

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

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
