import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedWordCoherence
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledJointPlacements
import Hilbert16.CleanRoom.Calculus.ScheduledJointTerminal
import Hilbert16.CleanRoom.Calculus.ScheduledLocalSources
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalFit
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalInventory
import Hilbert16.CleanRoom.Calculus.ScheduledWordData
import Hilbert16.CleanRoom.Calculus.ScheduledWordInventory
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The finite terminal readings of a positive occurrence

The derivative words are selected together on the reached chart.
Their terminal comparisons use the root sample at one common cut
and at the marks of the original occurrence.
Source: `03-separation.tex:91–112,142–172,1335–1354`,
`04-calculus.tex:34–77,223–241,356–402,505–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Cleanup

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {V : ServedChart K}
  {near : ℕ → Set (ComplexSpace n)} {order : ℕ} {Y : Fin v → FrameAtom K}

set_option maxHeartbeats 5500000 in
theorem ScheduledSourcedChart.jointLeafRead (H : ScheduledSourcedChart V near order Y)
    (close : UsesPaidContinuations K) (operands : DerivativeRule.PreparedOperands K)
    (e : Fin v) (hm : 0 < m) (positive : (Y e).core.tree.array.IsPositive)
    (L : ℕ) (leaves : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ))
    (finite : leaves.Finite)
    (zero : ∀ x ∈ leaves, ∀ (p : Fin m) (c : ℝ), c < x.2.1 p →
      ZeroSubtree (retainedWordPacket hm (Y e).core (H.datum e) x.1).1.tree
        (PacketLabel.child p (prefixCoefficients x.2.1 p) c)) :
    JointLeafRead (H.datum e) (H.paths e) V.mark (retainedChain hm (Y e).core (H.datum e) positive) L leaves := by
  classical
  let C := (Y e).core
  let D := H.datum e
  let root : ScheduledWordData V C := ⟨v, Y, e, rfl, H.growth, H.shape, H.answers.toPreparedListAnswerData⟩
  have sources : root.Sourced :=
    ⟨⟨H.answers, rfl, H.short, H.announced⟩, H.floors, fun i => ⟨H.law.inside i, H.sources i⟩⟩
  let I := BoundedWord (n + k) L
  letI : Fintype I := (List.finite_length_le (ComplexDerivativeSlot (n + k)) L).fintype
  let core (w : I) := (retainedWordPacket hm C D w.val).1
  let labels (w : I) := leafExponents leaves w.val
  obtain ⟨M, valid, _, all⟩ := ScheduledWordData.Sourced.finite root D hm sources operands
    (List.finite_length_le (ComplexDerivativeSlot (n + k)) L)
  choose index same using fun w : I => all w.val w.property
  have each (w : I) : (labels w).Finite := by
    refine (finite.image (fun x => x.2.1)).subset ?_
    rintro ell ⟨t, mem⟩
    exact ⟨(w.val, ell, t), mem, rfl⟩
  have vanishes (w : I) : ∀ ell ∈ labels w, ∀ p c, c < ell p →
      ZeroSubtree (core w).tree (PacketLabel.child p (prefixCoefficients ell p) c) := by
    rintro ell ⟨t, mem⟩
    exact zero (w.val, ell, t) mem
  obtain ⟨W, reserve, joins, ten, ⟨members⟩⟩ := scheduledTerminalInventory close M valid core index same
    (fun w => (retainedWordPacket hm C D w.val).2.regime)
    (fun w => retainedWordPacket_coherence hm D (H.law.coherent e) w.val) labels each vanishes
  obtain ⟨R, area, _, taylor, within, real, bg, ⟨fitted⟩⟩ :=
    jointTerminalWindow members ⟨[], Nat.zero_le _⟩ each joins ten vanishes H.law.windows
  have carried : CarriedOn D V.chart V.power := by
    unfold CarriedOn D
    rw [H.carriers]
    exact ⟨rfl, rfl, rfl⟩
  exact jointLeafRead_of_fitted (retainedChain hm C D positive) L leaves fitted within real bg taylor carried

#print axioms ScheduledSourcedChart.jointLeafRead

end Hilbert16.CleanRoom.Route
