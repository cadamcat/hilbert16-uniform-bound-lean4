import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.OldAnswerReads
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PreparedTrialSourceFloor
import Hilbert16.CleanRoom.Calculus.ScheduledCleanupList
import Hilbert16.CleanRoom.Calculus.ScheduledPointCleanup
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledTrialNegative
import Hilbert16.CleanRoom.Calculus.SolvedTrimmedWindows
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialPointSteps
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowOldAnswerReads
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The primary marked reply pays the raw part of sheet cleanup

The old answer supplies the original transitions with all their
working coefficients. Only the negative children require the
second comparison. Its jets are read at the primary marks.
Source: `03-separation.tex:91–147`, `04-calculus.tex:101–127,494–537,839–869,971–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint JointGrowth JointGrowth.ReserveDraft

variable {Tag : Type} {m n k q v d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch room.problem}
  {G : LiftedImplicitGraph S room branch} {V : ServedChart S.context}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {column : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ rate : ℝ} {c : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko}
  {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}

theorem TrialChildJets.withItems {K : PacketCore Tag F n b} {point : ι → ℂ} {owner : ι → Bool × Fin m}
    {lift : ι → Bool → Fin m → Tag} (h : TrialChildJets A K point owner lift d rate)
    (Q : PacketRequest m n k b) : TrialChildJets (A.withItems Q) K point owner lift d rate := by
  obtain ⟨M, gate, pos, common, read⟩ := h
  exact ⟨M, gate, pos, common, fun i sign j next owned clear =>
    read i sign j next owned ⟨clear.past, clear.upward, clear.usable, clear.above⟩⟩

theorem TrialChildJets.sameTests {K : PacketCore Tag F n b} {point : ι → ℂ} {owner : ι → Bool × Fin m}
    {lift : ι → Bool → Fin m → Tag} (h : TrialChildJets A K point owner lift d rate)
    {A' : ControlledPacketTests F b c ι} (tests : ∀ i, A.test i = A'.test i)
    (threshold : A.threshold = A'.threshold) : TrialChildJets A' K point owner lift d rate := by
  obtain ⟨M, gate, pos, common, read⟩ := h
  refine ⟨M, gate, pos, common, ?_⟩
  intro i sign j next owned clear high target
  have before : ForwardTarget A gate i (point i) := by
    unfold ForwardTarget
    rw [tests i, threshold]
    exact target
  rw [← tests i] at clear high ⊢
  exact read i sign j next owned clear high before

set_option maxHeartbeats 3200000 in
theorem WindowSheetService.cleanedSteps_of_primary
    {law : PreparedListAnswerData (V.restrict frameCut) old g} (a : law.Answer) (on : law.On a univ)
    (Y : WindowSheetService G V mark column J ρ (law.working a).controls A N)
    (ordinary : Y.MarkedMemberReplies frameCut old g (W := law.working a))
    (x : Fin v) (positive : (old x).core.tree.array.IsPositive)
    (words : ∀ w : List (ComplexDerivativeSlot (n + q + k)), w.length ≤ d →
      w ∈ ((law.working a).member x).derivatives)
    (child : TrialChildJets Y.serving.actual (old x).core Y.trials.point Y.trialOwner Y.old d rate)
    (pos : 0 < rate) (asked : List (TransitionRequest m))
    (included : ∀ t ∈ asked, t ∈ ((law.working a).member x).transitions)
    (angles : ∀ t ∈ asked, t.prefixValues = 0 →
      (law.working a).controls.maximumJoinEpsilon t.band ≤ deletionCap (old x).core rate t) :
    Y.CleanedWindowSteps (old x).core.toPacketAtlas asked d := by
  have active := law.on_subset a univ {x} (subset_univ _) on
  obtain ⟨_, _, estimates, lift, _⟩ := ordinary x
  let E := estimates.evaluation 0
  have marks (i : Y.Index) : (E i).lift = Y.old i := (lift 0 i).trans (Y.serving.lifts i)
  obtain ⟨gate, M, common, paid⟩ := cleanedStepsAtTrials positive (law.cuts a x active)
    (law.cuts_canonical a x active) (law.fits a x active).1 (estimates.bounds 0) Y.serving.threshold_rateGap
    marks words (child.withItems _) pos asked included angles
  refine ⟨gate, M, common, fun Z use => ?_⟩
  obtain ⟨next, same, steps⟩ := paid Z use
  rw [(old x).logarithm_frame, frameCut.logarithm] at steps
  exact ⟨next, same, fun i t ht owned clear high target => steps i t ht owned
    ⟨clear.past, clear.upward, clear.usable, clear.above⟩ high target⟩

#print axioms TrialChildJets.withItems
#print axioms TrialChildJets.sameTests
#print axioms WindowSheetService.cleanedSteps_of_primary

end Hilbert16.CleanRoom.Series
