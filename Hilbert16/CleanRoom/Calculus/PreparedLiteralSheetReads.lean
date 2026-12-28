import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.OldAnswerReads
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedPrimaryLowerRead
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.SegmentTrials
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.SolvedTrimmedWindows
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialPointSteps
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowOldAnswerReads
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The prepared old reply on the literal sheet trials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
  Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch room.problem}
  {G : LiftedImplicitGraph S room branch} {V : ServedChart S.context}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {column : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {c : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko}
  {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  {law : PreparedListAnswerData (V.restrict frameCut) old g} (a : law.Answer)

/-- The selected sheets and segments are kept when reading the trials at
a literal cut of their earlier admission. Source: `04-calculus.tex:42–77,795–855`. -/
def WindowSheetService.withTrialServing
    (Y : WindowSheetService G V mark column J ρ (law.working a).controls A N)
    (reader : WindowFrameServing V.chart V.mark V.power (law.working a).controls Y.trials) :
    WindowSheetService G V mark column J ρ (law.working a).controls A N :=
  { Y with serving := reader }

/-- The cleaned steps depend on the actual tests, their ready threshold
and the selected marked points. They survive a change of the presentation
of the comparison family at those same points.
Source: `04-calculus.tex:42–77,494–537,839–855`. -/
theorem WindowSheetService.cleanedWindowSteps_withTrialServing
    {Y : WindowSheetService G V mark column J ρ (law.working a).controls A N}
    (reader : WindowFrameServing V.chart V.mark V.power (law.working a).controls Y.trials)
    (tests : ∀ i, reader.actual.test i = Y.serving.actual.test i)
    (threshold : reader.actual.threshold = Y.serving.actual.threshold)
    {K : PacketAtlas Tag F (n + q) (Fin.append b u)} {asked : List (TransitionRequest m)} {d : ℕ}
    (paid : Y.CleanedWindowSteps K asked d) : (Y.withTrialServing a reader).CleanedWindowSteps K asked d := by
  obtain ⟨H, M, common, steps⟩ := paid
  refine ⟨H, M, common, fun Z includeAsked => ?_⟩
  obtain ⟨next, lift, read⟩ := steps Z includeAsked
  refine ⟨next, lift, fun i t ht owned => ?_⟩
  have work := read i t ht owned
  unfold StepPaidAt at work ⊢
  simp only [WindowSheetService.withTrialServing]
  rw [tests i]
  intro clear high target
  have ready : ForwardTarget Y.serving.actual H i (Y.trials.point i) := by
    simpa only [ForwardTarget, tests i, threshold] using target
  exact work clear high ready

/-- The selected old answer reads short windows on the literal sheet
trials of its earlier admission. The cleaned transitions read the same
sheet and segment points. Source: `04-calculus.tex:42–77,494–537,839–869`. -/
theorem WindowSheetService.exists_preparedSheetReplyWithin_of_higher
    (short : law.ShortWindows) (Y : WindowSheetService G V mark column J ρ (law.working a).controls A N)
    {R : PacketRequest m n k b} {B : ControlledPacketTests F b R Y.Index}
    {near : Set (ComplexSpace (n + q))} {order : ℕ}
    {Z : WindowFrameTrials V.chart near order B}
    {high : PacketRequest m (n + q) k (Fin.append b u)} (long : WindowFrameServing V.chart V.mark V.power high Z)
    (fit : (law.working a).controls.Refines high)
    (angles : high.maximumJoinEpsilon = (law.working a).controls.maximumJoinEpsilon)
    (orders : (law.working a).controls.taylorOrder ≤ high.jetOrder)
    (clock : (law.working a).controls.backstep + law.reserve a ≤ high.backstep)
    (explicit : ∀ i, ExplicitRulesTo (long.actual.test i).path ((long.actual.test i).workingAnchor - high.backstep))
    (same : ∀ i, Y.serving.actual.test i = (long.actual.test i).weaken fit)
    (threshold : Y.serving.actual.threshold = long.actual.threshold)
    (points : ∀ i, Z.point i = Y.trials.point i)
    {K : PacketAtlas Tag F (n + q) (Fin.append b u)} {asked : List (TransitionRequest m)} {d : ℕ}
    (clean : Y.CleanedWindowSteps K asked d) :
    ∃ reader : WindowFrameServing V.chart V.mark V.power (law.working a).controls Y.trials,
      (∀ i, reader.actual.test i = Y.serving.actual.test i) ∧ reader.actual.threshold = Y.serving.actual.threshold ∧
      (∀ i, (reader.seed i).lift = (Y.serving.seed i).lift) ∧
      (Y.withTrialServing a reader).CleanedWindowSteps K asked d ∧
      ∀ {w : ℕ} (index : Fin (w + 1) → Fin v) (on : law.On a (range index))
        (seed : ∀ e i, PacketFlagEvaluation (old (index e)).core
          ((reader.actual.withItems ((law.working a).items (index e))).test i)),
        (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
          ListReplyWithin ((law.working a).select index) reader.actual (fun e => old (index e))
            (fun e => law.cuts a (index e) (law.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on))
            seed (fun e => g (index e)) (fun _ => (law.good a).sets δ) ((law.working a).controls.safeIntervalLength / 3) := by
  obtain ⟨reader, tests, levels, lifts, reply⟩ :=
    WindowSheetService.exists_preparedTrialReplyWithin_of_higher a short Y long fit angles
      orders clock explicit same threshold points
  exact ⟨reader, tests, levels, lifts, Y.cleanedWindowSteps_withTrialServing a reader tests levels clean, reply⟩

/-- The selected prepared old answer supplies the marked numerical
reply of each member on the literal reading family. -/
theorem WindowSheetService.markedMemberReplies_of_preparedReply
    (Y : WindowSheetService G V mark column J ρ (law.working a).controls A N)
    (onU : law.On a univ)
    (reply : ∀ {w : ℕ} (index : Fin (w + 1) → Fin v) (on : law.On a (range index))
      (seed : ∀ e i, PacketFlagEvaluation (old (index e)).core
        ((Y.serving.actual.withItems ((law.working a).items (index e))).test i)),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
        ListReplyWithin ((law.working a).select index) Y.serving.actual (fun e => old (index e))
          (fun e => law.cuts a (index e) (law.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on))
          seed (fun e => g (index e)) (fun _ => (law.good a).sets δ) ((law.working a).controls.safeIntervalLength / 3)) :
    Y.MarkedMemberReplies frameCut old g (W := law.working a) := by
  intro x
  let index : Fin 1 → Fin v := fun _ => x
  have on := law.on_subset a univ (range index) (subset_univ _) onU
  let seeds := listSeeds (W := (law.working a).select index) (fun i => old (index i))
    (V.restrict frameCut).background (V.restrict frameCut).logarithm Y.serving.seed
  have width : (law.working a).controls.safeIntervalLength / 3 ≤ (law.working a).controls.safeIntervalLength := by
    linarith [(law.working a).controls.safeIntervalLength_positive]
  exact ⟨_, _, (reply index on seeds (fun _ _ _ => rfl) 1 one_pos).full width⟩

/-- The selected old answer and every scheduled cleanup read the same
short restriction of a common earlier sheet trial family.
Source: `04-calculus.tex:42–77,494–537,839–869`. -/
theorem WindowSheetService.exists_preparedMarkedSheetReplies_of_higher
    (short : law.ShortWindows) (onU : law.On a univ)
    (Y : WindowSheetService G V mark column J ρ (law.working a).controls A N)
    {R : PacketRequest m n k b} {B : ControlledPacketTests F b R Y.Index}
    {near : Set (ComplexSpace (n + q))} {order : ℕ}
    {Z : WindowFrameTrials V.chart near order B}
    {high : PacketRequest m (n + q) k (Fin.append b u)} (long : WindowFrameServing V.chart V.mark V.power high Z)
    (fit : (law.working a).controls.Refines high)
    (angles : high.maximumJoinEpsilon = (law.working a).controls.maximumJoinEpsilon)
    (orders : (law.working a).controls.taylorOrder ≤ high.jetOrder)
    (clock : (law.working a).controls.backstep + law.reserve a ≤ high.backstep)
    (explicit : ∀ i, ExplicitRulesTo (long.actual.test i).path ((long.actual.test i).workingAnchor - high.backstep))
    (same : ∀ i, Y.serving.actual.test i = (long.actual.test i).weaken fit)
    (threshold : Y.serving.actual.threshold = long.actual.threshold)
    (points : ∀ i, Z.point i = Y.trials.point i)
    {σ : Type} (K : σ → PacketAtlas Tag F (n + q) (Fin.append b u))
    (asked : σ → List (TransitionRequest m)) (d : ℕ)
    (clean : ∀ i, Y.CleanedWindowSteps (K i) (asked i) d) :
    ∃ reader : WindowFrameServing V.chart V.mark V.power (law.working a).controls Y.trials,
      (∀ i, reader.actual.test i = Y.serving.actual.test i) ∧ reader.actual.threshold = Y.serving.actual.threshold ∧
      (∀ i, (reader.seed i).lift = (Y.serving.seed i).lift) ∧
      (Y.withTrialServing a reader).MarkedMemberReplies frameCut old g (W := law.working a) ∧
      ∀ i, (Y.withTrialServing a reader).CleanedWindowSteps (K i) (asked i) d := by
  obtain ⟨reader, tests, levels, lifts, reply⟩ :=
    WindowSheetService.exists_preparedTrialReplyWithin_of_higher a short Y long fit angles
      orders clock explicit same threshold points
  refine ⟨reader, tests, levels, lifts, ?_, fun i =>
    Y.cleanedWindowSteps_withTrialServing a reader tests levels (clean i)⟩
  exact WindowSheetService.markedMemberReplies_of_preparedReply a (Y.withTrialServing a reader) onU reply

#print axioms WindowSheetService.exists_preparedMarkedSheetReplies_of_higher
#print axioms WindowSheetService.markedMemberReplies_of_preparedReply
#print axioms WindowSheetService.exists_preparedSheetReplyWithin_of_higher
#print axioms WindowSheetService.cleanedWindowSteps_withTrialServing

end Hilbert16.CleanRoom.Series
