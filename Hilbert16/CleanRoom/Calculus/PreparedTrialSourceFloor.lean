import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.OldAnswerReads
import Hilbert16.CleanRoom.Calculus.PreparedLiteralSheetReads
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowLowerAdmission
import Hilbert16.CleanRoom.Calculus.WindowOldAnswerReads
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
/-! # The source floor of a marked sheet reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- A scheduled trial uses the precision of the selected old answer at
the power of its trial chart. -/
def PreparedListAnswerData.WithTrialControls (S : PreparedListAnswerData V L G) (a : S.Answer)
    (scheduled : Option (ScheduledReplyControls V)) (reply : Option ℝ → Prop) : Prop :=
  match scheduled with
  | none => reply none
  | some controls => V.power ≤ controls.power → (∀ family, S.RepliesAtControls a univ family controls) →
      reply (some controls.sourcePrecision)

theorem PreparedListAnswerData.withTrialControls_of_paid (S : PreparedListAnswerData V L G) (a : S.Answer)
    (scheduled : Option (ScheduledReplyControls V)) {reply : Option ℝ → Prop}
    (read : (∀ controls, scheduled = some controls → V.power ≤ controls.power ∧ (∀ family, S.RepliesAtControls a univ family controls)) →
      reply (scheduled.map ScheduledReplyControls.sourcePrecision)) : S.WithTrialControls a scheduled reply := by
  cases scheduled with
  | none => exact read (fun _ impossible => nomatch impossible)
  | some controls =>
    intro power paid
    exact read (fun _ same => Option.some.inj same ▸ ⟨power, paid⟩)

theorem PreparedListAnswerData.WithTrialControls.read {S : PreparedListAnswerData V L G} {a : S.Answer}
    {scheduled : Option (ScheduledReplyControls V)} {reply : Option ℝ → Prop}
    (h : S.WithTrialControls a scheduled reply)
    (paid : ∀ controls, scheduled = some controls → V.power ≤ controls.power ∧ (∀ family, S.RepliesAtControls a univ family controls)) :
    reply (scheduled.map ScheduledReplyControls.sourcePrecision) := by
  cases scheduled with
  | none => exact h
  | some controls => exact h (paid controls rfl).1 (paid controls rfl).2

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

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

/-- Each selected member's floor is paid by the very estimates carrying
its marked reply, literal cuts and short windows.
Source: `04-calculus.tex:42–77,223–241,795–855`. -/
def WindowSheetService.MarkedMemberRepliesAtFloor
    (frameCut : PacketRestriction S.context Ko) (old : Fin v → FrameAtom Ko)
    (g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ)
    {W : ListRequest m (n + q) k v (Fin.append b u)}
    (X : WindowSheetService G V mark column J ρ W.controls A N) (floor : ℝ) : Prop :=
  ∀ x : Fin v,
    let index : Fin 1 → Fin v := fun _ => x
    ∃ (cuts : ∀ e, WorkingCuts (old (index e)).core ((W.select index).member e))
      (good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space ((n + q) + k)))
      (estimates : OwnEstimates (W.select index) X.serving.actual (fun e => old (index e))),
      floor ≤ (estimates.bounds 0).sourcePrecision ∧
      ListReplyWithinAt (W.select index) X.serving.actual (fun e => old (index e)) cuts
        (listSeeds (W := W.select index) (fun e => old (index e))
          (V.restrict frameCut).background (V.restrict frameCut).logarithm X.serving.seed)
        (fun e => g (index e)) good (W.controls.safeIntervalLength / 3) estimates

/-- The marked reply at the full window uses the same witness. -/
theorem WindowSheetService.MarkedMemberRepliesAtFloor.toMarkedReplies
    {W : ListRequest m (n + q) k v (Fin.append b u)}
    {X : WindowSheetService G V mark column J ρ W.controls A N} {floor : ℝ}
    (paid : X.MarkedMemberRepliesAtFloor frameCut old g (W := W) floor) :
    X.MarkedMemberReplies frameCut old g (W := W) := by
  intro x
  obtain ⟨cuts, good, estimates, _, short⟩ := paid x
  have width : W.controls.safeIntervalLength / 3 ≤ W.controls.safeIntervalLength := by
    linarith [W.controls.safeIntervalLength_positive]
  exact ⟨cuts, good, ListReplyWithin.full ⟨estimates, short⟩ width⟩

/-- The scheduled admission reads its announced floor on the literal
sheet trials. The higher family fits the admitted side power, and the
lower reader keeps the original points, tests, marks and threshold.
Source: `04-calculus.tex:42–77,223–241,795–855`. -/
theorem WindowSheetService.exists_preparedMarkedRepliesAtFloor_of_higher
    {law : PreparedListAnswerData (V.restrict frameCut) old g} (a : law.Answer)
    (controls : ScheduledReplyControls (V.restrict frameCut)) (onU : law.On a univ)
    {family : ScheduledFamilyBounds m} (paid : law.RepliesAtControls a univ family controls)
    (Y : WindowSheetService G V mark column J ρ (law.working a).controls A N)
    {R : PacketRequest m n k b} {B : ControlledPacketTests F b R Y.Index}
    {near : Set (ComplexSpace (n + q))} {order : ℕ}
    {Z : WindowFrameTrials V.chart near order B}
    {high : PacketRequest m (n + q) k (Fin.append b u)} (long : WindowFrameServing V.chart V.mark V.power high Z)
    (power : ∀ i, (long.actual.test i).geometry.sidePower ≤ controls.power)
    (fit : (law.working a).controls.Refines high)
    (angles : high.maximumJoinEpsilon = (law.working a).controls.maximumJoinEpsilon)
    (orders : (law.working a).controls.taylorOrder ≤ high.jetOrder)
    (clock : (law.working a).controls.backstep + law.reserve a ≤ high.backstep)
    (explicit : ∀ i, ExplicitRulesTo (long.actual.test i).path ((long.actual.test i).workingAnchor - high.backstep))
    (same : ∀ i, Y.serving.actual.test i = (long.actual.test i).weaken fit)
    (threshold : Y.serving.actual.threshold = long.actual.threshold)
    (points : ∀ i, Z.point i = Y.trials.point i)
    (within :
      let fitAdmission := fit.extend_readingBackstep (le_add_of_nonneg_right (law.reserve_nonnegative a)) clock
      let read := refines_replyReference (law.working a).controls (law.reserve_nonnegative a)
      let selected := long.exists_sameTrialsFromAdmission Y.serving (law.reserve_nonnegative a) fitAdmission read
        angles orders explicit same threshold points
      family.Contains selected.choose.actual) :
    ∃ reader : WindowFrameServing V.chart V.mark V.power (law.working a).controls Y.trials,
      (∀ i, reader.actual.test i = Y.serving.actual.test i) ∧
      reader.actual.threshold = Y.serving.actual.threshold ∧
      (∀ i, (reader.seed i).lift = (Y.serving.seed i).lift) ∧
      (Y.withTrialServing a reader).MarkedMemberRepliesAtFloor frameCut old g (W := law.working a)
        controls.sourcePrecision := by
  let fitAdmission := fit.extend_readingBackstep (le_add_of_nonneg_right (law.reserve_nonnegative a)) clock
  let read := refines_replyReference (law.working a).controls (law.reserve_nonnegative a)
  have selected := long.exists_sameTrialsFromAdmission Y.serving (law.reserve_nonnegative a) fitAdmission read
    angles orders explicit same threshold points
  let admission := selected.choose
  obtain ⟨reader, carried, literal, tests, levels⟩ := selected.choose_spec
  have admitted : ((V.restrict frameCut).atPower controls.power controls.power_gt_two controls.power_le).carrier.Carries
      admission.actual := by
    refine ⟨carried.tuned, fun i => ?_, carried.references, carried.taylor⟩
    change ((admission.actual.weaken read rfl).test i).geometry.sidePower ≤ controls.power
    rw [← literal, tests i, same i]
    exact power i
  refine ⟨reader, tests, levels, fun i => (reader.lifts i).trans (Y.serving.lifts i).symm, fun x => ?_⟩
  let index : Fin 1 → Fin v := fun _ => x
  have on := law.on_subset a univ (range index) (subset_univ _) onU
  have paidReply :
      ∀ seed : ∀ e i, PacketFlagEvaluation (old (index e)).core
        ((reader.actual.withItems ((law.working a).items (index e))).test i),
      ∃ (cuts : ∀ e, WorkingCuts (old (index e)).core (((law.working a).select index).member e))
        (good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space ((n + q) + k)))
        (estimates : OwnEstimates ((law.working a).select index) reader.actual (fun e => old (index e))),
        controls.sourcePrecision ≤ (estimates.bounds 0).sourcePrecision ∧
        ListReplyWithinAt ((law.working a).select index) reader.actual (fun e => old (index e)) cuts seed
          (fun e => g (index e)) good ((law.working a).controls.safeIntervalLength / 3) estimates := by
    rw [literal]
    intro seed
    have lifts (e e' : Fin 1) i : (seed e i).lift = (seed e' i).lift := by
      rw [Subsingleton.elim e e']
    obtain ⟨estimates, floor, short⟩ := paid index on (subset_univ _) Y.Index admission.actual
      within admission.angular admitted seed lifts 1 one_pos
    exact ⟨_, _, estimates, floor 0, short⟩
  exact paidReply (listSeeds (W := (law.working a).select index) (fun e => old (index e))
    (V.restrict frameCut).background (V.restrict frameCut).logarithm reader.seed)

#print axioms WindowSheetService.MarkedMemberRepliesAtFloor.toMarkedReplies
#print axioms WindowSheetService.exists_preparedMarkedRepliesAtFloor_of_higher

end Hilbert16.CleanRoom.Series
