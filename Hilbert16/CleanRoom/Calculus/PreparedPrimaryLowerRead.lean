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
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.ScheduledAdmissionWindows
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowLowerAdmission
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
/-! # The prepared old reply at the lower primary reading cut -/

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

/-- The higher earlier trial pays the old short reply at lower orders and
the original marked trial points. The resulting reader is the literal cut of
the earlier carried admission of the selected old answer.
Source: `04-calculus.tex:42–77,223–241,795–855`. -/
theorem WindowSheetService.exists_preparedTrialReplyWithin_of_higher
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
    (points : ∀ i, Z.point i = Y.trials.point i) :
    ∃ reader : WindowFrameServing V.chart V.mark V.power (law.working a).controls Y.trials,
      (∀ i, reader.actual.test i = Y.serving.actual.test i) ∧ reader.actual.threshold = Y.serving.actual.threshold ∧
      (∀ i, (reader.seed i).lift = (Y.serving.seed i).lift) ∧
      ∀ {w : ℕ} (index : Fin (w + 1) → Fin v) (on : law.On a (range index))
        (seed : ∀ e i, PacketFlagEvaluation (old (index e)).core
          ((reader.actual.withItems ((law.working a).items (index e))).test i)),
        (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
          ListReplyWithin ((law.working a).select index) reader.actual (fun e => old (index e))
            (fun e => law.cuts a (index e) (law.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on))
            seed (fun e => g (index e)) (fun _ => (law.good a).sets δ) ((law.working a).controls.safeIntervalLength / 3) := by
  let fitAdmission := fit.extend_readingBackstep (le_add_of_nonneg_right (law.reserve_nonnegative a)) clock
  let read := refines_replyReference (law.working a).controls (law.reserve_nonnegative a)
  obtain ⟨admission, reader, carried, literal, tests, levels⟩ :=
    long.exists_sameTrialsFromAdmission Y.serving (law.reserve_nonnegative a) fitAdmission read
      angles orders explicit same threshold points
  refine ⟨reader, tests, levels, fun i => (reader.lifts i).trans (Y.serving.lifts i).symm, ?_⟩
  rw [literal]
  intro w index on
  exact short.reply_at_larger_reserve a index on (law.reserve_nonnegative a)
    le_rfl admission.actual admission.angular carried

#print axioms WindowSheetService.exists_preparedTrialReplyWithin_of_higher

end Hilbert16.CleanRoom.Series
