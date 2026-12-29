import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.OldAnswerReads
import Hilbert16.CleanRoom.Calculus.PreparedPrimaryLowerRead
import Hilbert16.CleanRoom.Calculus.SolvedTrimmedWindows
import Hilbert16.CleanRoom.Calculus.WindowOldAnswerReads
/-! # The prepared old reply on the literal sheet trials -/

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

end Hilbert16.CleanRoom.Series
