import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.OldAnswerReads
/-! # The old list on the rejoined witnesses

One reply to the old working request reads every requested occurrence
on the same rejoined family. Its safe columns and label growth use the
same evaluations and the same original frame marks.
Source: `03-separation.tex:91–112,149–172`;
`04-calculus.tex:95–127,223–241,1077–1086`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ} (law : ListAnswers V L g)
  {a : law.Answer} {ι : Type} {A : ControlledPacketTests F b (law.working a).controls ι}

/-- The rejoined family supplies joint safe columns at the old marks.
The owning symbols can use the context occurrence of this very reply. -/
theorem exists_old_safe_reply_on_rejoined_trials (D : RejoinedTrialData A) (angular : D.family.InAngularRooms)
    (carried : V.carrier.Carries A) {w : ℕ} (index : Fin (w + 1) → Fin v) (on : law.On a (range index))
    {K : PacketCore Tag F n b} (background : K.background = C.background) (logarithm : K.logarithm = C.logarithm)
    (E : ∀ i, PacketFlagEvaluation K (A.test i)) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ J : OwnEstimates ((law.working a).select index) D.family (fun e => L (index e)),
      (∀ e i, (J.evaluation e i).lift = (E i).lift) ∧
      (∀ e Q, Q.Refines ((law.working a).member (index e)) →
        PacketLabelGrowth (D.family.withItems ((law.working a).items (index e))) (J.evaluation e) Q (g (index e) Q)) ∧
      ∃ far : RateThreshold m, CommonFar D.family far ∧
        (∀ i z, ForwardTarget D.family far i z → J.threshold.Ready (D.family.test i).path z.re) ∧
        ∀ e i (u : ℝ), (D.family.test i).geometry.commonStart < u → ForwardTarget D.family far i u →
          GoodWindows (D.family.test i) (law.working a).controls.collarWindowConstant
            (Icc (u - (law.working a).controls.safeIntervalLength) (u + (law.working a).controls.safeIntervalLength))
            (packetRealSourcePath (D.family.test i)) ((law.good a).sets δ) u →
          SafeColumn (J.evaluation e i) (J.bounds e).threshold (J.bounds e).constant u := by
  let seeds := listSeeds (W := (law.working a).select index) (fun e => L (index e)) background logarithm
    (A := D.family) (D.seed E)
  obtain ⟨J, lifts, _, _, _, grow, far, hfar, ready, safe⟩ :=
    law.reply a index on ι D.family angular (D.carries V.carrier carried) seeds (fun _ _ _ => rfl) δ δ0
  exact ⟨J, lifts, grow, far, hfar, ready, safe⟩

end Hilbert16.CleanRoom.Series

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ} (law : PreparedListAnswers V L g)
  {a : law.Answer} {ι : Type} {W : PacketRequest m n k b} {B : ControlledPacketTests F b W ι}

end Hilbert16.CleanRoom.Series
