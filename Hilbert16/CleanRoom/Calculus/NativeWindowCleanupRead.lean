import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.CleanedReads
import Hilbert16.CleanRoom.Calculus.MatchedWindowCleanup
import Hilbert16.CleanRoom.Calculus.NativeBoundedCleanedSteps
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveTargetsAfter
import Hilbert16.CleanRoom.Calculus.PreparedCanonicalSteps
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialPointSteps
import Hilbert16.CleanRoom.Calculus.WindowFrame
/-! # The prepared cleaned reply at the sheet trials

The ordinary and angular trials read the same marked input and
owning scale. A rate and gap threshold selects the matched points.
Source: `03-separation.tex:91–147`; `04-calculus.tex:42–77,494–537,839–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {R W ask : PacketRequest m n k b}
  {n₀ n₁ : ℕ} {b₀ : Space n₀} {b₁ : Space n₁}
  {R₀ : PacketRequest m n₀ k b₀} {R₁ : PacketRequest m n₁ k b₁}
  {ι κ : Type} {A : ControlledPacketTests F b₀ R₀ ι} {T : ControlledPacketTests F b₁ R₁ κ}
  {room room' : Set (ComplexSpace n)} {order order' : ℕ}
  {X : WindowFrameTrials C room order A} {Y : WindowFrameTrials C room' order' T}
  {mark mark' : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power power' lead : ℝ} {d : ℕ}

/-- The bounded native answer pays the trimmed step of each zero-prefix
transition asked on the primary sheet trials. -/
theorem exists_cleaned_steps_on_sheet_trials
    (S : WindowFrameServing C mark power R X) (U : WindowFrameServing C mark' power' W Y)
    (seed : ∀ i, PacketFlagEvaluation K (U.actual.test i))
    (O : FlagPacketResponse U.actual seed) (keeps : O.KeepsJoins)
    (cleaned : TargetCleanedTransitionsAfter (sourceCleanupCut K ask) lead O)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ ask.derivatives)
    (same : ∀ i, (seed i).lift = (U.seed i).lift)
    (log : ∀ sign j, K.logarithm sign j j = C.logarithm sign j j)
    (early : ∀ i, (U.actual.test i).workingAnchor - W.backstep + lead < (Y.point i).re)
    {gate : RateThreshold m} (readyGate : CommonFar S.actual gate)
    (cover : ∀ i, gate.Ready (S.actual.test i).path (X.point i).re →
      ∃ a : κ, Y.input a = X.input i ∧ (Y.sign a, Y.band a) = (X.sign i, X.band i) ∧
        (U.seed a).lift = (S.seed i).lift ∧
        (∀ e, RateGapExpression e →
          e.eval (T.test a).path (Y.point a).re = e.eval (S.actual.test i).path (X.point i).re) ∧
        (((S.actual.test i).geometry.room (X.sign i) (X.band i)).good (X.point i).re <
            signedHeight (X.sign i) (X.point i) →
          ((T.test a).geometry.room (Y.sign a) (Y.band a)).good (Y.point a).re -
            ((T.test a).geometry.room (Y.sign a) (Y.band a)).collarWidth (Y.point a).re <
              signedHeight (Y.sign a) (Y.point a))) :
    ∃ H : RateThreshold m, ∃ M > 0, CommonFar S.actual H ∧
      ∀ Z : List (TransitionRequest m), (∀ t ∈ Z, t ∈ ask.transitions ∧ t.prefixValues = 0) →
        ∃ next : ι → Bool → Fin m → Tag,
          (∀ i sign j (h : j.val + 1 < m), next i sign j = (S.seed i).lift sign ⟨j.val + 1, h⟩) ∧
          StepsPaidAt S.actual X.point (fun i => (X.sign i, X.band i))
            (fun i => (S.seed i).lift) next (fun sign j => C.logarithm sign j j) K.toPacketAtlas true Z d H M := by
  obtain ⟨H, M, common, positive, reads⟩ := cleanedSteps_of_boundedReply keeps cleaned words
  refine ⟨⟨gate.comparisons ++ H.comparisons⟩, M, positive, readyGate.append common, fun Z asked => ?_⟩
  let last (i : κ) := (O.evaluation i).terminalLift
  have steps : StepsPaidAt U.actual Y.point (fun i => (Y.sign i, Y.band i)) (fun i => (U.seed i).lift)
      (fun i => nextTag (U.seed i).lift (last i)) (fun sign j => C.logarithm sign j j) K.toPacketAtlas true Z d H M := by
    refine stepsPaidAt_of_prepared_canonical (fun t ht => (asked t ht).2) early ?_
    intro i t ht _ clear high late ready
    obtain ⟨mem, zero⟩ := asked t ht
    have step := reads i t mem zero (Y.point i) clear high late ready
    have terms : ((sourceCleanupCut K ask) t mem zero).terms =
        (sourcePrefixTruncation K.tree t.sign t.band 0 t.budget).terms :=
      congrArg (fun values => (sourcePrefixTruncation K.tree t.sign t.band values t.budget).terms) zero
    simpa only [terms, keptTerms, ite_true, same i, log, last] using step
  obtain ⟨next, following, _, read⟩ := steps_paid_at_of_matched_window_cover S U readyGate common common last
    (fun i sign => (S.seed i).lift sign C.firstBand) cover steps
  exact ⟨next, following, read⟩

#print axioms exists_cleaned_steps_on_sheet_trials

end Hilbert16.CleanRoom.Series
