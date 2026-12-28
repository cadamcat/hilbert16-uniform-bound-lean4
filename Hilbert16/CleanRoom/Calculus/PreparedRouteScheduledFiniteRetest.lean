import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAdjust
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayMoves
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPrefix
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySolve
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # The finite retest along the original free inputs -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedChain

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open ScheduledPreparedRetention

variable {T Tag : Type} {m₀ k₀ n₀ m k n d : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- When every free input is an original one, all corrections
satisfy this condition on every clock. -/
theorem fixedFreeAlong_of_surjective (H : ScheduledPreparedChain source free Y B)
    (all : Function.Surjective free) (v : ℕ → ℕ) : H.FixedFreeAlong v := by
  induction H generalizing v with
  | start | startRetested => exact True.intro
  | absorb _ _ _ read _ ih => exact ih (read.storedMap.subsequence ∘ v)
  | move _ _ step ih => exact ih (step.clock ∘ v)
  | narrow _ _ _ _ _ ih => exact ih v
  | implicit _ _ _ _ step ih => exact ih (step.clock ∘ v)
  | adjust _ _ _ fixed _ ih =>
    refine ⟨ih v, Eventually.of_forall fun a => ?_⟩
    funext j
    obtain ⟨i, rfl⟩ := all j
    exact fixed (v a) i
  | subsequence _ t _ ih => exact ih (t ∘ v)

set_option maxHeartbeats 2000000 in
/-- Retest each operation after pulling its prescribed sample indices
back to the preceding position. Use the same inserted samples
throughout the calculation. Source: `04-calculus.tex:1107–1137`. -/
theorem replay_controlled (H : ScheduledPreparedChain source free Y B)
    (laws : Route.ScheduledPreparedRouteLaws source) (covered : H.endpoint.MovesCovered)
    {v : ℕ → ℕ} (hv : StrictMono v) (control : H.FixedFreeAlong v ∨ H.endpoint.NoCut) :
    ∀ {S : ScheduledPreparedEndpoint source} (g : ScheduledPreparedRetention H.initial S)
      {t u : ℕ → ℕ} {compare : SlotComparison source}, g.Chronological t compare → StrictMono u →
      (∀ a, S.chain.index (u a) = H.index (v a)) → g.ReplayAt H.endpoint u v := by
  induction H generalizing v with
  | start | startRetested =>
    intro S g t u compare first hu tick
    exact g.replayAt_start first hu tick
  | absorb H f valid read positive ih =>
    simp only [ScheduledPreparedEndpoint.MovesCovered, ScheduledPreparedEndpoint.path, endpoint, path,
      ScheduledPreparedPosition.allSteps_append] at covered
    simp only [ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path, endpoint, path,
      ScheduledPreparedPosition.allSteps_append] at control
    intro S g t u compare first hu tick
    exact g.replayAt_store (E := H.endpoint) laws.formation f valid read positive
      (ih covered.1 (read.storedMap.strictMono.comp hv) (control.imp_right And.left) g first hu tick)
  | move H M step ih =>
    simp only [ScheduledPreparedEndpoint.MovesCovered, ScheduledPreparedEndpoint.path, endpoint, path,
      ScheduledPreparedPosition.allSteps_append] at covered
    simp only [ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path, endpoint, path,
      ScheduledPreparedPosition.allSteps_append] at control
    intro S g t u compare first hu tick
    exact g.replayAt_coveredMove (H := H) M step covered.2 hv
      (ih covered.1 (step.strict.comp hv) (control.imp_right And.left) g first hu tick)
  | narrow H U W ready cut ih =>
    simp only [ScheduledPreparedEndpoint.MovesCovered, ScheduledPreparedEndpoint.path, endpoint, path,
      ScheduledPreparedPosition.allSteps_append] at covered
    simp only [ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path, endpoint, path,
      ScheduledPreparedPosition.allSteps_append] at control
    intro S g t u compare first hu tick
    exact g.replayAt_narrow (E := H.endpoint) cut (ih covered.1 hv (control.imp_right And.left) g first hu tick)
  | implicit H idx ready reg step ih =>
    simp only [ScheduledPreparedEndpoint.MovesCovered, ScheduledPreparedEndpoint.path, endpoint, path,
      ScheduledPreparedPosition.allSteps_append] at covered
    simp only [ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path, endpoint, path,
      ScheduledPreparedPosition.allSteps_append] at control
    intro S g t u compare first hu tick
    exact g.replayAt_solve (HU := H) laws idx reg step hv
      (ih covered.1 (step.strict.comp hv) (control.imp_right And.left) g first hu tick)
  | adjust H offset small frozen ok ih =>
    simp only [ScheduledPreparedEndpoint.MovesCovered, ScheduledPreparedEndpoint.path, endpoint, path,
      ScheduledPreparedPosition.allSteps_append] at covered
    simp only [ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path, endpoint, path,
      ScheduledPreparedPosition.allSteps_append] at control
    intro S g t u compare first hu tick
    rcases control with fixed | uncut
    · rw [FixedFreeAlong] at fixed
      exact g.replayAt_adjust (E := H.endpoint) laws.formation offset small frozen ok
        fixed.2 (ih covered.1 hv (Or.inl fixed.1) g first hu tick)
    · exact g.replayAt_adjust_uncut (E := H.endpoint) laws.formation uncut.1 offset small frozen ok
        (ih covered.1 hv (Or.inr uncut.1) g first hu tick)
  | subsequence H sub strict ih =>
    simp only [ScheduledPreparedEndpoint.MovesCovered, ScheduledPreparedEndpoint.path, endpoint, path,
      ScheduledPreparedPosition.allSteps_append] at covered
    simp only [ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path, endpoint, path,
      ScheduledPreparedPosition.allSteps_append] at control
    intro S g t u compare first hu tick
    exact g.replayAt_select (E := H.endpoint) strict hv
      (ih covered.1 (strict.comp hv) (control.imp_right And.left) g first hu tick)

theorem replay_fixedFree (H : ScheduledPreparedChain source free Y B)
    (laws : Route.ScheduledPreparedRouteLaws source) (covered : H.endpoint.MovesCovered)
    {v : ℕ → ℕ} (hv : StrictMono v) (fixed : H.FixedFreeAlong v) :
    ∀ {S : ScheduledPreparedEndpoint source} (g : ScheduledPreparedRetention H.initial S)
      {t u : ℕ → ℕ} {compare : SlotComparison source}, g.Chronological t compare → StrictMono u →
      (∀ a, S.chain.index (u a) = H.index (v a)) → g.ReplayAt H.endpoint u v := by
  exact H.replay_controlled laws covered hv (Or.inl fixed)

#print axioms replay_controlled

/-- Retesting a history with only its original free inputs gives exact
projected samples on a single selection and preserves both leading
germs at every reached position.
Source: `04-calculus.tex:1107–1144`; `05-elimination.tex:254–269`. -/
theorem retest_original_free (H : ScheduledPreparedChain source free Y B)
    (laws : Route.ScheduledPreparedRouteLaws source) (covered : H.endpoint.MovesCovered)
    (all : Function.Surjective free)
    {S : ScheduledPreparedEndpoint source} (g : ScheduledPreparedRetention H.initial S)
    {t u v : ℕ → ℕ} {compare : SlotComparison source} (first : g.Chronological t compare)
    (hu : StrictMono u) (hv : StrictMono v) (tick : ∀ a, S.chain.index (u a) = H.index (v a)) :
    ∃ (D : ScheduledPreparedEndpoint source) (p : ScheduledPreparedRetention H.endpoint D) (w : ℕ → ℕ),
      StrictMono w ∧ p.sameInsertion g ∧
        p.Chronological (v ∘ w) (fun _ _ h => h.LeadingComparison) ∧
        (∀ a, p.project (D.anchors.point a) = B.point (v (w a))) ∧ p.KeepsAddedAt S (u ∘ w) (v ∘ w) := by
  obtain ⟨D, p, w, hw, ins, whole, hit, keep⟩ :=
    H.replay_fixedFree laws covered hv (H.fixedFreeAlong_of_surjective all v) g first hu tick
  exact ⟨D, p, w, hw, ins, whole.leading laws.formation, hit, keep⟩

#print axioms fixedFreeAlong_of_surjective
#print axioms replay_fixedFree
#print axioms retest_original_free

end Hilbert16.CleanRoom.ScheduledPreparedChain
