import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRoutePassiveRootTest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFiniteRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayMoves
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestReselection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSelectedCopy
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledRootRecords
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Retesting a finite recipe with a leading passive block -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.OneRateLayers
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m n k q d l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {recipe : RootCertificate.Recipe P A} (records : ScheduledRootRecords recipe)
  (uniform : UniformRootLaws P.core) (positive : P.Positive)
  (recorded : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
  {c : Space l} {Y : Fin (d + 1) → RealPacketField Tag F l c}
  {B : PacketRegimeWitness (Y 0).core}

/-- Retest along the original samples of a completed finite history,
with prescribed passive coordinates tending to zero. A single
selection keeps the physical points and each passive value.
Source: `04-calculus.tex:1107–1137`; `05-elimination.tex:233–269,387–400`. -/
theorem ScheduledRootRecords.retest_leading_passive
    (laws : ScheduledPreparedRouteLaws (recipe.certificate uniform))
    (moves : ScheduledMoveRecords (recipe.certificate uniform))
    (H : ScheduledPreparedChain (recipe.certificate uniform)
      (OrderIso.refl (Fin k)).toOrderEmbedding Y B)
    (start : H.initial = (records.start uniform positive recorded).endpoint)
    (x : ℕ → Space q) (small : Tendsto x atTop (𝓝 0)) :
    ∃ (D : ScheduledPreparedEndpoint (recipe.certificate uniform))
      (p : ScheduledPreparedRetention H.endpoint D) (s : ℕ → ℕ),
      StrictMono s ∧ D.n = q + l ∧
        p.Chronological s (fun _ _ h => h.LeadingComparison) ∧
        p.ExactSamples s ∧ (H.Through → D.chain.Through) ∧
        HEq p.node (OrderIso.refl (Fin m)).toOrderEmbedding ∧
        HEq p.free (OrderIso.refl (Fin k)).toOrderEmbedding ∧
        ∀ i : Fin q, ∃ j : Fin D.n, j.val = i.val ∧
          ∀ a, D.anchors.point a (Fin.castAdd D.k j) = x (s a) i := by
  let O := packetOrdinaryFlag P.core A
  let S := preparedLeadingPassiveSaturation O A.flag_saturated H.index H.strict x small
  let free := (OrderIso.refl (Fin k)).toOrderEmbedding
  have eligible := preparedLeadingPassiveSaturation_eligible O A.flag_saturated H.index H.strict x small
  obtain ⟨test, served, paired, _⟩ :=
    records.retainedStart uniform positive recorded S free eligible
  let J := (ScheduledPreparedChain.startRetested (source := recipe.certificate uniform)
    (.ofTest eligible test) served).endpoint
  let v (a : ℕ) := a + test.offset
  have hv : StrictMono v := fun _ _ h => Nat.add_lt_add_right h _
  have tick (a : ℕ) : J.chain.index (id a) = H.index (v a) := rfl
  have initial : ∃ g : ScheduledPreparedRetention H.initial J,
      g.Chronological test.anchorMap.subsequence ∧ J.n - H.initial.n = q ∧
        HEq g.node (OrderIso.refl (Fin m)).toOrderEmbedding ∧
        HEq g.free (OrderIso.refl (Fin k)).toOrderEmbedding := by
    rw [start]
    refine ⟨scheduledSelectedRootRetention records uniform positive recorded S free eligible test served,
      paired, ?_, HEq.rfl, HEq.rfl⟩
    change q + n - n = q
    omega
  obtain ⟨g, first, dim, nodes, frees⟩ := initial
  obtain ⟨D, p, w, hw, ins, whole, _, keep⟩ :=
    H.retest_original_free laws (fun _ _ => Or.inr moves) (fun i => ⟨i, rfl⟩) g first strictMono_id hv tick
  have size : D.n - l = q := ins.2.2.2.symm.trans dim
  have le : l ≤ D.n := by
    let embedding : Fin l ↪ Fin D.n := p.ordinary
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding embedding
  obtain ⟨N, C, U, chart, points, _, _, _, paired', exactSamples⟩ :=
    p.reselect_exact whole ScheduledPreparedRetention.stable_leading
  let t (a : ℕ) := a + N
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  have dimension : D.n = q + l := by omega
  refine ⟨U.endpoint, p.selectedCopy U chart, (v ∘ w) ∘ t, (hv.comp hw).comp ht,
    dimension, paired', exactSamples, exactSamples.through,
    ins.1.symm.trans nodes, ins.2.1.symm.trans frees, ?_⟩
  intro i
  let j : Fin D.n := ⟨i.val, by omega⟩
  refine ⟨j, rfl, fun a => ?_⟩
  have fresh : j.val < D.n - l := by rw [size]; exact i.isLt
  have read := (keep.2 (t a)).2.1 j (Fin.castAdd n i) rfl fresh
  change C.point a (Fin.castAdd D.k j) = x (v (w (t a))) i
  rw [points]
  refine read.trans ?_
  change test.regime.point (w (t a)) (Fin.castAdd k (Fin.castAdd n i)) = _
  rw [test.point_eq]
  let a' := w (t a) + test.offset
  change Fin.append (Fin.append (x a') (O.ordinary (H.index a')))
    (fun j : Fin k => O.sequence.scale (H.index a') (F.freeNode j)) (Fin.castAdd k (Fin.castAdd n i)) = x a' i
  rw [Fin.append_left, Fin.append_left]

#print axioms ScheduledRootRecords.retest_leading_passive

end Hilbert16.CleanRoom.Route
