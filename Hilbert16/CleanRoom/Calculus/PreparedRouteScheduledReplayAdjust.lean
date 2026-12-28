import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdmittedCorrection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestCorrectionLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Preserving the inserted samples at corrected references -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D R S : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  (g : ScheduledPreparedRetention R S) {u v w : ℕ → ℕ}

/-- An admitted correction on the matched reference lifts by zero
on all inserted coordinates. Their values remain those at the
initial retest on the same further subsequence.
Source: `04-calculus.tex:1121–1137`; `05-elimination.tex:138–155,254–269,387–400`. -/
theorem replayAt_adjust_admitted (formation : Route.ScheduledPreparedFormationOn source)
    (offset : ℕ → Space (E.n + E.k)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (old : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a))
    (hw : StrictMono w) (ins : p.sameInsertion g)
    (paired : p.Chronological (v ∘ w) (fun _ _ h => h.zeroCoefficients))
    (keep : p.KeepsAddedAt S (u ∘ w) (v ∘ w))
    (inside : p.CorrectionRoom (fun a => D.anchors.point a + p.liftCorrection (offset (v (w a))))) :
    g.ReplayAt (E.adjustCoordinates offset small fixed old) u v := by
  obtain ⟨s, C, J, out, hs, _, clock, init, fixFree, next, whole, hit⟩ :=
    p.correct_prescribed_history formation paired offset small fixed inside old
  refine ⟨J.endpoint, out, w ∘ s, hw.comp hs, ins.change next,
    whole.of_stage_comparison (fun _ _ _ _ stage i => (stage.arrays i).limits),
    fun a => (hit a).1, ⟨init.trans keep.1.1, ?_⟩, ?_⟩
  · intro q h before
    change E.chain.FixedFreeAlong (v ∘ (w ∘ s) ∘ q) ∧
      (∀ᶠ a in atTop, packetFreeInput (offset (v (w (s (q a))))) = 0) at before
    exact fixFree q (keep.1.2 (s ∘ q) h before.1) before.2
  intro a
  refine ⟨(congrFun clock a).trans (keep.2 (s a)).1, ?_, ?_⟩
  · intro i j eq fresh
    exact ((hit a).2.2.1 i (paired.2.1.fresh fresh)).trans ((keep.2 (s a)).2.1 i j eq fresh)
  · intro i j eq fresh
    have same : out.free = p.free := eq_of_heq next.2.1
    have added : i ∉ range p.free := same ▸ fresh
    exact ((hit a).2.2.2.1 i added).trans ((keep.2 (s a)).2.2 i j eq added)

/-- A correction whose free part eventually vanishes on the selected
old indices always fits the common product. This includes arbitrary
vanishing ordinary corrections and finite changes of the free samples.
Source: `04-calculus.tex:1121–1137`; `05-elimination.tex:254–269,387–400`. -/
theorem replayAt_adjust (formation : Route.ScheduledPreparedFormationOn source)
    (offset : ℕ → Space (E.n + E.k)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (old : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a))
    (free : ∀ᶠ a in atTop, packetFreeInput (offset (v a)) = 0)
    (prior : g.ReplayAt E u v) : g.ReplayAt (E.adjustCoordinates offset small fixed old) u v := by
  obtain ⟨D, p, w, hw, ins, paired, _, keep⟩ := prior
  apply p.replayAt_adjust_admitted g formation offset small fixed old hw ins paired keep
  obtain ⟨width, positive, test⟩ := p.correction_width paired.1
  apply test offset
  filter_upwards [hw.tendsto_atTop.eventually free] with a fixedFree
  rw [Function.comp_apply, fixedFree, norm_zero]
  exact positive a

#print axioms replayAt_adjust_admitted
#print axioms replayAt_adjust

end Hilbert16.CleanRoom.ScheduledPreparedRetention
