import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedRegime
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDisplacedRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Selecting both displaced regimes on a common sequence -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {sub : ℕ → ℕ} {compare : SlotComparison source}

/-- Project any refined correction along the old input names.
Vanishing displacements still vanish, and the original free positions
are among the retained coordinates. -/
theorem project_offset (v : ℕ → Space (D.n + D.k)) (small : Tendsto v atTop (𝓝 0))
    (fixed : ∀ a i, v a (Fin.natAdd D.n (D.oldFree i)) = 0) :
    Tendsto (p.project ∘ v) atTop (𝓝 0) ∧
      ∀ a i, (p.project ∘ v) a (Fin.natAdd E.n (E.oldFree i)) = 0 := by
  constructor
  · have near := (p.project_analytic 0).continuousAt.tendsto.comp small
    have zero : p.project (0 : Space (D.n + D.k)) = 0 := by rw [p.project_eq, map_zero]
    rwa [zero] at near
  · intro a i
    simp only [Function.comp_apply, project, Fin.append_right, p.originalFree i, fixed a i]

/-- At sufficiently late indices the corrected input, its projection
and both physical clocks agree, before selecting either new regime.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:387–400`. -/
theorem displaced_samples (paired : p.Chronological sub compare) (uncut : E.NoCut)
    (v : ℕ → Space (D.n + D.k)) (small : Tendsto v atTop (𝓝 0))
    (fixed : ∀ a i, v a (Fin.natAdd D.n (D.oldFree i)) = 0) :
    ∀ᶠ a in atTop, p.project (D.anchors.point a + v a) = E.anchors.point (sub a) + p.project (v a) ∧
      D.chain.index a = E.chain.index (sub a) ∧ p.AtPoint (D.anchors.point a + v a) := by
  filter_upwards [paired.1.anchors, paired.1.clock, p.displaced_component paired uncut v small fixed]
    with a hit clock read
  refine ⟨?_, clock, read.2.self_of_nhds⟩
  rw [p.project_eq, map_add, ← p.project_eq, hit]

/-- The selected displacements use just one common subsequence of both
histories. Membership in either displaced regime is a conclusion.
The old input may move in its inserted free directions, as may the
newly introduced inputs of the refinement.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:84–98,387–400`. -/
theorem paired_corrections (paired : p.Chronological sub compare) (uncut : E.NoCut)
    (v : ℕ → Space (D.n + D.k)) (small : Tendsto v atTop (𝓝 0))
    (fixed : ∀ a i, v a (Fin.natAdd D.n (D.oldFree i)) = 0)
    {ok : ℕ → Prop} (late : ∀ᶠ a in atTop, ok a) :
    ∃ (C : E.Correction) (V : D.Correction),
      C.index = sub ∘ V.index ∧ V.offset = v ∘ V.index ∧ C.offset = p.project ∘ V.offset ∧
      (∀ a, ok (V.index a)) ∧ (p.corrected C V).ExactSamples id ∧
      (p.corrected C V).Chronological id (fun _ _ g => g.zeroCoefficients) := by
  obtain ⟨priorSmall, priorFixed⟩ := p.project_offset v small fixed
  obtain ⟨s, hs, chosen, new⟩ := (paired.noCut uncut).corrected_regime strictMono_id v small fixed
    (late.and (p.displaced_samples paired uncut v small fixed))
  obtain ⟨t, ht, _, old⟩ := uncut.corrected_regime (paired.1.strict.comp hs) ((p.project ∘ v) ∘ s)
    (priorSmall.comp hs.tendsto_atTop) (fun a => priorFixed (s a)) (Eventually.of_forall fun _ => True.intro)
  have both := hs.comp ht
  have final : RegimeAt D.field.core (fun a => D.anchors.point (s (t a)) + v (s (t a))) := by
    refine ⟨reindex new.choose t ht, ?_⟩
    exact funext fun a => congrFun new.choose_spec (t a)
  let V : D.Correction :=
    ⟨s ∘ t, both, v ∘ (s ∘ t), small.comp both.tendsto_atTop, fun a => fixed (s (t a)), final⟩
  let C : E.Correction :=
    ⟨sub ∘ V.index, paired.1.strict.comp both, p.project ∘ V.offset, priorSmall.comp both.tendsto_atTop,
      fun a => priorFixed (s (t a)), old⟩
  refine ⟨C, V, rfl, rfl, rfl, fun a => (chosen (t a)).1, ?_,
    p.corrected_chronological paired uncut C V rfl (fun _ => rfl)⟩
  refine ⟨fun a => ?_, fun a => (chosen (t a)).2.2.1, fun a => ?_⟩
  · rw [V.point, C.point]
    exact (chosen (t a)).2.1
  · rw [V.point]
    have read := (chosen (t a)).2.2.2
    exact ⟨read.target, read.original, read.map, read.scale, read.value⟩

#print axioms project_offset
#print axioms displaced_samples
#print axioms paired_corrections

end Hilbert16.CleanRoom.ScheduledPreparedRetention
