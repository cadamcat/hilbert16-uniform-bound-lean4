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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixSelect
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSelectedPath
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSelectedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # A single initial selection in the prepared recipe -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedChain

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open ScheduledPreparedPosition
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m k n d : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {free : Fin k₀ ↪o Fin k}

private theorem select_empty (H : ScheduledPreparedChain source free Y B) (empty : H.path = [])
    (t : ℕ → ℕ) (ht : StrictMono t) (skip : ℕ) :
    ∃ (C : PacketRegimeWitness (Y 0).core) (J : ScheduledPreparedChain source free Y C),
      H.Reselected J t skip :=
  ⟨_, H.subsequence t ht, rfl, rfl, rfl, rfl, fun _ h => h, SelectedPath.start (E := H.endpoint) empty ht skip⟩

set_option maxHeartbeats 2400000 in
/-- Pull a strictly increasing selection through the entire finite
calculation to the initial chart. If the first step was a selection,
it may be combined with the new one. The slots, the physical chart
and the entire prescribed sequence of final points are retained.
Source: `04-calculus.tex:1121–1135`; `05-elimination.tex:254–269,387–400`. -/
theorem reselect (H : ScheduledPreparedChain source free Y B)
    (skip : ℕ) (bound : skip ≤ 1) (request : CanSkip skip H.path)
    (t : ℕ → ℕ) (ht : StrictMono t) :
    ∃ (C : PacketRegimeWitness (Y 0).core) (J : ScheduledPreparedChain source free Y C),
      H.Reselected J t skip := by
  induction H generalizing t with
  | start origin initial scheduled =>
    exact select_empty (.start origin initial scheduled) rfl t ht skip
  | startRetested origin scheduled =>
    exact select_empty (.startRetested origin scheduled) rfl t ht skip
  | @absorb Tag n d b Y B H f valid read positive ih =>
    rw [path] at request
    have prior := CanSkip.before (E := H.endpoint) request (Or.inr (by simp))
    obtain ⟨C, J, selected⟩ := ih prior _ (read.storedMap.strictMono.comp ht)
    let r := read.selected ht selected.points
    have valid' : Stage.wellFormed Y C f := by
      unfold Stage.wellFormed
      rw [selected.points]
      exact PacketFormula.Admissible.comp (read.storedMap.strictMono.comp ht).tendsto_atTop f valid
    refine ⟨_, J.absorb f valid' r positive, read.selected_points ht selected.points, ?_, selected.clock, selected.initial, fun q h => selected.fixed q h, ?_⟩
    · exact congrArg (fun g => RealPacketMap.comp g read.storedMap.toRealPacketMap) selected.chart
    · exact selected.append bound prior (.absorb f) read.storedMap.map read.storedMap.strictMono
  | move H M step ih =>
    rw [path] at request
    have diff : M.instruction ≠ .select := by
      cases M <;> simp [Move.instruction]
    have prior := CanSkip.before (E := H.endpoint) request (Or.inr diff)
    obtain ⟨C, J, selected⟩ := ih prior _ (step.strict.comp ht)
    let next := step.selected ht selected.points
    refine ⟨_, J.move (M.selectedSamples ht) next, step.selected_points ht selected.points, ?_, selected.clock, selected.initial, fun q h => selected.fixed q h, ?_⟩
    · have kept := congrArg (fun g => RealPacketMap.comp g (step.scalarMap 0)) selected.chart
      cases M <;> exact kept
    · have kept := selected.append bound prior M.instruction (step.scalarMap 0).map step.strict
      cases M <;> exact kept
  | @narrow Tag n d b Y B H U W ready cut ih =>
    rw [path] at request
    have prior := CanSkip.before (E := H.endpoint) request (Or.inr (by simp))
    obtain ⟨C, J, selected⟩ := ih prior t ht
    have cut' : PreparedCut Y C U W := by
      refine ⟨cut.inside, fun a => ?_⟩
      rw [selected.points]
      exact cut.points (t a)
    refine ⟨_, J.narrow U W ready cut', selected.points, ?_, selected.clock, selected.initial, fun q h => selected.fixed q h, ?_⟩
    · exact congrArg (fun g => RealPacketMap.comp g (cut.scheduledScalarMap ready).toRealPacketMap) selected.chart
    · exact Reselected.append (s := id) (t := t) selected bound prior (.narrow U W) id strictMono_id
  | @implicit Tag n d q b u Y B H idx ready regular step ih =>
    rw [path] at request
    have prior := CanSkip.before (E := H.endpoint) request (Or.inr (by simp))
    obtain ⟨C, J, selected⟩ := ih prior _ (step.strict.comp ht)
    refine ⟨_, J.implicit idx ready regular (step.selected ht selected.points),
      step.selected_points ht selected.points, ?_, selected.clock, selected.initial, fun q h => selected.fixed q h, ?_⟩
    · exact congrArg (fun g => RealPacketMap.comp g (step.scalarMap 0)) selected.chart
    · exact selected.append bound prior (.solve b u idx) (step.scalarMap 0).map step.strict
  | @adjust Tag n d b Y B H offset small fixed ok ih =>
    rw [path] at request
    have prior := CanSkip.before (E := H.endpoint) request (Or.inr (by simp))
    obtain ⟨C, J, selected⟩ := ih prior t ht
    have ok' : RegimeAt (Y 0).core (fun a => C.point a + (offset ∘ t) a) := by
      refine ⟨reindex ok.choose t ht, ?_⟩
      rw [selected.points]
      exact congrArg (· ∘ t) ok.choose_spec
    refine ⟨_, J.adjust (offset ∘ t) (small.comp ht.tendsto_atTop) (fun a => fixed (t a)) ok',
      ?_, selected.chart, selected.clock, selected.initial, ?_, ?_⟩
    · rw [ok'.choose_spec, ok.choose_spec, selected.points]
      rfl
    · intro q h
      rw [FixedFreeAlong] at h ⊢
      exact ⟨selected.fixed q h.1, h.2⟩
    · exact Reselected.append (s := id) (t := t) selected bound prior .adjust id strictMono_id
  | subsequence H s hs ih =>
    rw [path] at request
    by_cases absorb : skip = 1 ∧ H.path = []
    · obtain ⟨rfl, empty⟩ := absorb
      refine ⟨_, H.subsequence (s ∘ t) (hs.comp ht), rfl, rfl, rfl, rfl, fun _ h => h, ?_⟩
      rw [path, path, empty]
      exact ⟨rfl, List.Forall₂.nil⟩
    have prior : CanSkip skip H.path := by
      intro one
      exact CanSkip.before (E := H.endpoint) request (Or.inl (fun eq => absorb ⟨one, eq⟩)) one
    obtain ⟨C, J, selected⟩ := ih prior _ (hs.comp ht)
    exact ⟨_, J.subsequence id strictMono_id, selected.points, selected.chart,
      selected.clock, selected.initial, fun q h => selected.fixed q h, selected.append bound prior .select id hs⟩

#print axioms reselect

end Hilbert16.CleanRoom.ScheduledPreparedChain
