import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedRegime
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRoomIn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Exact hits on the corrected scheduled history -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : ScheduledPreparedEndpoint source}

/-- A correction keeps the inputs at the specified indices and then
adds a displacement. All original free coordinates remain fixed.
Source: `05-elimination.tex:84–98,387–400`. -/
structure Correction (E : ScheduledPreparedEndpoint source) where
  index : ℕ → ℕ
  strict : StrictMono index
  offset : ℕ → Space (E.n + E.k)
  small : Tendsto offset atTop (𝓝 0)
  fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0
  regime : RegimeAt E.field.core (fun a => E.anchors.point (index a) + offset a)

namespace Correction

variable (C : E.Correction)

def result : ScheduledPreparedEndpoint source :=
  (E.selectAnchors C.index C.strict).adjustCoordinates C.offset C.small C.fixed C.regime

theorem point (a : ℕ) :
    C.result.anchors.point a = E.anchors.point (C.index a) + C.offset a :=
  congrFun C.regime.choose_spec a

theorem initial : C.result.chain.initial = E.chain.initial := rfl
theorem chart : C.result.chain.rootMap = E.chain.rootMap := rfl
theorem clock : C.result.chain.index = E.chain.index ∘ C.index := rfl

theorem graph (prior : E.GraphRecipe) : C.result.GraphRecipe := by
  simp only [result, adjustCoordinates, selectAnchors, GraphRecipe, path, ScheduledPreparedChain.endpoint,
    ScheduledPreparedChain.path, ScheduledPreparedPosition.allSteps_append]
  exact ⟨⟨prior, True.intro⟩, True.intro⟩

theorem uncut (prior : E.NoCut) : C.result.NoCut := by
  simp only [result, adjustCoordinates, selectAnchors, NoCut, path, ScheduledPreparedChain.endpoint,
    ScheduledPreparedChain.path, ScheduledPreparedPosition.allSteps_append]
  exact ⟨⟨prior, True.intro⟩, True.intro⟩

theorem room (prior : E.NoCut) (ρ : ℕ → ℝ) :
    RoomIn C.result.anchors.point ρ 0 (frozenSlice E.oldFree C.result.anchors.point)
      E.field.core.realDomain := (C.uncut prior).room ρ

theorem through (hits : ∀ a, E.chain.rootMap.map (E.anchors.point (C.index a) + C.offset a) =
    A.point (E.chain.index (C.index a))) : C.result.chain.Through := by
  intro a
  rw [C.point]
  exact hits a

end Correction

/-- Select the corrected inputs once the inverse has supplied a
vanishing displacement and eventual exact hits. The same selection
keeps any prescribed eventual bounds on the corrections and records.
Source: `05-elimination.tex:184–232,387–400`. -/
theorem NoCut.corrected_hits (uncut : E.NoCut) {t : ℕ → ℕ} (ht : StrictMono t)
    (u : ℕ → Space (E.n + E.k)) (small : Tendsto u atTop (𝓝 0))
    (fixed : ∀ a i, u a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (hits : ∀ᶠ a in atTop, E.chain.rootMap.map (E.anchors.point (t a) + u a) =
      A.point (E.chain.index (t a))) {ok : ℕ → Prop} (late : ∀ᶠ a in atTop, ok a) :
    ∃ (s : ℕ → ℕ) (C : E.Correction), StrictMono s ∧ C.index = t ∘ s ∧ C.offset = u ∘ s ∧
      (∀ a, ok (s a)) ∧ C.result.chain.Through := by
  obtain ⟨s, hs, chosen, regime⟩ := uncut.corrected_regime ht u small fixed (hits.and late)
  let C : E.Correction := ⟨t ∘ s, ht.comp hs, u ∘ s, small.comp hs.tendsto_atTop,
    fun a => fixed (s a), regime⟩
  exact ⟨s, C, hs, rfl, rfl, fun a => (chosen a).2, C.through fun a => (chosen a).1⟩

#print axioms Correction.point
#print axioms Correction.graph
#print axioms Correction.room
#print axioms NoCut.corrected_hits

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
