import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedRegime
/-! # Exact hits on the corrected scheduled history -/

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

end Correction

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
