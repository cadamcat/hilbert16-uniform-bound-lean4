import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayReadout
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySpan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixJetBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorAlignment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorExecution
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLeaves
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLineAfter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Full forward bounds at the output of the chronological replay -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {w : Fin (D.d + 1)}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {v : Fin t → Space (D.n + D.k) → ℝ}

variable {U E : ScheduledPreparedEndpoint source} {used : ∀ l : ℕ, Set (Space l)}

variable {L : ScheduledTaylorLeaves U D ν (used U.m)}
  {axis : Fin D.n} {extra : ℕ} [Finite ↥(used U.m)]

namespace ScheduledTaylorExecution

variable {A₀ : ScheduledTaylorLine L axis extra}
  {old : Space (E.n+E.k) → Space (U.n+U.k)} {s : ℕ → ℕ} {requested : ℕ}
  (X : ScheduledTaylorExecution (used := used) (E := E) A₀ w r old s requested)

private theorem after_position {V W Y : ScheduledPreparedEndpoint source}
    (good : W.NoCut) (f : Space (W.n+W.k) → Space (V.n+V.k)) (u : ℕ → ℕ) (hu : StrictMono u)
    (keep : ∀ p ∈ V.path, (⟨p.before, p.instruction, p.input ∘ f,
      p.index ∘ u, p.strict.comp hu⟩ : ScheduledPreparedPosition source (W.n+W.k)) ∈ W.path)
    (g : Space (V.n+V.k) → Space (Y.n+Y.k)) (clock : ℕ → ℕ) (strict : StrictMono clock)
    (pos : ∃ i, (⟨Y, i, g, clock, strict⟩ : ScheduledPreparedPosition source (V.n+V.k)) ∈ V.path)
    (order : ℕ) : W.ForwardJets (g ∘ f) order := by
  obtain ⟨i, h⟩ := pos
  exact W.chain.position_forward_jets good order
    ⟨Y, i, g ∘ f, clock ∘ u, strict.comp hu⟩ (keep ⟨Y, i, g, clock, strict⟩ h)

private theorem forward_after {W : ScheduledPreparedEndpoint source}
    (S : ScheduledBatch D.chain v)
    (G : ScheduledRatioGraph S.history.endpoint (S.kept w) ν r)
    (good : W.NoCut) (f : Space (W.n+W.k) → Space (G.result.n+G.result.k))
    (u : ℕ → ℕ) (hu : StrictMono u)
    (keep : ∀ p ∈ G.result.path, (⟨p.before, p.instruction, p.input ∘ f,
      p.index ∘ u, p.strict.comp hu⟩ : ScheduledPreparedPosition source (W.n+W.k)) ∈ W.path)
    (order : ℕ) : W.ForwardJets ((S.composite G).map ∘ f) order := by
  rw [S.composite_map]
  exact after_position (V := G.result) (Y := S.history.endpoint) good f u hu keep
    G.chart.map G.chart.subsequence G.chart.strictMono G.position order

/-- The transverse solve and the later substitutions form one
of the actual suffixes in the completed calculation. Its positive
derivatives of each fixed order are bounded throughout an ordinary
neighborhood, with only the original free positions frozen.
Source: `05-elimination.tex:264–281,319–337,383–400`. -/
theorem forward (order : ℕ) : X.result.ForwardJets X.complete.map order :=
  forward_after (D := D) (W := X.result) (w := w) X.batch X.graph X.final.uncut
    X.span.pull.map X.span.clock X.span.strict X.span.prior order

#print axioms forward

end ScheduledTaylorExecution
end Hilbert16.CleanRoom.Route
