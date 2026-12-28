import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPlan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySpan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayState
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorAlignment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLeaves
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLineAfter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorOperand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorReady
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Replaying the center calculation with the prescribed substitution -/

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

/-- The selected Taylor family, actual transverse equation, and
complete subsequent replay, on the same sequence of samples.
Source: `05-elimination.tex:233–245,254–281,307–337,387–400`. -/
structure ScheduledTaylorExecution (A₀ : ScheduledTaylorLine L axis extra)
    (w : Fin (D.d + 1)) (r : Space D.n → ℝ)
    (old : Space (E.n+E.k) → Space (U.n+U.k)) (s : ℕ → ℕ) (requested : ℕ) where
  budget : ℕ
  length : ℕ
  valueAt : Fin length → Space (D.n+D.k) → ℝ
  index : ScheduledTaylorLeaves.Index U (used U.m) → Fin length
  batch : ScheduledBatch D.chain valueAt
  polynomial : ∀ i, valueAt (index i) = reverseTaylor (Fin.castAdd D.k axis)
    ((L.operand i).depth budget) (value D.slots (L.operand i).base)
  graph : ScheduledRatioGraph batch.history.endpoint (batch.kept w) ν r
  result : ScheduledPreparedEndpoint source
  final : ScheduledReplayPair E result
  ready : final.Ready extra (ScheduledTaylorOperand.profile L.operand) requested (used E.m)
  span : ScheduledReplaySpan ((A₀.alignment batch graph).pair index) final extra
    (ScheduledTaylorOperand.profile L.operand) budget requested old (s ∘ (batch.composite graph).subsequence)

namespace ScheduledTaylorLine

/-- Choose the orders first, calculate the ambient derivatives,
impose the calibrated equation and execute the rest of the fixed
history. Both thickness and promotion have this order of choices.
Source: `05-elimination.tex:233–245,254–281,307–337,387–400`. -/
theorem execute (A₀ : ScheduledTaylorLine L axis extra)
    (laws : ScheduledPreparedRouteLaws source) (recipe : D.GraphRecipe)
    (transverse : ScheduledTransverse D w) (form : ScheduledRatio r) (center : D.b axis = 0)
    (coordinate : ∀ x ∈ D.field.core.realDomain, (D.slots w).value x = x (Fin.castAdd D.k axis))
    (calibrated : ∀ a, (D.slots w).value (D.anchors.point a) =
      r (packetOrdinaryInput (D.anchors.point a)) * D.field.monomial ν (D.anchors.point a))
    {old : Space (E.n+E.k) → Space (U.n+U.k)} {index s : ℕ → ℕ}
    (replay : ScheduledCanReplay U E old index used) (hs : StrictMono s) (tick : A₀.clock = index ∘ s)
    (requested : ℕ) :
    Nonempty (ScheduledTaylorExecution (used := used) (E := E) A₀ w r old s requested) := by
  let B := ScheduledTaylorOperand.profile L.operand
  obtain ⟨budget, run⟩ := replay B requested
  obtain ⟨length, family, names, ⟨S⟩, polynomial⟩ :=
    ScheduledTaylorOperand.prepare L.operand laws.formation L.safe axis budget
  obtain ⟨G⟩ := S.solve (D := D) laws recipe transverse A₀.positive form calibrated
  let aligned := A₀.alignment S G
  let R := aligned.pair names
  have ready := aligned.ready names laws.formation form center coordinate budget polynomial
  have clock : R.clock = index ∘ (s ∘ (S.composite G).subsequence) :=
    congrArg (· ∘ (S.composite G).subsequence) tick
  obtain ⟨W, J, ⟨final⟩, ⟨span⟩⟩ :=
    run R _ (hs.comp (S.composite G).strictMono) clock ready
  exact ⟨⟨budget, length, family, names, S, polynomial, G, W, J, final, span⟩⟩

#print axioms execute

end ScheduledTaylorLine
end Hilbert16.CleanRoom.Route
