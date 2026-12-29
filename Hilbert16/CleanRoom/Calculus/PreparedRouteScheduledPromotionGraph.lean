import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthGraph
/-! # The transverse graph and ordinary unit after a scheduled promotion -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledPromotionReplay

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : ScheduledPreparedEndpoint source} {r : ℕ} {O : OrdinaryFlag E.F r} {w : ℕ → ℝ}
  {R : ScheduledPromotionReplay E O w} {i : Fin (E.d + 1)}

abbrev Calibrated.Solution (U : R.Calibrated) (i : Fin (E.d + 1)) :=
  ScheduledWidthGraph R.result (R.paired.slot i) R.actualExponent (lateralSign R.sign) R.constant U.weights

/-- On the retested graph solve the original transverse equation,
using the strict width calibrated to the same selected samples.
Source: `05-elimination.tex:103–135,233–245,725–729`. -/
theorem Calibrated.solve (U : R.Calibrated) (laws : ScheduledPreparedRouteLaws source)
    (transverse : ScheduledTransverse E i)
    (old : ∀ a, (E.slots i).value (E.anchors.point a) = w a) :
    Nonempty (U.Solution i) :=
  (R.transverse i transverse).solve laws R.graph R.actualExponent R.actualExponent_positive
    (lateralSign R.sign) R.constant U.weights (U.slot i old)

variable {U : R.Calibrated} (G : U.Solution i)

/-- The graph removes the last old ordinary degree. A free residual
lowers the ordinary count, and a bounded one preserves it. -/
theorem Calibrated.Solution.degree :
    (G.result.n + 1 = E.n ∧ G.result.k = E.k + 1) ∨ (G.result.n = E.n ∧ G.result.k = E.k) := by
  have size := G.size
  have count := G.count
  rcases R.degree with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- All the old slots are read at the same old hit, on the full
composite clock including the promotion and both stores. -/
theorem Calibrated.Solution.samples (a : ℕ) (j : Fin (E.d + 1)) :
    (G.result.slots (G.slot (R.paired.slot j))).value (G.result.anchors.point a) =
      (E.slots j).value (E.anchors.point (R.clock (R.selected (G.chart.subsequence a)))) := by
  have hit : G.chart.map (G.result.anchors.point a) = R.result.anchors.point (G.chart.subsequence a) := by
    rw [G.anchors]
    exact G.chart.exact_hit a
  exact (G.reads _ _ (G.result.anchors.admissible a)).trans
    ((congrArg (R.result.slots (R.paired.slot j)).value hit).trans (R.samples.scalar _ j))

/-- The remaining ordinary logarithm is independent of the solved
variable. At a bounded replacement it is a coordinate of the initial
passive block, and at an unbounded replacement its linear part is zero.
Source: `05-elimination.tex:103–118,138–155,725–729`. -/
theorem Calibrated.Solution.ordinary_remainder (transverse : ScheduledTransverse E i) :
    ∃ v : Space G.result.n, ∀ x,
      (∑ j, U.weights j * packetOrdinaryInput (G.chart.map x) j) =
        ∑ j, v j * packetOrdinaryInput x j := by
  rcases U.form with ⟨_, j, unused, single⟩ | ⟨_, zero⟩
  · obtain ⟨_, _, z, hz, _⟩ := transverse
    have le : E.n ≤ R.result.n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding R.paired.ordinary
    have last := R.history.2.1.1 z
    have ne : j.val ≠ (R.paired.ordinary z).val := fun e => unused ⟨z, Fin.ext e.symm⟩
    have size := G.size
    let l : Fin G.result.n := ⟨j.val, by omega⟩
    refine ⟨Pi.single l 1, fun x => ?_⟩
    refine (congrArg (fun u : Space R.result.n =>
      ∑ a, u a * packetOrdinaryInput (G.chart.map x) a) single).trans ?_
    simp [Pi.single_apply, ite_mul]
    exact G.ordinary x l j rfl
  · exact ⟨0, fun x => by simp [zero]⟩

end Hilbert16.CleanRoom.Route.ScheduledPromotionReplay
