import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedClockConeLimits
/-! # An actual divergent normalized auxiliary coordinate before ordinary selection -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}

/-- The orientation and positive divisor concern the actual normalized
clocks on the old domain. Source: 11-counting.tex:724–750. -/
structure MixedBoundaryLargeAuxiliary (F : MixedBoundaryLargeSource D limit) where
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  admitted : ∀ n, sequence (F.index (subsequence n)) ∈ K.domain
  ordered : ∀ n, (D.arguments (sequence (F.index (subsequence n)))).2.1 <
    (D.arguments (sequence (F.index (subsequence n)))).1
  diverges : Tendsto (fun n => D.largeAuxiliaryGraph.branch (sequence (F.index (subsequence n))) 0)
    atTop atTop

namespace MixedBoundaryLargeSource

/-- A zero ratio with positive normalized clocks supplies one ordered
tail of the SAME explicit OLD-domain graph. Source: 11-counting.tex:724–750. -/
theorem auxiliary_exists (F : MixedBoundaryLargeSource D limit)
    (admitted : ∀ n, sequence n ∈ K.domain) : Nonempty (MixedBoundaryLargeAuxiliary F) := by
  have hp (n : ℕ) := D.arguments_positive (admitted (F.index n))
  have hi := mixed_zero_ratio_reciprocal _ _ hp F.ratio_limit
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hi.eventually_gt_atTop 1)
  refine ⟨⟨(fun n => n+N),(fun _ _ h => Nat.add_lt_add_right h N),fun n => admitted _,?_,?_⟩⟩
  · intro n
    exact (one_lt_div (hp (n+N)).2).mp (hN (n+N) (by omega))
  · exact (hi.comp (tendsto_add_atTop_nat N)).congr'
      (Eventually.of_forall fun n => (D.largeRatioExpression_eval _).symm)

end MixedBoundaryLargeSource

namespace MixedBoundaryLargeAuxiliary

variable {F : MixedBoundaryLargeSource D limit} (Q : MixedBoundaryLargeAuxiliary F)

def reindex (σ : ℕ → ℕ) (hσ : StrictMono σ) : MixedBoundaryLargeAuxiliary F where
  subsequence := Q.subsequence ∘ σ
  strictMono := Q.strictMono.comp hσ
  admitted := fun n => Q.admitted (σ n)
  ordered := fun n => Q.ordered (σ n)
  diverges := Q.diverges.comp hσ.tendsto_atTop

def anchors (n : ℕ) : Space (a+1) :=
  Fin.append (sequence (F.index (Q.subsequence n)))
    (D.largeAuxiliaryGraph.branch (sequence (F.index (Q.subsequence n))))

/-- The retained coordinate is literally normalized max/min, with its
regular graph tie and positive cleared divisor. Source: 11-counting.tex:724–750. -/
theorem actual (n : ℕ) :
    firstBlockCLM a 1 (Q.anchors n) = sequence (F.index (Q.subsequence n)) ∧
    Q.anchors n ((0 : Fin 1).natAdd a) =
      max (D.arguments (sequence (F.index (Q.subsequence n)))).1
        (D.arguments (sequence (F.index (Q.subsequence n)))).2.1 /
      min (D.arguments (sequence (F.index (Q.subsequence n)))).1
        (D.arguments (sequence (F.index (Q.subsequence n)))).2.1 ∧
    Q.anchors n ∈ D.largeAuxiliaryGraph.ambient ∧ D.largeAuxiliaryGraph.equation (Q.anchors n) = 0 := by
  refine ⟨?_,?_,D.largeAuxiliaryGraph.tied _ (Q.admitted n)⟩
  · ext j; exact Fin.append_left _ _ j
  · rw [anchors,Fin.append_right]
    change D.largeRatioExpression.eval _ = _
    rw [D.largeRatioExpression_eval,max_eq_left (Q.ordered n).le,min_eq_right (Q.ordered n).le]

theorem coordinate_diverges : Tendsto (fun n => Q.anchors n ((0 : Fin 1).natAdd a)) atTop atTop := by
  simpa only [anchors,Fin.append_right] using Q.diverges

end MixedBoundaryLargeAuxiliary
end Hilbert16.RawPackets
