import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedClockConeLimits
/-! # Actual divergent auxiliary coordinates at unbalanced mixed corners -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

/-- One actual positive auxiliary coordinate with its original independent
regular graph, on a single tail of the original admitted sequence. -/
structure MixedUnbalancedAuxiliary (sequence : ℕ → Space a) (swapped : Bool) where
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  admitted : ∀ n, sequence (subsequence n) ∈ K.domain
  ordered : ∀ n, if swapped then
      (C.layout (sequence (subsequence n))).2.1 < (C.layout (sequence (subsequence n))).1
    else (C.layout (sequence (subsequence n))).1 < (C.layout (sequence (subsequence n))).2.1
  diverges : Tendsto (fun n => (mixedAuxiliaryGraph C swapped).branch (sequence (subsequence n)) 0)
    atTop atTop

/-- A divergent oriented ratio chooses its actual regular auxiliary
graph and one ordered tail without any additional graph premise.
Source: 08-mixed.tex:41–65; 11-counting.tex:742–750. -/
theorem mixed_unbalanced_auxiliary_exists (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain) (swapped : Bool)
    (large : Tendsto (fun n => (mixedAuxiliaryExpression C swapped).eval (sequence n)) atTop atTop) :
    Nonempty (MixedUnbalancedAuxiliary C sequence swapped) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (large.eventually_gt_atTop 1)
  refine ⟨⟨(fun n => n+N),(fun _ _ h => Nat.add_lt_add_right h N),
    (fun n => admitted (n+N)),?_,large.comp (tendsto_add_atTop_nat N)⟩⟩
  intro n
  have hn := hN (n+N) (by omega)
  rw [mixedAuxiliaryExpression_eval] at hn
  have hp := (C.admitted _).mp (admitted (n+N))
  cases swapped
  · exact (one_lt_div hp.1).mp hn
  · exact (one_lt_div hp.2.1).mp hn

variable {C}

def MixedUnbalancedAuxiliary.anchors {sequence : ℕ → Space a} {swapped : Bool}
    (Q : MixedUnbalancedAuxiliary C sequence swapped) : ℕ → Space (a+1) :=
  fun n => Fin.append (sequence (Q.subsequence n))
    ((mixedAuxiliaryGraph C swapped).branch (sequence (Q.subsequence n)))

/-- The new coordinate is literally max(L,W)/min(L,W) at every selected
anchor and its graph retains the actual old admitted arguments.
Source: 08-mixed.tex:41–65; 11-counting.tex:742–750. -/
theorem MixedUnbalancedAuxiliary.actual {sequence : ℕ → Space a} {swapped : Bool}
    (Q : MixedUnbalancedAuxiliary C sequence swapped) (n : ℕ) :
    firstBlockCLM a 1 (Q.anchors n) = sequence (Q.subsequence n) ∧
    Q.anchors n ((0 : Fin 1).natAdd a) =
      max (C.layout (sequence (Q.subsequence n))).1 (C.layout (sequence (Q.subsequence n))).2.1 /
        min (C.layout (sequence (Q.subsequence n))).1 (C.layout (sequence (Q.subsequence n))).2.1 ∧
    Q.anchors n ∈ (mixedAuxiliaryGraph C swapped).ambient ∧
    (mixedAuxiliaryGraph C swapped).equation (Q.anchors n) = 0 := by
  refine ⟨?_,?_,(mixedAuxiliaryGraph C swapped).tied _ (Q.admitted n)⟩
  · ext j
    exact Fin.append_left _ _ j
  · change Fin.append _ _ ((0 : Fin 1).natAdd a) = _
    rw [Fin.append_right]
    exact mixedAuxiliaryGraph_max_min C swapped _ (Q.ordered n)

theorem MixedUnbalancedAuxiliary.coordinate_diverges {sequence : ℕ → Space a} {swapped : Bool}
    (Q : MixedUnbalancedAuxiliary C sequence swapped) :
    Tendsto (fun n => Q.anchors n ((0 : Fin 1).natAdd a)) atTop atTop := by
  simpa only [MixedUnbalancedAuxiliary.anchors,Fin.append_right] using Q.diverges

/-- Every further subsequence retains the same regular graph, actual
auxiliary coordinate and divergence. Its clock ratio is never substituted
for an independent coefficient copy.
Source: 11-counting.tex:724–750,838–871. -/
def MixedUnbalancedAuxiliary.reindex {sequence : ℕ → Space a} {swapped : Bool}
    (Q : MixedUnbalancedAuxiliary C sequence swapped) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    MixedUnbalancedAuxiliary C sequence swapped where
  subsequence := Q.subsequence ∘ σ
  strictMono := Q.strictMono.comp hσ
  admitted := fun n => Q.admitted (σ n)
  ordered := fun n => Q.ordered (σ n)
  diverges := Q.diverges.comp hσ.tendsto_atTop

end Hilbert16.RawPackets
