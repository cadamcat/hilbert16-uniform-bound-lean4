import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliarySequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBothLargeRatioData
/-! # Compatible selection of the actual mixed auxiliary graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}

def MixedAuxiliarySelectedRegime (sequence : ℕ → Space a) (swapped : Bool) : Prop :=
  (∃ r : ℝ, 0 < r ∧ Tendsto
    (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 r)) ∨
  ((Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 0) ∨
      Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop atTop) ∧
    (∀ n, (mixedAuxiliaryGraph C swapped).branch (sequence n) 0 =
      max (C.layout (sequence n)).1 (C.layout (sequence n)).2.1 /
        min (C.layout (sequence n)).1 (C.layout (sequence n)).2.1) ∧
    Tendsto (fun n => (mixedAuxiliaryGraph C swapped).branch (sequence n) 0) atTop atTop)

structure MixedAuxiliaryRegimeSelection (C : MixedCertificate K S) (sequence : ℕ → Space a) where
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  swapped : Bool
  admitted : ∀ n, sequence (subsequence n) ∈ K.domain
  regime : MixedAuxiliarySelectedRegime (C := C) (sequence ∘ subsequence) swapped

/-- Selection first fixes one actual regular auxiliary graph. Positive
finite ratios need no ordering; unbalanced ratios retain their literal
max/min coordinate and its divergence. Source: 11-counting.tex:724–750. -/
theorem mixed_auxiliary_regime_selection (C : MixedCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain) (data : MixedBothLargeRatioData C sequence) :
    Nonempty (MixedAuxiliaryRegimeSelection C sequence) := by
  rcases data.2.2 with ⟨r,hr,ratio,_⟩ | ⟨ratio,_,⟨Q⟩⟩ | ⟨ratio,_,⟨Q⟩⟩
  · exact ⟨⟨id,strictMono_id,false,admitted,Or.inl ⟨r,hr,ratio⟩⟩⟩
  · refine ⟨⟨Q.subsequence,Q.strictMono,true,Q.admitted,Or.inr
      ⟨Or.inl (ratio.comp Q.strictMono.tendsto_atTop),?_,Q.diverges⟩⟩⟩
    exact fun n => mixedAuxiliaryGraph_max_min C true _ (Q.ordered n)
  · refine ⟨⟨Q.subsequence,Q.strictMono,false,Q.admitted,Or.inr
      ⟨Or.inr (ratio.comp Q.strictMono.tendsto_atTop),?_,Q.diverges⟩⟩⟩
    exact fun n => mixedAuxiliaryGraph_max_min C false _ (Q.ordered n)

/-- A subsequent ordinary-limit selection keeps the same auxiliary
graph, its exact coordinate identity, and divergence when unbalanced.
Source: 11-counting.tex:724–778,838–871. -/
def MixedAuxiliaryRegimeSelection.reindex {sequence : ℕ → Space a}
    (Q : MixedAuxiliaryRegimeSelection C sequence) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    MixedAuxiliaryRegimeSelection C sequence where
  subsequence := Q.subsequence ∘ σ
  strictMono := Q.strictMono.comp hσ
  swapped := Q.swapped
  admitted := fun n => Q.admitted (σ n)
  regime := by
    rcases Q.regime with ⟨r,hr,ratio⟩ | ⟨ratio,actual,large⟩
    · exact Or.inl ⟨r,hr,ratio.comp hσ.tendsto_atTop⟩
    · refine Or.inr ⟨?_,fun n => actual (σ n),large.comp hσ.tendsto_atTop⟩
      exact ratio.imp (fun h => h.comp hσ.tendsto_atTop) (fun h => h.comp hσ.tendsto_atTop)

end Hilbert16.RawPackets
