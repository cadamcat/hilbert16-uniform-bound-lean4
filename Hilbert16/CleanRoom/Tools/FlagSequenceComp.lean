import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-! # A flag sequence read along a subsequence

A flag sequence read along an index map tending to infinity is a flag sequence:
its scales stay positive, diverge and keep their hierarchy, its backgrounds keep
their limit, and the exact dependencies hold at every index.
Source: `05-elimination.tex:41–48,69–82`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Filter
open scoped Topology

/-- A flag sequence along an index map tending to infinity. -/
def FlagSequence.comp {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F) (σ : ℕ → ℕ)
    (hσ : Tendsto σ atTop atTop) : FlagSequence F where
  scale := A.scale ∘ σ
  positive q i := A.positive (σ q) i
  diverges i := (A.diverges i).comp hσ
  hierarchy i j h := (A.hierarchy i j h).comp hσ
  background := A.background ∘ σ
  backgroundLimit := A.backgroundLimit
  background_converges := A.background_converges.comp hσ
  exact_dependency q i h := A.exact_dependency (σ q) i h

theorem FlagSequence.comp_scale {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F) (σ : ℕ → ℕ)
    (hσ : Tendsto σ atTop atTop) (q : ℕ) : (A.comp σ hσ).scale q = A.scale (σ q) := rfl

#print axioms FlagSequence.comp
#print axioms FlagSequence.comp_scale

end Hilbert16.Blueprint
