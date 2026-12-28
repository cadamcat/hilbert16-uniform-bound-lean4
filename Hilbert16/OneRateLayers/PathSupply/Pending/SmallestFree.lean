import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

/- Proof sketch. `l := pathSmallestFree P`; `F.freeNode l = P.smallestNode`
(`freeNode_pathSmallestFree`), so `(F.freeNode l).val + 1 = m` (`P.smallest_last`). In
`X.rules q l` (FreeNodeRule, Blueprint/FlagCalculus/Paths.lean:34) the first case gives
`(X.path q).freeLog z l = exp z` on `(X.path q).domain`; rewrite with `hdom`, `hfree`. The second
case has `next` with `(F.freeNode next).val = m`, the third `(chain 0).val = m`: both contradict
`Fin.isLt`. -/
/-- On a path with the free logarithms and domain of an explicit path, the free logarithm of
the smallest node is the exponential. -/
theorem explicit_smallestFree {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
    (X : ExplicitFlagPaths A B) (q : ℕ) (P : FreePath F) (hdom : P.domain = (X.path q).domain)
    (hfree : P.freeLog = (X.path q).freeLog) :
    ∀ z ∈ P.domain, P.freeLog z (pathSmallestFree P) = Complex.exp z := by
  let l := pathSmallestFree P
  have hl : (F.freeNode l).val + 1 = m := by
    change (F.freeNode (pathSmallestFree P)).val + 1 = m
    rw [freeNode_pathSmallestFree P]
    exact P.smallest_last
  rcases X.rules q l with hfirst | ⟨next, hnext, _⟩ | ⟨length, chain, terminal, _, hzero, _⟩
  · intro z hz
    have hz' : z ∈ (X.path q).domain := by simpa [hdom] using hz
    calc
      P.freeLog z l = (X.path q).freeLog z l := by
        exact congrFun (congrFun hfree z) l
      _ = Complex.exp z := (hfirst.2 z hz').1
  · have hlt := (F.freeNode next).isLt
    omega
  · have hlt := (chain 0).isLt
    omega

end Hilbert16.OneRateLayers.PathSupply
