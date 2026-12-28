import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# The weighted bands of the additive prefix values

The prefix value of a label after the outer leading node `i` (`additivePrefixValue`) is a
weighted bin series on some bands and a holomorphic expression on the others. With
`s = σ(i)`, and for a primary inner clock with leading node `l`, `σ(l)` and
`r = σ(f_i − f_l)`:

* ordinary inner clock: outer anchor bins on the bands `j ≤ s`;
* primary inner clock: outer anchor bins on `j ≤ min (l, r)`, outer and inner bins on
  `l < j ≤ s`, inner bins on `l < j`, `s < j ≤ σ(l)`.

On every other band the prefix value has no bin weights (bounded formal terms, infinite-anchor
jets, or the formal inner series): a holomorphic function on the chart.
Source: `06-additive.tex:1279–1434` (retirement order), `07-regular.tex:459–526`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The bands on which the prefix value `additivePrefixValue` carries bin weights of the outer
or inner anchor (the case split of `additivePrefixValue`, `PrefixShifts.lean`).
Source: `06-additive.tex:1279–1434`. -/
def additiveWeightedBand (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    (j : ℕ) : Prop :=
  match G.clockExpression 0 with
  | .ordinary _ => j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))
  | .primary r0 =>
      j ≤ min (primaryLead (G.primary r0)).val
          (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
            F.coefficient (primaryLead (G.primary r0)))) ∨
        ((primaryLead (G.primary r0)).val < j ∧
          j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) ∨
        ((primaryLead (G.primary r0)).val < j ∧
          flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j ∧
          j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))))

end Hilbert16.AdditiveA
