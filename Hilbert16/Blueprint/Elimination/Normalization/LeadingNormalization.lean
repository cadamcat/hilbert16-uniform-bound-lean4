import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport

/-!
# `LeadingNormalization`

One declaration of `Hilbert16.Blueprint.Elimination.Normalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The leading monomial is removed from the actual field and both formal
arrays on a genuine ordinary neighborhood. Differentiated convergence is to a
nonzero germ, not necessarily to a nonzero value at the limiting hit.
Source: `05-elimination.tex:687–708`. -/
structure LeadingNormalization (P : RealPacketField Tag F n b) where
  exponent : Retest.FlagExponent m
  nonnegative : 0 ≤ exponent
  first : ∀ sign μ, μ < exponent → (P.core.tree.array sign).coeff μ = 0
  normalized : RealPacketField Tag F n b
  positive : normalized.Positive
  flag : SamePacketFlag P normalized
  factorization : ∀ x ∈ normalized.core.realDomain,
    P.value x = P.monomial exponent x * normalized.value x
  unit : Bool → HahnSeries (Retest.FlagExponent m) (ComplexOrdinaryGerm b)
  unit_positive : ∀ sign μ, μ < 0 → (unit sign).coeff μ = 0
  unit_constant : ∀ sign, (unit sign).coeff 0 = 1
  formal : ∀ sign, (normalized.core.tree.array sign).toHahnSeries =
    (HahnSeries.single (-exponent) 1 * (P.core.tree.array sign).toHahnSeries) * unit sign
  ordinaryLimit : OrdinaryPacketLimit normalized
  nonzero_germ : realCoefficientGerm ordinaryLimit.value ordinaryLimit.analytic_at ≠ 0
  coefficient_germ : ∀ sign, (P.core.tree.array sign).coeff exponent =
    realCoefficientGerm ordinaryLimit.value ordinaryLimit.analytic_at
