import Hilbert16.AdditiveA.Pending.BoundedArgumentsLimit
import Hilbert16.AdditiveA.Pending.InnerClockLimit
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Analyticity of the terminal coefficient compositions
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} {C : AdditiveACertificate K S}

/- Proof sketch. `G.boundedArguments` is analytic at `b` (`G.bounded_analytic b D.ordinary_contains`)
with value in `additiveABoundedClosure C` (`additiveA_boundedArguments_limit`); compose with
`hX.large_analytic` (`AnalyticAt.comp`). For a bounded inner clock compose
`hX.bounded_analytic` at `(v.value b, G.boundedArguments b)` (`additiveA_innerClock_limit`) with the
analytic pair `t ↦ (v.value t, G.boundedArguments t)` (`AnalyticAt.prod`). -/
/-- The coefficient compositions of admissible terminal data are analytic at the limiting
ordinary point of every admitted substitution. -/
theorem additiveA_terminal_analytic {X : AdditiveATerminalData a} (hX : X.Admissible C)
    (G : PrimitiveFlagMap (.additiveA S C) D) (word : List (Fin a)) (sign : Bool) :
    (∀ p : ℕ × (ℤ × ℤ × ℕ × ℕ) × (Fin 7 → ℕ),
      AnalyticAt ℝ (fun t => X.large word sign p.1 p.2.1 p.2.2 (G.boundedArguments t)) b) ∧
    ∀ {v : BoundedOrdinaryInput D.ordinaryDomain}, G.clockExpression 0 = .ordinary v →
      ∀ p : ℕ × (ℤ × ℕ) × (Fin 2 → ℕ),
        AnalyticAt ℝ (fun t => X.bounded word sign p.1 p.2.1 p.2.2 (v.value t) (G.boundedArguments t)) b := by
  constructor
  · intro p
    have harguments : AnalyticAt ℝ G.boundedArguments b :=
      G.bounded_analytic b D.ordinary_contains
    exact (hX.large_analytic word sign p.1 p.2.1 p.2.2
      (G.boundedArguments b) (additiveA_boundedArguments_limit G)).comp harguments
  · intro v hv p
    have harguments : AnalyticAt ℝ G.boundedArguments b :=
      G.bounded_analytic b D.ordinary_contains
    have hvalue : AnalyticAt ℝ v.value b := v.analytic b D.ordinary_contains
    have hpair : AnalyticAt ℝ (fun t => (v.value t, G.boundedArguments t)) b :=
      hvalue.prod harguments
    have hbounded := hX.bounded_analytic word sign p.1 p.2.1 p.2.2
      (v.value b) (additiveA_innerClock_limit G hv) (G.boundedArguments b)
      (additiveA_boundedArguments_limit G)
    simpa only [Function.comp_def] using
      AnalyticAt.comp
        (g := fun z : ℝ × Space a => X.bounded word sign p.1 p.2.1 p.2.2 z.1 z.2)
        (f := fun t : Space n => (v.value t, G.boundedArguments t)) (x := b)
        hbounded hpair

end Hilbert16.AdditiveA
