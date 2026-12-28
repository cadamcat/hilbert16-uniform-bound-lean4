import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.RetestCurrentAnalyticSeries
import Hilbert16.CleanRoom.Tools.RetestFormulaPolynomial
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained ordinary coordinate as a calculated formula -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

/-- The selected ordinary coordinate is the same coordinate after
pullback, and all its nonzero exponents vanish. -/
theorem ordinary_formula_series (j : Fin E.n)
    {Q : PacketCore E.Tag E.F E.n E.b} {R : PacketCore D.Tag D.F D.n D.b}
    (old : RootExpression.ordinary (fun t => t j) (fun z => z j)
      ((ContinuousLinearMap.proj j : Space E.n →L[ℝ] ℝ).analyticAt E.b) Q)
    (new : RootExpression.ordinary (fun t => t (p.ordinary j)) (fun z => z (p.ordinary j))
      ((ContinuousLinearMap.proj (p.ordinary j) : Space D.n →L[ℝ] ℝ).analyticAt D.b) R) :
    ∀ sign, (R.tree.array sign).toHahnSeries = p.reindexSeries (Q.tree.array sign).toHahnSeries := by
  intro sign
  apply HahnSeries.ext
  funext ν
  by_cases kept : ν ∈ range (raiseExponent p.node)
  · obtain ⟨μ,rfl⟩ := kept
    rw [p.reindexSeries_retained]
    by_cases zero : μ = 0
    · subst μ
      rw [show raiseExponent p.node 0 = 0 from (raiseExponentAdd p.node).map_zero]
      change (R.tree.array sign).coeff 0 = p.coefficientPullback ((Q.tree.array sign).coeff 0)
      rw [new.2.1,old.2.1]
      apply Subtype.ext
      rw [p.coefficientPullback_val]
      let g : Germ (𝓝 E.b) ℂ := (fun t : Space E.n => (t j : ℂ))
      change ((fun t : Space D.n => (t (p.ordinary j) : ℂ)) : Germ (𝓝 D.b) ℂ) =
        ((Quotient.out g ∘ coordinateSelector (𝕜 := ℝ) p.ordinary : Space D.n → ℂ) : Germ (𝓝 D.b) ℂ)
      have center : coordinateSelector (𝕜 := ℝ) p.ordinary D.b = E.b := funext p.base
      have tend : Tendsto (coordinateSelector (𝕜 := ℝ) p.ordinary) (𝓝 D.b) (𝓝 E.b) := by
        have lim := (coordinateSelector (𝕜 := ℝ) p.ordinary).continuous.continuousAt (x := D.b) |>.tendsto
        rwa [center] at lim
      apply Germ.coe_eq.mpr
      filter_upwards [tend.eventually (Germ.coe_eq.mp (Quotient.out_eq g))] with x hx
      exact hx.symm
    · have nonzero : raiseExponent p.node μ ≠ 0 := by
        intro eq
        apply zero
        exact (raiseExponent_strictMono p.node).injective (eq.trans (raiseExponentAdd p.node).map_zero.symm)
      change (R.tree.array sign).coeff (raiseExponent p.node μ) = p.coefficientPullback ((Q.tree.array sign).coeff μ)
      rw [new.2.2 sign _ nonzero,old.2.2 sign _ zero,map_zero]
  · rw [p.reindexSeries_new _ kept]
    exact new.2.2 sign ν (fun eq => kept ⟨0,(raiseExponentAdd p.node).map_zero.trans eq.symm⟩)

#print axioms ordinary_formula_series

end Hilbert16.CleanRoom.Retention
