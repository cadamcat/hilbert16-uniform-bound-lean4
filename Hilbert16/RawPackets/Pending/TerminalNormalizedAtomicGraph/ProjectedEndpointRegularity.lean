import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointArgumentComponents
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointTerminalJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ProjectedEndpointExpressions
/-! # Independent regularity of projected endpoint arguments -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a D calls : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  (P : Fin calls → PrimitiveCall D) (ι : Fin (a + (3 + 2)) ↪ Fin D)
  (A : ℝ) (hA : 1 < A) (right : Bool) {z : Space D}

theorem additiveAProjectedEndpointClock_regular
    (hz : (fun j => z (ι j)) ∈ (additiveAExtendedEndpointGraph C A hA).ambient) :
    (additiveAProjectedEndpointClock C P ι A right).RegularAt z :=
  (liftCallFreeTerminal_regular _ _ _ _).mpr
    (additiveAExtendedEndpointClockExpression_regular C Fin.elim0 A hA right hz)

theorem additiveAProjectedEndpointParameters_regular
    (hz : (fun j => z (ι j)) ∈ (additiveAExtendedEndpointGraph C A hA).ambient) :
    ∀ j, (additiveAProjectedEndpointParameters C P ι A right j).RegularAt z :=
  fun j => (liftCallFreeTerminal_regular _ _ _ _).mpr
    (additiveAExtendedEndpointParameterExpressions_regular C Fin.elim0 A hA right j hz)

theorem additiveAProjectedEndpointSlow_regular
    (hz : (fun j => z (ι j)) ∈ (additiveAExtendedEndpointGraph C A hA).ambient) :
    ∀ j, (additiveAProjectedEndpointSlow C P ι A right j).RegularAt z :=
  fun j => (liftCallFreeTerminal_regular _ _ _ _).mpr
    (additiveAExtendedEndpointSlowExpressions_regular C Fin.elim0 A hA right hz j)

theorem additiveAProjectedEndpointFinite_regular (v : TerminalExpression P)
    (hz : (fun j => z (ι j)) ∈ (additiveAExtendedEndpointGraph C A hA).ambient) (hv : v.RegularAt z) :
    ∀ j, (additiveAProjectedEndpointFinite C P ι A right v j).RegularAt z := by
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact hv
  · exact additiveAProjectedEndpointParameters_regular C P ι A hA right hz k

theorem additiveAProjectedEndpointFast_regular (v : TerminalExpression P)
    (hz : (fun j => z (ι j)) ∈ (additiveAExtendedEndpointGraph C A hA).ambient) (hv : v.RegularAt z)
    (hT : (additiveAProjectedEndpointClock C P ι A right).eval z ≠ 0) :
    ∀ j, (additiveAProjectedEndpointFast C P ι A right v j).RegularAt z := by
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simpa only [additiveAProjectedEndpointFast, Fin.snoc_last] using hv
  · simp only [additiveAProjectedEndpointFast, Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun k => ?_) k
    · exact ⟨additiveAProjectedEndpointClock_regular C P ι A hA right hz, hT⟩
    · exact additiveAProjectedEndpointSlow_regular C P ι A hA right hz k

/-- All residual arguments are regular on the independent old domain
where the actual clock divisor is nonzero and the SAME fast operation
is admitted. No physical state equation is used for this regularity.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
theorem additiveAProjectedEndpointResidual_regular (D₀ : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (v : TerminalExpression P)
    (hz : (fun j => z (ι j)) ∈ (additiveAExtendedEndpointGraph C A hA).ambient) (hv : v.RegularAt z)
    (hT : (additiveAProjectedEndpointClock C P ι A right).eval z ≠ 0)
    (hop : (fun j => (additiveAProjectedEndpointFast C P ι A right v j).eval z) ∈ Metric.ball op.center op.radius) :
    ∀ j, (additiveAProjectedEndpointResidual C P ι A right D₀ op v j).RegularAt z := by
  intro j
  refine Fin.lastCases (n := (S.ordinaryDimension + S.slow.count + 2 + 1) + 1) ?_ (fun k => ?_) j
  · simp only [additiveAProjectedEndpointResidual, Fin.snoc_last]
    exact ⟨additiveAProjectedEndpointFast_regular C P ι A hA right v hz hv hT, hop⟩
  · simp only [additiveAProjectedEndpointResidual, Fin.snoc_castSucc]
    refine Fin.cases (n := S.ordinaryDimension + S.slow.count + 2 + 1) ?_ (fun k => ?_) k
    · exact ⟨additiveAProjectedEndpointClock_regular C P ι A hA right hz, trivial⟩
    · simp only [Fin.cons_succ]
      refine Fin.addCases (m := S.ordinaryDimension + S.slow.count + 2) (n := 1) (fun k => ?_) (fun k => ?_) k
      · simp only [Fin.append_left]
        exact additiveAProjectedEndpointSlow_regular C P ι A hA right hz k
      · simp only [Fin.append_right]
        exact ⟨trivial, additiveAProjectedEndpointClock_regular C P ι A hA right hz, hT⟩

end Hilbert16.RawPackets
