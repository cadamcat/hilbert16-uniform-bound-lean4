import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OrdinaryKernelJets
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Call-free finite reductions from actual ordinary extensions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- An actual independent analytic extension produces a finite reduction
with no primitive calls. The old sequence is restricted by one finite tail,
and the original independent jets are differentiated on the open old domain.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:772–789. -/
theorem ordinary_extension_boundary_reduction {a : ℕ} (K : ScalarKernel a)
    (words : Finset (List (Fin a))) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto sequence atTop (𝓝 limit))
    (U : Set (Space a)) (f : Space a → ℝ) (hU : IsOpen U) (hlimit : limit ∈ U)
    (analytic : AnalyticOnNhd ℝ f U) (identity : EqOn f K.transfer (U ∩ K.domain)) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 0 ∧
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R)) := by
  obtain ⟨op, hcenter, hid⟩ := terminal_extended_kernel_jet_operation K limit U f hU hlimit
    analytic identity []
  let base := Metric.ball op.center op.radius ∩ K.domain
  have hbase : IsOpen base := Metric.isOpen_ball.inter K.domain_open
  let fs : Fin 0 → CallFreeTerminalExpression a := Fin.elim0
  let P : Fin 0 → PrimitiveCall (a + 0) := Fin.elim0
  let e : TerminalExpression P := .analytic a op (fun i => .coordinate (i.castAdd 0))
  have hargs (x : Space a) :
      (fun i => (TerminalExpression.coordinate (P := P) (i.castAdd 0)).eval
        (terminalGraphLift fs x)) = x := by
    funext i
    exact Fin.append_left x (terminalExplicitBranch fs x) i
  have he (x : Space a) (hx : x ∈ base) : e.RegularAt (terminalGraphLift fs x) := by
    change (∀ i : Fin a, True) ∧ _
    refine ⟨fun _ => trivial, ?_⟩
    rw [hargs]
    exact hx.1
  have hid' (x : Space a) (hx : x ∈ base) : K.transfer x = e.eval (terminalGraphLift fs x) := by
    change K.transfer x = op.value _
    rw [hargs]
    exact (hid x hx).symm
  let W := terminalExplicitKernelJetRewriting K words base hbase (fun _ hx => hx.2)
    fs (fun _ _ j => Fin.elim0 j) P (fun _ _ j => Fin.elim0 j) e he hid'
  have htail : ∀ᶠ n in atTop, sequence n ∈ base := by
    have hball := converges.eventually (by rw [← hcenter]; exact Metric.ball_mem_nhds _ op.radius_positive)
    exact hball.mono fun n hn => ⟨hn, admitted n⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let lift : Space a → Space (a + 0) := fun x => Fin.append x (terminalExplicitBranch fs x)
  have hlift : Continuous lift := by
    apply continuous_pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => Fin.elim0 j) i
    simpa only [lift, Fin.append_left] using (continuous_apply j : Continuous (fun x : Space a => x j))
  let R : KernelBoundaryReduction K words sequence := {
    subsequence := fun n => n + N
    strictMono := fun i j hij => Nat.add_lt_add_right hij N
    rewriting := W
    admissible := fun n => hN (n + N) (by omega)
    alternative := Or.inl ⟨{
      limit := lift limit
      converges := (hlift.tendsto limit).comp (converges.comp (tendsto_add_atTop_nat N))
      graph_analytic := by
        apply AnalyticAt.pi
        intro j
        exact Fin.elim0 j
      primitive_extension := fun j => Fin.elim0 j }⟩ }
  exact ⟨R, rfl, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩

end Hilbert16.RawPackets
