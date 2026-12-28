import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveFiniteExtension
/-! # Exact original-kernel graphs at finite independent argument limits -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def originalKernelCall {a : ℕ} (P : AdmittedPrimitive a) : PrimitiveCall (a + 0) where
  argumentCount := a
  primitive := P
  slot := Fin.castAddEmb 0

theorem originalKernelCall_arguments {a : ℕ} (P : AdmittedPrimitive a) (x : Space a)
    (y : Space 0) : (originalKernelCall P).arguments (Fin.append x y) = x := by
  funext i
  exact Fin.append_left x y i

/-- The original independent primitive itself gives an exact empty-extra
graph rewriting of every old word; no packet source is assumed.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
def originalKernelJetRewriting {a : ℕ} (P : AdmittedPrimitive a)
    (words : Finset (List (Fin a))) : KernelJetRewriting P.kernel words where
  extra := 0
  graph := terminalExplicitGraph P.kernel.domain P.kernel.domain_open Fin.elim0
    (fun _ _ i => Fin.elim0 i)
  old_domain := fun _ hx => hx
  callCount := 1
  call := fun _ => originalKernelCall P
  expression := fun word _ => .primitive 0 word
  graph_expression := Fin.elim0
  graph_regular := fun _ _ i => Fin.elim0 i
  graph_identity := fun _ _ i => Fin.elim0 i
  calls_admitted := by
    intro x hx j
    change (originalKernelCall P).arguments (Fin.append x _) ∈ P.kernel.domain
    rwa [originalKernelCall_arguments]
  regular := by
    intro x hx word hw
    change (originalKernelCall P).arguments (Fin.append x _) ∈ P.kernel.domain
    rwa [originalKernelCall_arguments]
  identity := by
    intro x hx word hw
    change independentJet word P.kernel.transfer x =
      independentJet word P.kernel.transfer ((originalKernelCall P).arguments (Fin.append x _))
    rw [originalKernelCall_arguments]

/-- The actual old-independent transfer extension produces a bounded
corner on the SAME original primitive and its exact old-word rewriting.
Source: 10-terminal.tex:973–1029; 11-counting.tex:772–789. -/
theorem original_kernel_bounded_corner {a : ℕ} (P : AdmittedPrimitive a)
    (words : Finset (List (Fin a))) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ P.kernel.domain)
    (limit : Space a) (converges : Tendsto sequence atTop (𝓝 limit)) :
    Nonempty (BoundedKernelCorner (originalKernelJetRewriting P words)
      (fun n => Fin.append (sequence n) ((originalKernelJetRewriting P words).graph.branch (sequence n)))) := by
  obtain ⟨U, f, hU, hpU, hf, hid⟩ := primitive_finite_corner_extension P sequence admitted limit converges
  let fs : Fin 0 → CallFreeTerminalExpression a := Fin.elim0
  let lift : Space a → Space (a + 0) := fun x => Fin.append x (terminalExplicitBranch fs x)
  have hlift : Continuous lift := by
    apply continuous_pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => Fin.elim0 j) i
    simpa only [lift, Fin.append_left] using (continuous_apply j : Continuous (fun x : Space a => x j))
  refine ⟨{ limit := lift limit
            converges := (hlift.tendsto limit).comp converges
            graph_analytic := ?_
            primitive_extension := ?_ }⟩
  · apply AnalyticAt.pi
    intro i
    exact Fin.elim0 i
  · intro j
    refine ⟨U, f, hU, ?_, hf, ?_⟩
    · change (originalKernelCall P).arguments (Fin.append limit _) ∈ U
      rwa [originalKernelCall_arguments]
    · exact hid

end Hilbert16.RawPackets
