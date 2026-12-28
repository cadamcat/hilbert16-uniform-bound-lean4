import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ClockBranch
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ClockExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ClockJacobian
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # A regular scalar graph for multiplicative subdivisions

The original full open cut domain supplies a single branch of all eight
scalar equations. Independent physical guards retain its uniqueness.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def largeInnerClockAmbient (c T : ℝ) : Set (Space (a + 8)) :=
  (firstBlockCLM a 8 ⁻¹' fivePieceClockDomain C c T) ∩
    ⋂ j : Fin 4, {z | (C.layout (firstBlockCLM a 8 z)).1 <
      Real.exp (z ((![4, 5, 6, 7] j : Fin 8).natAdd a))}

theorem largeInnerClockAmbient_open (c T : ℝ) : IsOpen (largeInnerClockAmbient C c T) := by
  have hq : Continuous (fun z : Space (a + 8) => (C.layout (firstBlockCLM a 8 z)).1) :=
    continuous_fst.comp (C.layout.continuous.comp (firstBlockCLM a 8).continuous)
  exact ((fivePieceClockDomain_open C c T).preimage (firstBlockCLM a 8).continuous).inter
    (isOpen_iInter_of_finite fun j => isOpen_lt hq
      (Real.continuous_exp.comp (continuous_apply _)))

theorem largeInnerClockAmbient_append (c T : ℝ) (x : Space a) (y : Space 8) :
    Fin.append x y ∈ largeInnerClockAmbient C c T ↔
      x ∈ fivePieceClockDomain C c T ∧
        ∀ j : Fin 4, (C.layout x).1 < Real.exp (y (![4, 5, 6, 7] j)) := by
  simp [largeInnerClockAmbient, firstBlockCLM]

theorem largeInnerClockFullEquation_append (c T : ℝ) (x : Space a) (y : Space 8) :
    largeInnerClockFullEquation C c T (Fin.append x y) =
      largeInnerClockEquation (C.layout x).1 (C.layout x).2.1
        ((C.layout x).2.2.1 * (C.layout x).1) T (largeInnerClockCuts C c x) y := by
  simp [largeInnerClockFullEquation, firstBlockCLM, lastBlockCLM]

/-- The same open old domain has a finite regular scalar graph, without
imposing any source-state equation or suppressing independent inputs. -/
def largeInnerClockGraph (c T : ℝ) (hT : 0 < T) : RegularGraph a 8 where
  base := fivePieceClockDomain C c T
  base_open := fivePieceClockDomain_open C c T
  branch := largeInnerClockBranch C c T
  branch_analytic := largeInnerClockBranch_analytic C c T hT
  equation := largeInnerClockFullEquation C c T
  ambient := largeInnerClockAmbient C c T
  ambient_open := largeInnerClockAmbient_open C c T
  equation_analytic := (largeInnerClockFullEquation_analytic C c T).mono (subset_univ _)
  tied := by
    intro x hx
    refine ⟨(largeInnerClockAmbient_append C c T x _).mpr ⟨hx, ?_⟩, ?_⟩
    · intro j
      have hu := largeInnerClockActions_positive C hT hx j
      have hp := action_point_positive C hx.1 hu.le
      have he : largeInnerClockBranch C c T x (![4, 5, 6, 7] j) =
          Real.log (additiveBActionPoint C x (largeInnerClockActions C c T x j)) := by
        fin_cases j <;> rfl
      rw [he, Real.exp_log hp]
      exact largeInnerActionPoint_strict C hx.1 hu
    · rw [largeInnerClockFullEquation_append]
      exact largeInnerClockBranch_tied C c T hT hx
  regular := by
    intro x hx
    have he : (fun y => largeInnerClockFullEquation C c T (Fin.append x y)) =
        largeInnerClockEquation (C.layout x).1 (C.layout x).2.1
          ((C.layout x).2.2.1 * (C.layout x).1) T (largeInnerClockCuts C c x) :=
      funext (largeInnerClockFullEquation_append C c T x)
    rw [he]
    exact largeInnerClockBranch_regular C c T hT hx
  unique := by
    intro x hx y hy hz
    apply largeInnerClockBranch_unique C c T hT hx y ((largeInnerClockAmbient_append C c T x y).mp hy).2
    rwa [largeInnerClockFullEquation_append] at hz

theorem largeInnerClockGraph_finite_equations (c T : ℝ) (hT : 0 < T)
    (z : Space (a + 8)) (j : Fin 8) :
    (largeInnerClockExpressions C c T j).RegularAt z ∧
      (largeInnerClockExpressions C c T j).eval z = (largeInnerClockGraph C c T hT).equation z j :=
  ⟨largeInnerClockExpressions_regular C c T z j, largeInnerClockExpressions_eval C c T z j⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
