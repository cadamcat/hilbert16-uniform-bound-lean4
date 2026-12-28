import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ClockAnalytic
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CutLogBranch
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CutLogExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CutLogJacobian
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ProfileGeometry
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # A regular finite graph retaining the original logarithmic cuts

The full old independent domain is restricted by open cut inequalities.
Physical guards select the unique action roots before any call relations.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def cutLogAmbient (k : ℕ) (T : ℝ) : Set (Space (a + 7)) :=
  (firstBlockCLM a 7 ⁻¹' cutDomain C k T) ∩
    ⋂ j : Fin 4, {z | (C.layout (firstBlockCLM a 7 z)).1 <
      Real.exp (z ((![2, 3, 4, 5] j : Fin 7).natAdd a))}

theorem cutLogAmbient_open (k : ℕ) (T : ℝ) : IsOpen (cutLogAmbient C k T) := by
  have hq : Continuous (fun z : Space (a + 7) => (C.layout (firstBlockCLM a 7 z)).1) :=
    continuous_fst.comp (C.layout.continuous.comp (firstBlockCLM a 7).continuous)
  exact ((cutDomain_open C k T).preimage (firstBlockCLM a 7).continuous).inter
    (isOpen_iInter_of_finite fun j => isOpen_lt hq
      (Real.continuous_exp.comp (continuous_apply _)))

theorem cutLogAmbient_append (k : ℕ) (T : ℝ) (x : Space a) (y : Space 7) :
    Fin.append x y ∈ cutLogAmbient C k T ↔
      x ∈ cutDomain C k T ∧ ∀ j : Fin 4, (C.layout x).1 < Real.exp (y (![2, 3, 4, 5] j)) := by
  simp [cutLogAmbient, firstBlockCLM]

theorem cutLogFullEquation_append (k : ℕ) (T : ℝ) (x : Space a) (y : Space 7) :
    cutLogFullEquation C k T (Fin.append x y) =
      cutLogEquation (C.layout x).1 (C.layout x).2.1 ((C.layout x).2.2.1 * (C.layout x).1)
        (cutActions k T (additiveBActionLength C x)) (additiveBActionLength C x / k - T) y := by
  simp [cutLogFullEquation, firstBlockCLM, lastBlockCLM]

/-- Every original cut has one regular logarithmic graph. Its seven
equations are finite terminal expressions throughout the independent
ambient, with no bounded analytic operation applied to an unbounded log. -/
def cutLogGraph (k : ℕ) (T : ℝ) (hT : 0 < T) : RegularGraph a 7 where
  base := cutDomain C k T
  base_open := cutDomain_open C k T
  branch := cutLogBranch C k T
  branch_analytic := cutLogBranch_analytic C k T hT
  equation := cutLogFullEquation C k T
  ambient := cutLogAmbient C k T
  ambient_open := cutLogAmbient_open C k T
  equation_analytic := (cutLogFullEquation_analytic C k T).mono (subset_univ _)
  tied := by
    intro x hx
    refine ⟨(cutLogAmbient_append C k T x _).mpr ⟨hx, ?_⟩, ?_⟩
    · intro j
      have hu := cutActions_positive C hT hx j
      have hw := action_point_positive C hx.1 hu.le
      have hb := (original_action_point_bounds C hx.1 hu.le).1
      have he : cutLogBranch C k T x (![2, 3, 4, 5] j) =
          Real.log (additiveBActionPoint C x (cutActions k T (additiveBActionLength C x) j)) := by
        fin_cases j <;> rfl
      rw [he, Real.exp_log hw]
      linarith only [hb, hu]
    · rw [cutLogFullEquation_append]
      exact cutLogBranch_tied C k T hT hx
  regular := by
    intro x hx
    have he : (fun y => cutLogFullEquation C k T (Fin.append x y)) =
        cutLogEquation (C.layout x).1 (C.layout x).2.1 ((C.layout x).2.2.1 * (C.layout x).1)
          (cutActions k T (additiveBActionLength C x)) (additiveBActionLength C x / k - T) :=
      funext (cutLogFullEquation_append C k T x)
    rw [he]
    exact cutLogBranch_regular C k T hT hx
  unique := by
    intro x hx y hy hz
    apply cutLogBranch_unique C k T hT hx y ((cutLogAmbient_append C k T x y).mp hy).2
    rwa [cutLogFullEquation_append] at hz

theorem cutLogGraph_finite_equations (k : ℕ) (T : ℝ) (hT : 0 < T)
    (z : Space (a + 7)) (j : Fin 7) :
    (cutLogExpressions C k T j).RegularAt z ∧
      (cutLogExpressions C k T j).eval z = (cutLogGraph C k T hT).equation z j :=
  ⟨cutLogExpressions_regular C k T z j, cutLogExpressions_eval C k T z j⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
