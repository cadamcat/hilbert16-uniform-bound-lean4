import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.ExplicitGraph
/-!
# Ordinary presentation on the preimage of a kernel ball

The argument graph of an ordinary letter is the analytic map sending each
admitted base point to its independent kernel arguments. The base is cut down
to the preimage of the kernel ball, and the physical mismatch is the output
coordinate minus the kernel transfer.
Source: 10-terminal.tex:64–80,160–173; 11-counting.tex:315–430.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric Filter
open scoped Topology

variable {n a : ℕ}

/-- Points of an open parameter domain whose branch lands in a ball. -/
def argumentBall (V : Set (Space n)) (branch : Space n → Space a)
    (center : Space a) (ρ : ℝ) : Set (Space n) :=
  {x | x ∈ V ∧ branch x ∈ ball center ρ}

theorem isOpen_argumentBall {V : Set (Space n)} (hV : IsOpen V)
    {branch : Space n → Space a} (hcont : ContinuousOn branch V)
    {center : Space a} {ρ : ℝ} : IsOpen (argumentBall V branch center ρ) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hpre : branch ⁻¹' ball center ρ ∈ 𝓝 x :=
    (hcont.continuousAt (hV.mem_nhds hx.1)).preimage_mem_nhds (isOpen_ball.mem_nhds hx.2)
  refine mem_of_superset (inter_mem (hV.mem_nhds hx.1) hpre) ?_
  intro y hy
  exact ⟨hy.1, hy.2⟩

/-- An ordinary kernel ball, an analytic branch into that ball, and an analytic
output coordinate determine a terminal presentation. -/
def ordinaryBallPresentation {p a : ℕ} (K : ScalarKernel a) (center : Space a) (ρ : ℝ)
    (_hρ : 0 < ρ) (hdom : K.domain = ball center ρ)
    (V : Set (Space (p + 4))) (hV : IsOpen V)
    (branch : Space (p + 4) → Space a) (hbranch : AnalyticOnNhd ℝ branch V)
    (output : Space (p + 4) → ℝ) (houtput : AnalyticOnNhd ℝ output V) :
    TerminalPresentation (p + 4) a := by
  let U := argumentBall V branch center ρ
  have hU : IsOpen U := isOpen_argumentBall hV hbranch.continuousOn
  have hUbranch : AnalyticOnNhd ℝ branch U := hbranch.mono fun x hx => hx.1
  have hUoutput : AnalyticOnNhd ℝ output U := houtput.mono fun x hx => hx.1
  let hex := explicit_argument_graph U hU branch hUbranch
  let G := hex.choose
  have hbase : G.base = U := hex.choose_spec.1
  have hbr : ∀ x ∈ U, G.branch x = branch x := hex.choose_spec.2
  have htransfer : AnalyticOnNhd ℝ K.transfer (ball center ρ) := by
    rw [← hdom]
    exact K.transfer_analytic
  have hcomp : AnalyticOnNhd ℝ (fun x => K.transfer (branch x)) U := by
    simpa only [Function.comp_def] using
      htransfer.comp hUbranch (fun x hx => hx.2)
  exact {
    kernel := K
    arguments := G
    argument_admissible := by
      intro x hx
      have hxU : x ∈ U := by simpa [hbase] using hx
      rw [hbr x hxU, hdom]
      exact hxU.2
    outputCoordinate := output
    output_analytic := by simpa [hbase] using hUoutput
    physicalMismatch := output - fun x => K.transfer (branch x)
    mismatch_analytic := by
      simpa [hbase] using hUoutput.sub hcomp
    tied_identity := by
      intro x hx
      have hxU : x ∈ U := by simpa [hbase] using hx
      rw [hbr x hxU]
      simp [Pi.sub_apply]
  }

#print axioms isOpen_argumentBall
#print axioms ordinaryBallPresentation

end Hilbert16.BoxKernels
