import Hilbert16.Blueprint.Kernels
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

end Hilbert16.BoxKernels
