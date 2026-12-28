import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Exact scalar multiplication for sublist jet bounds -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- A constant scalar factors out of every independent jet. -/
theorem subJetBound_scalar_mul {d : ℕ} {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {x : ComplexSpace d} (hx : x ∈ U) (c : ℂ)
    {word : List (ComplexDerivativeSlot d)} {D : ℝ} (hbound : SubJetBound f x word D) :
    SubJetBound (fun y => c * f y) x word (‖c‖ * D) := by
  have hcf : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => c * f y) U := contDiffOn_const.mul hf
  intro v hv
  rw [complexIndependentJet_const_mul v c f U hU
    (fun u y hy => ((independentJet_smooth hU hcf u).contDiffAt
      (hU.mem_nhds hy)).differentiableAt (by simp))
    (fun u y hy => ((independentJet_smooth hU hf u).contDiffAt
      (hU.mem_nhds hy)).differentiableAt (by simp)) x hx, norm_mul]
  exact mul_le_mul_of_nonneg_left (hbound v hv) (norm_nonneg c)

end Hilbert16.ExponentialMonomial
