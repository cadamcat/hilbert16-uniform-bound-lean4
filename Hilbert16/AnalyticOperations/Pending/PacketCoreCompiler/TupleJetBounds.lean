import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RealCoordinateBounds
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
/-! # Full real derivative bounds from finite tuple coordinate jets -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set
open scoped Topology

/-- Bounds on the actual scalar coordinate jets of a real-smooth tuple
control its full real multilinear derivative norm on the same open room. -/
theorem norm_iteratedFDeriv_tuple_le_coordinate_jets {d e : ℕ}
    {g : ComplexSpace d → ComplexSpace e} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    {x : ComplexSpace d} (hx : x ∈ U) (p : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hjets : ∀ (j : Fin e) (color : Fin p → ComplexDerivativeSlot d),
      ‖complexIndependentJet (List.ofFn color) (fun y => g y j) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ p g x‖ ≤ (2 * (d : ℝ)) ^ p * B := by
  apply multilinear_norm_le_real_coordinates _ hB
  intro color
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro j
  let P : ComplexSpace e →L[ℝ] ℂ := ContinuousLinearMap.proj j
  have hcomponent : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => g y j) U :=
    P.contDiff.comp_contDiffOn hg
  have hP : iteratedFDeriv ℝ p (P ∘ g) x =
      P.compContinuousMultilinearMap (iteratedFDeriv ℝ p g x) :=
    P.iteratedFDeriv_comp_left (hg.contDiffAt (hU.mem_nhds hx)) (by simp)
  have hjet : complexIndependentJet (List.ofFn color) (fun y => g y j) x =
      (iteratedFDeriv ℝ p g x (fun q => realSlotDirection (color q))) j := by
    rw [complexIndependentJet_ofFn hU hcomponent hx color]
    change iteratedFDeriv ℝ p (P ∘ g) x (fun q => realSlotDirection (color q)) = _
    rw [hP]
    rfl
  rw [← hjet]
  exact hjets j color

end Hilbert16.AnalyticOperations
