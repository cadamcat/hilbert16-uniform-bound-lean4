import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.ScalarSubdivision.RationalClockCoefficientDefinability
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalDiskTransforms
import Hilbert16.ScalarSubdivision.ReflectedRationalData
import Hilbert16.ScalarSubdivision.ReflectedUniformBoxes
import Hilbert16.ScalarSubdivision.StateReflection
/-! # Reflection of actual box states with inherited absolute bounds -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Reflection carries the actual larger-disk bound on the same physical
region and preserves the integer induction rank_reg.
Source: 09-subdivision.tex:350–353,527–555. -/
def reflectedBoxState_reg (s : ScalarBoxState_reg A) : ScalarBoxState_reg A where
  piece := stateReflectionPiece s.piece
  box := stateReflectionBox s.box
  M := s.M
  q := s.q
  rationalData := s.rationalData.reflection
  diskData := s.diskData.reflection
  rational_definable := s.rationalData.reflection_definable s.diskData.base_definable s.rational_definable
  order_le := s.order_le
  bounded := s.bounded
  absolute_bound hb := by
    obtain ⟨M, hM, hbound⟩ := s.absolute_bound hb
    refine ⟨M, hM, ?_⟩
    intro x hx z hz
    change z ∈ Metric.ball (0 : ℂ) (2 * s.box.radius) at hz
    change ‖-s.box.extension (fun j => x (Fin.castAdd 2 j)) (s.piece.coordinate x).1 (-z)‖ ≤ M
    rw [norm_neg]
    exact hbound x hx (-z) (by simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hz)

theorem reflectedBoxState_rank_reg (s : ScalarBoxState_reg A) : (reflectedBoxState_reg s).rank_reg = s.rank_reg := rfl

#print axioms reflectedBoxState_reg
#print axioms reflectedBoxState_rank_reg

end Hilbert16.ScalarSubdivision
