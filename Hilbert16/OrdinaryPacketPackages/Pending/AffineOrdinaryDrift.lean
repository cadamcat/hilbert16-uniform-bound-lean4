import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Ordinary
/-! # Vertical drift of an ordinary test carried by an affine change -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

variable {n : ℕ}

/-- The difference of two values of an affine ordinary change is the complexified linear part
applied to the difference of the inputs. -/
private theorem complexAffineOrdinary_sub_eq (b c : Space n) (L : Space n ≃L[ℝ] Space n)
    (z w : ComplexSpace n) :
    complexAffineOrdinary b c L z - complexAffineOrdinary b c L w =
      complexOrdinaryLinear L.toContinuousLinearMap (z - w) := by
  simp only [complexAffineOrdinary, map_sub]
  abel

/- Proof sketch. The new value is `complexAffineOrdinary c b L.symm (T.value z)` and the new real
reference is `affineOrdinaryMap c b L.symm (T.real_reference u)` (`affineOrdinaryTest`). By
`complexAffineOrdinary_real` the complexified new reference is `complexAffineOrdinary c b L.symm`
of the complexified old reference, and `complexAffineOrdinary` is a constant plus the continuous
linear map `complexOrdinaryLinear L.symm.toContinuousLinearMap`, so the difference of the two new
vectors is that linear map applied to the old difference. Take `C := ‖complexOrdinaryLinear
L.symm.toContinuousLinearMap‖` (`ContinuousLinearMap.le_opNorm`).
source: 04-calculus.tex:49–52 (an affine change of the ordinary coordinates).
constants: C = the operator norm of the complexified linear part of `L.symm`. -/
/-- An affine change of the ordinary coordinates multiplies the distance of an ordinary value from
its real reference by at most a fixed factor, at every point and every real part.
Source: 04-calculus.tex:49–52. -/
theorem affineOrdinaryTest_drift_le (b c : Space n) (L : Space n ≃L[ℝ] Space n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} (T : OrdinaryTest n b N) (z : ℂ) (u : ℝ),
      ‖(affineOrdinaryTest b c L T).value z -
          fun l => ((affineOrdinaryTest b c L T).real_reference u l : ℂ)‖ ≤
        C * ‖T.value z - fun l => (T.real_reference u l : ℂ)‖ := by
  refine ⟨‖complexOrdinaryLinear L.symm.toContinuousLinearMap‖, norm_nonneg _, ?_⟩
  intro N T z u
  have key : (affineOrdinaryTest b c L T).value z -
      (fun l => ((affineOrdinaryTest b c L T).real_reference u l : ℂ)) =
      complexOrdinaryLinear L.symm.toContinuousLinearMap
        (T.value z - fun j => (T.real_reference u j : ℂ)) := by
    have h := complexAffineOrdinary_real c b L.symm (T.real_reference u)
    change complexAffineOrdinary c b L.symm (T.value z) -
      (fun l => ((affineOrdinaryMap c b L.symm (T.real_reference u)) l : ℂ)) = _
    rw [← h, complexAffineOrdinary_sub_eq]
  rw [key]
  exact (complexOrdinaryLinear L.symm.toContinuousLinearMap).le_opNorm _

end Hilbert16.OrdinaryPacketPackages
