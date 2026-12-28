import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerComposition
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFieldTaylor
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalPolynomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Basic objects for the canonical layer formal normalization

The fixed room on which the canonical coefficients are built, and the
substitution of a formal transform for the last (state) variable.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The fixed room, half the rectification box, on which the canonical
formal coefficients are constructed. -/
def layerFormalRoom {S : LayerSpec} (R : LayerRectification S) :
    Set (OneRatePoint S.ordinaryDimension) :=
  oneRateBox S.base.stateCenter S.base.parameterCenter
    (R.timeRadius / 2) (R.stateRadius / 2) (R.parameterRadius / 2)

/-- Keep the fast variables and substitute a polynomial for the last variable;
this is the variable map of `layerComposition`. -/
def lastSubst {n : ℕ} (T : MvPolynomial (Fin (n + 1)) ℂ) :
    Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := fun i =>
  if h : i.val < n then MvPolynomial.X ⟨i.val, Nat.lt_succ_of_lt h⟩ else T

theorem layerComposition_eq_lastSubst {S : LayerSpec} (R : LayerRectification S)
    (t : LayerFormalArray S) (j : ℕ) (μ : LayerFastIndex S) (x : OneRatePoint S.ordinaryDimension) :
    layerComposition R t j μ x =
      ((MvPolynomial.eval₂Hom MvPolynomial.C
        (lastSubst (layerFormalPolynomial S t (j + additiveFastDegree μ) x)))
          (finiteFastPolynomial (j + additiveFastDegree μ) (layerFieldTaylor R x))).coeff
        (Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ)) := rfl

end Hilbert16.OneRateLayers
