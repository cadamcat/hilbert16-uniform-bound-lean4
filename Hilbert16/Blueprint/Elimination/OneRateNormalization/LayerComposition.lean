import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFieldTaylor
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalPolynomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `layerComposition`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Coefficient of the original field after the formal change. The cutoff
is the requested total slow/fast degree, so this is a finite operation. -/
def layerComposition {S : LayerSpec} (R : LayerRectification S)
    (t : LayerFormalArray S) (j : ℕ) (μ : LayerFastIndex S)
    (x : OneRatePoint S.ordinaryDimension) : ℂ :=
  let N := j + additiveFastDegree μ
  let T := layerFormalPolynomial S t N x
  let W := finiteFastPolynomial N (layerFieldTaylor R x)
  ((MvPolynomial.eval₂Hom MvPolynomial.C (fun i =>
    if h : i.val < (layerFastDimension S) then
      MvPolynomial.X ⟨i.val, Nat.lt_succ_of_lt h⟩ else T)) W).coeff
      (Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ))
