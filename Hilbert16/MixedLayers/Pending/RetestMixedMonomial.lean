import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.ExtractedDescent
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.Pending.PrimaryFormalUnit
import Hilbert16.OneRateLayers.Pending.RetestConstant
import Hilbert16.OneRateLayers.Pending.RetestDecayRate
import Hilbert16.OneRateLayers.Pending.RetestInverse
import Hilbert16.OneRateLayers.Pending.RetestMul
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.TaylorGerm
/-!
# Mixed monomials along a retest
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

private theorem flagConstant_one (m : ℕ) {n : ℕ} {b : Space n} :
    flagConstant m (b := b) (fun _ => (1 : ℂ)) = 1 := by
  have hgerm : ordinaryGermAt b (fun _ => (1 : ℂ)) = (1 : ComplexOrdinaryGerm b) := by
    unfold ordinaryGermAt
    rw [dite_eq_left analyticAt_const]
    rfl
  unfold flagConstant
  rw [hgerm]
  exact map_one (Hilbert16.Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b))

private theorem retestTransport_one (R : RetestCoordinates D D') (sign : Bool) :
    retestTransport R sign (1 : FlagArray m n b) = 1 := by
  have h1 : (1 : FlagArray m n b) = flagConstant m (b := b) (fun _ => (1 : ℂ)) :=
    (flagConstant_one m).symm
  rw [h1, retestTransport_constant]
  exact flagConstant_one m'

private theorem retestTransport_pow (R : RetestCoordinates D D') (sign : Bool)
    (a : FlagArray m n b) (p : ℕ) :
    retestTransport R sign (a ^ p) = retestTransport R sign a ^ p := by
  induction p with
  | zero =>
    rw [pow_zero, retestTransport_one, pow_zero]
  | succ p ih =>
    rw [pow_succ, retestTransport_mul, ih, pow_succ]

private theorem retestTransport_formalDetuning {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} {A : PrimitiveFlagMap model D}
    {A' : PrimitiveFlagMap model D'} (R : PrimitiveRetest A A') (sign : Bool) (c : ℝ)
    {r0 : Fin A.primaryCount} {r0' : Fin A'.primaryCount}
    {r1 : Fin A.primaryCount} {r1' : Fin A'.primaryCount}
    (hr0 : A.clockExpression 0 = .primary r0) (hr0' : A'.clockExpression 0 = .primary r0')
    (hr1 : A.clockExpression 1 = .primary r1) (hr1' : A'.clockExpression 1 = .primary r1') :
    retestTransport R.toRetestCoordinates sign (formalDetuning A c) = formalDetuning A' c := by
  unfold formalDetuning
  rw [← retestTransportAddHom_apply R.toRetestCoordinates sign,
    map_sub (retestTransportAddHom R.toRetestCoordinates sign),
    retestTransportAddHom_apply, retestTransportAddHom_apply, retestTransport_mul,
    retestTransport_constant, retestTransport_formalClock R sign 1 hr1 hr1',
    retestTransport_formalClock R sign 0 hr0 hr0']

/- Proof sketch. Write `T = retestTransport R.toRetestCoordinates sign`. `T 1 = 1` (`retestTransport_constant` at `1`; `flagConstant m (fun _ => 1) = 1` from `ordinaryGermAt` of a constant and `map_one`), so with `retestTransport_mul` `T (x ^ p) = T x ^ p` by induction on `p`. Unfold `mixedMonomialArray`, push `T` through the products (`retestTransport_mul`). Factors, with `r_j, r'_j` from `h j`, `h' j`: `retestTransport_formalDecayRate R sign j`; `retestTransport_formalClock R sign j`; inverse clocks by `retestTransport_ringInverse` with `(primary_formalClock_unit A j hr).1` then `retestTransport_formalClock`; the detuning `T (formalDetuning A c) = formalDetuning A' c` by `retestTransportAddHom` (`map_sub`), `retestTransport_mul`, `retestTransport_constant`, `retestTransport_formalClock`; its inverse by `retestTransport_ringInverse` with `hu` (when the power is `0` the factor is `1`, `pow_zero`). -/
/-- A retest carries every formal mixed monomial to the same monomial of the new
substitution. Source: `08-mixed.tex:1381–1408`. -/
theorem retestTransport_mixedMonomial {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {A : PrimitiveFlagMap model D} {A' : PrimitiveFlagMap model D'} (R : PrimitiveRetest A A')
    (sign : Bool) (μ : MixedMonomial)
    (h : ∀ j, ∃ r, A.clockExpression j = .primary r)
    (h' : ∀ j, ∃ r, A'.clockExpression j = .primary r)
    (hu : μ.inverseDetuningPower ≠ 0 → IsUnit (formalDetuning A μ.slope)) :
    retestTransport R.toRetestCoordinates sign (mixedMonomialArray A μ) =
      mixedMonomialArray A' μ := by
  obtain ⟨r0, hr0⟩ := h 0
  obtain ⟨r1, hr1⟩ := h 1
  obtain ⟨r0', hr0'⟩ := h' 0
  obtain ⟨r1', hr1'⟩ := h' 1
  unfold mixedMonomialArray
  have hdecay0 :
      retestTransport R.toRetestCoordinates sign
          (formalDecayRate D (A.clockExpression 0) (μ.rate 0)) =
        formalDecayRate D' (A'.clockExpression 0) (μ.rate 0) :=
    retestTransport_formalDecayRate R sign 0 hr0 hr0' (μ.rate 0)
  have hdecay1 :
      retestTransport R.toRetestCoordinates sign
          (formalDecayRate D (A.clockExpression 1) (μ.rate 1)) =
        formalDecayRate D' (A'.clockExpression 1) (μ.rate 1) :=
    retestTransport_formalDecayRate R sign 1 hr1 hr1' (μ.rate 1)
  have hclock0 :
      retestTransport R.toRetestCoordinates sign (formalClock D (A.clockExpression 0)) =
        formalClock D' (A'.clockExpression 0) :=
    retestTransport_formalClock R sign 0 hr0 hr0'
  have hclock1 :
      retestTransport R.toRetestCoordinates sign (formalClock D (A.clockExpression 1)) =
        formalClock D' (A'.clockExpression 1) :=
    retestTransport_formalClock R sign 1 hr1 hr1'
  have hinv0 :
      retestTransport R.toRetestCoordinates sign
          (Ring.inverse (formalClock D (A.clockExpression 0))) =
        Ring.inverse
          (retestTransport R.toRetestCoordinates sign (formalClock D (A.clockExpression 0))) :=
    retestTransport_ringInverse R.toRetestCoordinates sign
      (formalClock D (A.clockExpression 0)) (primary_formalClock_unit A 0 hr0).1
  have hinv1 :
      retestTransport R.toRetestCoordinates sign
          (Ring.inverse (formalClock D (A.clockExpression 1))) =
        Ring.inverse
          (retestTransport R.toRetestCoordinates sign (formalClock D (A.clockExpression 1))) :=
    retestTransport_ringInverse R.toRetestCoordinates sign
      (formalClock D (A.clockExpression 1)) (primary_formalClock_unit A 1 hr1).1
  have hdet :
      retestTransport R.toRetestCoordinates sign (formalDetuning A μ.slope) =
        formalDetuning A' μ.slope :=
    retestTransport_formalDetuning R sign μ.slope hr0 hr0' hr1 hr1'
  rw [retestTransport_mul, retestTransport_mul, retestTransport_mul, retestTransport_mul,
    retestTransport_mul, retestTransport_mul, retestTransport_mul]
  rw [retestTransport_pow, retestTransport_pow, retestTransport_pow, retestTransport_pow,
    retestTransport_pow, retestTransport_pow]
  rw [hdecay0, hdecay1, hclock0, hclock1, hinv0, hclock0, hinv1, hclock1, hdet]
  by_cases hpow : μ.inverseDetuningPower = 0
  · rw [hpow, pow_zero, pow_zero]
  · rw [retestTransport_ringInverse R.toRetestCoordinates sign (formalDetuning A μ.slope) (hu hpow),
      hdet]

end Hilbert16.MixedLayers
