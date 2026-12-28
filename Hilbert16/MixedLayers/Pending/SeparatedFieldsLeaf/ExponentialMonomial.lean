import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Private
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

private abbrev monomial_mul := @(existing% Hilbert16.MixedLayers.mlb_flagMonomial_mul from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev flag_mul := @(existing% Hilbert16.MixedLayers.mlb_flagConstant_mul from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev exp_at := @(existing% Hilbert16.MixedLayers.mlb_analyticAt_exp_real from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev monomial_zero := @(existing% Hilbert16.MixedLayers.mlb_flagMonomial_zero from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev flag_one := @(existing% Hilbert16.MixedLayers.mlb_flagConstant_one from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev bg_at := @(existing% Hilbert16.MixedLayers.mlb_bg_analytic from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev decay_eq := @(existing% Hilbert16.MixedLayers.mlb_formalDecayRate_eq from Hilbert16.MixedLayers.Pending.MixedLeafBridge)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

def exponentialMonomial (v : Space m) (f : Space n → ℝ) : FlagArray m n b :=
  flagMonomial m v * flagConstant m (fun t => (Real.exp (f t) : ℂ))

theorem exponentialMonomial_mul (v w : Space m) {f g : Space n → ℝ}
    (hf : AnalyticAt ℝ f b) (hg : AnalyticAt ℝ g b) :
    exponentialMonomial (b := b) v f * exponentialMonomial w g =
      exponentialMonomial (v + w) (fun t => f t + g t) := by
  unfold exponentialMonomial
  rw [mul_mul_mul_comm, monomial_mul, flag_mul (exp_at hf) (exp_at hg)]
  congr 1
  congr 1
  funext t
  rw [← Complex.ofReal_mul, ← Real.exp_add]

theorem exponentialMonomial_zero :
    exponentialMonomial (b := b) (0 : Space m) (fun _ => 0) = 1 := by
  simp only [exponentialMonomial, Real.exp_zero, Complex.ofReal_one,
    monomial_zero, flag_one, one_mul]

theorem exponentialMonomial_pow (v : Space m) {f : Space n → ℝ}
    (hf : AnalyticAt ℝ f b) (j : ℕ) :
    exponentialMonomial (b := b) v f ^ j =
      exponentialMonomial ((j : ℝ) • v) (fun t => (j : ℝ) * f t) := by
  induction j with
  | zero => simpa only [pow_zero, Nat.cast_zero, zero_smul, zero_mul] using exponentialMonomial_zero.symm
  | succ j ih =>
    rw [pow_succ, ih]
    rw [exponentialMonomial_mul _ _ (f := fun t => (j : ℝ) * f t) (g := f) (analyticAt_const.mul hf) hf]
    congr 1
    · push_cast
      module
    · funext t
      push_cast
      ring

theorem exponentialMonomial_mul_inverse (v : Space m) {f : Space n → ℝ}
    (hf : AnalyticAt ℝ f b) :
    exponentialMonomial (b := b) v f * exponentialMonomial (-v) (fun t => -f t) = 1 := by
  rw [exponentialMonomial_mul _ _ (f := f) (g := fun t => -f t) hf hf.neg, add_neg_cancel]
  have hzero : (fun t => f t + -f t) = fun _ => (0 : ℝ) := by funext t; ring
  rw [hzero, exponentialMonomial_zero]

theorem exponentialMonomial_isUnit (v : Space m) {f : Space n → ℝ}
    (hf : AnalyticAt ℝ f b) : IsUnit (exponentialMonomial (b := b) v f) :=
  IsUnit.of_mul_eq_one _ (exponentialMonomial_mul_inverse v hf)

theorem formalScale_exponential (i : Fin m) :
    formalScale D i = exponentialMonomial (b := b) (-(F.coefficient i)) (fun t => D.background t i) := rfl

def scaleInverse (D : RealFlagCoordinates F n b) (i : Fin m) : FlagArray m n b :=
  exponentialMonomial (F.coefficient i) (fun t => -D.background t i)

theorem formalScale_mul_scaleInverse (i : Fin m) :
    formalScale D i * scaleInverse D i = 1 := by
  rw [formalScale_exponential, scaleInverse]
  simpa only [neg_neg] using exponentialMonomial_mul_inverse (-(F.coefficient i)) (bg_at (D := D) i)

theorem formalDecay_exponential {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) (ρ : ℝ) :
    formalDecayRate D q ρ =
      exponentialMonomial (b := b) (ρ • clockCoefficients q) (fun t => -(ρ * clockOrdinaryPart q t)) := by
  rw [decay_eq]
  rfl

theorem exponentialMonomial_clock_product (v w i h : Space m) {f g B BH : Space n → ℝ}
    (hf : AnalyticAt ℝ f b) (hg : AnalyticAt ℝ g b)
    (hB : AnalyticAt ℝ B b) (hBH : AnalyticAt ℝ BH b) (a τ : ℕ) :
    exponentialMonomial (b := b) v f * exponentialMonomial w g * exponentialMonomial (-i) B ^ a *
      (exponentialMonomial (-i) B * exponentialMonomial h (fun t => -BH t)) ^ τ =
      exponentialMonomial (v + w - (a : ℝ) • i - (τ : ℝ) • (i - h))
        (fun t => f t + g t + (a : ℝ) * B t + (τ : ℝ) * (B t - BH t)) := by
  rw [exponentialMonomial_pow _ hB a,
    exponentialMonomial_mul _ _ (f := B) (g := fun t => -BH t) hB hBH.neg,
    exponentialMonomial_pow _ (f := fun t => B t + -BH t) (hB.add hBH.neg) τ,
    exponentialMonomial_mul _ _ (f := f) (g := g) hf hg,
    exponentialMonomial_mul _ _ (f := fun t => f t + g t) (g := fun t => (a : ℝ) * B t)
      (hf.add hg) (analyticAt_const.mul hB),
    exponentialMonomial_mul _ _ (f := fun t => f t + g t + (a : ℝ) * B t)
      (g := fun t => (τ : ℝ) * (B t + -BH t))
      ((hf.add hg).add (analyticAt_const.mul hB)) (analyticAt_const.mul (hB.add hBH.neg))]
  congr 1
  module

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
