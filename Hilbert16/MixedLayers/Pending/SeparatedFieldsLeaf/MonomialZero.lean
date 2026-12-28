import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.ClockUnitFunctions
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.ClockUnits
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.ExponentialMonomial
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.MonomialPositive
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.NetPowersRing
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.RationalClock
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Theta
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

private abbrev sa_coord := @(existing% Hilbert16.MixedLayers.mlb_sa_coord from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev sa_mul := @(existing% Hilbert16.MixedLayers.mlb_sa_mul from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev sa_pow := @(existing% Hilbert16.MixedLayers.mlb_sa_pow from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev eval_pow := @(existing% Hilbert16.MixedLayers.mlb_flagEval_pow from Hilbert16.MixedLayers.Pending.MixedLeafBridge)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

private theorem decay_zero {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) : formalDecayRate D q 0 = 1 := by
  rw [formalDecay_exponential]
  simp only [zero_smul, zero_mul, neg_zero]
  exact exponentialMonomial_zero

theorem zero_clockPart (X : MixedSeparatedChart G c₀ word A) (μ : MixedMonomial)
    (hr0 : μ.rate 0 = 0) (hr1 : μ.rate 1 = 0)
    (hc1 : μ.clockPower 1 = 0) (hi1 : μ.inversePower 1 = 0) (hslope : μ.slope = c₀)
    (hLP : (μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower - μ.inverseDetuningPower ≤ 0)
    (hInv : μ.inverseDetuningPower = 0) :
    (leafPresentation X 0 le_rfl).SmallAnalytic
        (mixedSepZeroClockPart X.baseData c₀ (X.baseRooms.size 0) μ) ∧
      (leafPresentation X 0 le_rfl).flagEvaluation
        (mixedSepZeroClockPart X.baseData c₀ (X.baseRooms.size 0) μ) = mixedMonomialArray A μ := by
  let P := leafPresentation X 0 le_rfl
  let lp : ℤ := (μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower - μ.inverseDetuningPower
  let e : ℤ := (μ.detuningPower : ℤ) - μ.inverseDetuningPower
  let invL : (Fin P.count → ℂ) × ComplexSpace n → ℂ := fun y =>
    y.1 ⟨X.baseRooms.size 0, by dsimp [P]; omega⟩ *
      (1 + mixedSepThetaL X.baseData (X.baseRooms.size 0) y)⁻¹
  have he : 0 ≤ e := by dsimp [e]; rw [hInv]; simp
  have ha : lp.toNat = 0 := Int.toNat_eq_zero.mpr hLP
  have ht : (-e).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
  have hθ := thetaL_pair X 0 le_rfl
  have hD := delta_evaluation X 0 le_rfl
  have hI : P.SmallAnalytic invL := sa_mul P (sa_coord P _) hθ.2.1
  have hIE : P.flagEvaluation invL = Ring.inverse (formalClock D (A.clockExpression 0)) := inverseL_eval X 0 le_rfl
  have hfun : mixedSepZeroClockPart X.baseData c₀ (X.baseRooms.size 0) μ =
      fun y => invL y ^ (-lp).toNat * mixedSepDelta X.baseData c₀ (X.baseRooms.size 0) y ^ e.toNat := by
    funext y
    dsimp only [mixedSepZeroClockPart]
    rw [if_pos (show lp ≤ 0 ∧ 0 ≤ e from ⟨hLP, he⟩)]
  have hIP := sa_pow P hI (-lp).toNat
  have hDP := sa_pow P hD.1 e.toNat
  refine ⟨hfun.symm ▸ sa_mul P hIP hDP, ?_⟩
  have hu := formal_clock_units X 0 le_rfl
  have hnet := monomial_net_powers_ring
    (formalClock D (A.clockExpression 0)) (Ring.inverse (formalClock D (A.clockExpression 0)))
    (formalDetuning A c₀) (Ring.inverse (formalDetuning A c₀))
    (formalScale D (mixedLeadNode A)) (scaleInverse D (mixedLeadNode A))
    (formalScale D (mixedDetuningNode A c₀)) (scaleInverse D (mixedDetuningNode A c₀))
    (Ring.mul_inverse_cancel _ hu.1) (Ring.mul_inverse_cancel _ hu.2)
    (formalScale_mul_scaleInverse _) (formalScale_mul_scaleInverse _)
    (μ.clockPower 0) (μ.inversePower 0) μ.detuningPower μ.inverseDetuningPower
  dsimp only at hnet
  have hnet' : Ring.inverse (formalClock D (A.clockExpression 0)) ^ (-lp).toNat *
      (formalDetuning A c₀ * Ring.inverse (formalClock D (A.clockExpression 0))) ^ e.toNat =
      formalClock D (A.clockExpression 0) ^ μ.clockPower 0 *
        Ring.inverse (formalClock D (A.clockExpression 0)) ^ μ.inversePower 0 *
        formalDetuning A c₀ ^ μ.detuningPower * Ring.inverse (formalDetuning A c₀) ^ μ.inverseDetuningPower := by
    have ha' : ((μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower - μ.inverseDetuningPower).toNat = 0 := ha
    have ht' : (-((μ.detuningPower : ℤ) - μ.inverseDetuningPower)).toNat = 0 := ht
    have he' : 0 ≤ (μ.detuningPower : ℤ) - μ.inverseDetuningPower := he
    simpa only [ha', ht', if_pos he', pow_zero, one_mul, mul_one] using hnet
  calc
    _ = Ring.inverse (formalClock D (A.clockExpression 0)) ^ (-lp).toNat *
        (formalDetuning A c₀ * Ring.inverse (formalClock D (A.clockExpression 0))) ^ e.toNat := by
      rw [hfun, P.flagEvaluation_mul hIP hDP, eval_pow P hI, eval_pow P hD.1, hIE, hD.2]
    _ = _ := hnet'
    _ = _ := by
      simp only [mixedMonomialArray, hr0, hr1, hc1, hi1, hslope, pow_zero, decay_zero, one_mul, mul_one]
      ring

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
