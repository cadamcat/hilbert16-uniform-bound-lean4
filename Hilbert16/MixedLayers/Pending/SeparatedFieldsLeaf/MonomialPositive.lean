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
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.ExponentialSlot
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
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.Retest.ArrayAlgebra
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

set_option maxHeartbeats 800000 in
theorem positive_clockPart (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (hpos : ν ≠ 0) (μ : MixedMonomial) (B : ℚ) (j : Fin (X.baseRooms.size ν))
    (hcharge : μ.rate 0 + c₀ * μ.rate 1 = ν) (hB : (B : ℝ) = μ.rate 1)
    (hc1 : μ.clockPower 1 = 0) (hi1 : μ.inversePower 1 = 0) (hslope : μ.slope = c₀)
    (henc : X.baseRooms.enc ν
      (B, ((μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower - μ.inverseDetuningPower).toNat,
        (-((μ.detuningPower : ℤ) - μ.inverseDetuningPower)).toNat) = some j) :
    (leafPresentation X ν hν).SmallAnalytic
        (mixedSepClockPart X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.enc ν) B μ) ∧
      (leafPresentation X ν hν).flagEvaluation
        (mixedSepClockPart X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.enc ν) B μ) = mixedMonomialArray A μ := by
  let P := leafPresentation X ν hν
  let lp : ℤ := (μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower - μ.inverseDetuningPower
  let e : ℤ := (μ.detuningPower : ℤ) - μ.inverseDetuningPower
  let q : Fin P.count := ⟨j.val, by dsimp [P, MixedSepChargeRooms.presentation]; omega⟩
  let invL : (Fin P.count → ℂ) × ComplexSpace n → ℂ := fun y =>
    y.1 ⟨X.baseRooms.size ν, by dsimp [P, MixedSepChargeRooms.presentation]; omega⟩ *
      (1 + mixedSepThetaL X.baseData (X.baseRooms.size ν) y)⁻¹
  let select : (Fin P.count → ℂ) × ComplexSpace n → ℂ := fun y =>
    if 0 ≤ e then mixedSepDelta X.baseData c₀ (X.baseRooms.size ν) y ^ e.toNat
    else ratioUnit X.baseData c₀ (X.baseRooms.size ν) y ^ (-e).toNat
  have hL := unitL_data X ν hν
  have hθ := thetaL_pair X ν hν
  have hD := delta_evaluation X ν hν
  have hR := ratioUnit_evaluation X ν hν
  have hI : P.SmallAnalytic invL := sa_mul P (sa_coord P _) hθ.2.1
  have hIE : P.flagEvaluation invL = Ring.inverse (formalClock D (A.clockExpression 0)) := inverseL_eval X ν hν
  have hS : P.SmallAnalytic select := by
    dsimp only [select]
    split_ifs
    · exact sa_pow P hD.1 _
    · exact sa_pow P hR.1 _
  have hSE : P.flagEvaluation select =
      if 0 ≤ e then (formalDetuning A c₀ * Ring.inverse (formalClock D (A.clockExpression 0))) ^ e.toNat
      else ((formalClock D (A.clockExpression 0) * scaleInverse D (mixedLeadNode A)) *
        (formalScale D (mixedDetuningNode A c₀) * Ring.inverse (formalDetuning A c₀))) ^ (-e).toNat := by
    by_cases he : 0 ≤ e
    · dsimp only [select]
      simp only [if_pos he]
      rw [eval_pow P hD.1, hD.2]
    · dsimp only [select]
      simp only [if_neg he]
      rw [eval_pow P hR.1, hR.2]
  have hdec : X.baseRooms.dec ν j = (B, lp.toNat, (-e).toNat) :=
    X.baseRooms.dec_enc ν _ j henc
  have hr0 : ν - (B : ℝ) * c₀ = μ.rate 0 := by rw [← hcharge, hB]; ring
  have hQ : P.flagEvaluation (fun y => y.1 q) =
      formalDecayRate D (A.clockExpression 0) (μ.rate 0) * formalDecayRate D (A.clockExpression 1) (μ.rate 1) *
        formalScale D (mixedLeadNode A) ^ lp.toNat *
        (formalScale D (mixedLeadNode A) * scaleInverse D (mixedDetuningNode A c₀)) ^ (-e).toNat := by
    have h := slot_Q X ν hν hpos j
    simp only [hdec] at h
    rw [hr0, hB] at h
    exact h
  have hfun : mixedSepClockPart X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.enc ν) B μ =
      fun y => y.1 q * clockUnitL X.baseData (X.baseRooms.size ν) y ^ lp.toNat *
        invL y ^ (-lp).toNat * select y := by
    funext y
    dsimp only [mixedSepClockPart]
    rw [henc]
  have hQsa : P.SmallAnalytic (fun y => y.1 q) := sa_coord P _
  have hULsa := sa_pow P hL.1 lp.toNat
  have hILsa := sa_pow P hI (-lp).toNat
  have hsa := sa_mul P (sa_mul P (sa_mul P hQsa hULsa) hILsa) hS
  refine ⟨hfun.symm ▸ hsa, ?_⟩
  have hu := formal_clock_units X ν hν
  have hnet := monomial_net_powers_ring
    (formalClock D (A.clockExpression 0)) (Ring.inverse (formalClock D (A.clockExpression 0)))
    (formalDetuning A c₀) (Ring.inverse (formalDetuning A c₀))
    (formalScale D (mixedLeadNode A)) (scaleInverse D (mixedLeadNode A))
    (formalScale D (mixedDetuningNode A c₀)) (scaleInverse D (mixedDetuningNode A c₀))
    (Ring.mul_inverse_cancel _ hu.1) (Ring.mul_inverse_cancel _ hu.2)
    (formalScale_mul_scaleInverse _) (formalScale_mul_scaleInverse _)
    (μ.clockPower 0) (μ.inversePower 0) μ.detuningPower μ.inverseDetuningPower
  dsimp only at hnet
  have hEval : P.flagEvaluation
      (mixedSepClockPart X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.enc ν) B μ) =
      (formalDecayRate D (A.clockExpression 0) (μ.rate 0) * formalDecayRate D (A.clockExpression 1) (μ.rate 1)) *
        (formalScale D (mixedLeadNode A) ^ lp.toNat *
          (formalScale D (mixedLeadNode A) * scaleInverse D (mixedDetuningNode A c₀)) ^ (-e).toNat *
          (formalClock D (A.clockExpression 0) * scaleInverse D (mixedLeadNode A)) ^ lp.toNat *
          Ring.inverse (formalClock D (A.clockExpression 0)) ^ (-lp).toNat *
          (if 0 ≤ e then (formalDetuning A c₀ * Ring.inverse (formalClock D (A.clockExpression 0))) ^ e.toNat
           else ((formalClock D (A.clockExpression 0) * scaleInverse D (mixedLeadNode A)) *
             (formalScale D (mixedDetuningNode A c₀) * Ring.inverse (formalDetuning A c₀))) ^ (-e).toNat)) := by
    rw [hfun, P.flagEvaluation_mul (sa_mul P (sa_mul P hQsa hULsa) hILsa) hS,
      P.flagEvaluation_mul (sa_mul P hQsa hULsa) hILsa,
      P.flagEvaluation_mul hQsa hULsa, eval_pow P hL.1, eval_pow P hI,
      hQ, unitL_formal X ν hν, hIE, hSE]
    ring
  calc
    _ = _ := hEval
    _ = (formalDecayRate D (A.clockExpression 0) (μ.rate 0) * formalDecayRate D (A.clockExpression 1) (μ.rate 1)) *
        (formalClock D (A.clockExpression 0) ^ μ.clockPower 0 *
          Ring.inverse (formalClock D (A.clockExpression 0)) ^ μ.inversePower 0 *
          formalDetuning A c₀ ^ μ.detuningPower * Ring.inverse (formalDetuning A c₀) ^ μ.inverseDetuningPower) :=
      congrArg (fun v => (formalDecayRate D (A.clockExpression 0) (μ.rate 0) *
        formalDecayRate D (A.clockExpression 1) (μ.rate 1)) * v) hnet
    _ = _ := by
      simp only [mixedMonomialArray, hc1, hi1, hslope, pow_zero, mul_one]
      ring

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
