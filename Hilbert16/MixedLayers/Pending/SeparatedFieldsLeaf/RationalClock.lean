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
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.ClockSlots
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.ClockUnitFunctions
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.ExponentialMonomial
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
noncomputable section


namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers


private abbrev sa_coord := @(existing% Hilbert16.MixedLayers.mlb_sa_coord from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev sa_mul := @(existing% Hilbert16.MixedLayers.mlb_sa_mul from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev formal_ratio := @(existing% Hilbert16.MixedLayers.mlb_formalScale_ratio from Hilbert16.MixedLayers.Pending.MixedLeafBridge)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

theorem unitL_formal (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    (leafPresentation X ν hν).flagEvaluation (clockUnitL X.baseData (X.baseRooms.size ν)) =
      formalClock D (A.clockExpression 0) * scaleInverse D (mixedLeadNode A) := by
  calc
    _ = (formalScale D (mixedLeadNode A) * scaleInverse D (mixedLeadNode A)) *
      (leafPresentation X ν hν).flagEvaluation (clockUnitL X.baseData (X.baseRooms.size ν)) := by
      rw [formalScale_mul_scaleInverse, one_mul]
    _ = (formalScale D (mixedLeadNode A) *
      (leafPresentation X ν hν).flagEvaluation (clockUnitL X.baseData (X.baseRooms.size ν))) *
        scaleInverse D (mixedLeadNode A) := by ring
    _ = _ := by rw [unitL_scale X ν hν]

theorem unitH_formal (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    (leafPresentation X ν hν).flagEvaluation (clockUnitH X.baseData c₀ (X.baseRooms.size ν)) =
      formalDetuning A c₀ * scaleInverse D (mixedDetuningNode A c₀) := by
  calc
    _ = (formalScale D (mixedDetuningNode A c₀) * scaleInverse D (mixedDetuningNode A c₀)) *
      (leafPresentation X ν hν).flagEvaluation (clockUnitH X.baseData c₀ (X.baseRooms.size ν)) := by
      rw [formalScale_mul_scaleInverse, one_mul]
    _ = (formalScale D (mixedDetuningNode A c₀) *
      (leafPresentation X ν hν).flagEvaluation (clockUnitH X.baseData c₀ (X.baseRooms.size ν))) *
        scaleInverse D (mixedDetuningNode A c₀) := by ring
    _ = _ := by rw [unitH_scale X ν hν]

theorem unitH_inverse_formal (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    Ring.inverse ((leafPresentation X ν hν).flagEvaluation
      (clockUnitH X.baseData c₀ (X.baseRooms.size ν))) =
      formalScale D (mixedDetuningNode A c₀) * Ring.inverse (formalDetuning A c₀) := by
  let U := (leafPresentation X ν hν).flagEvaluation (clockUnitH X.baseData c₀ (X.baseRooms.size ν))
  have hunit : IsUnit U := IsUnit.of_mul_eq_one _ (unitH_data X ν hν).2.2.1
  have hprod : U * (formalScale D (mixedDetuningNode A c₀) * Ring.inverse (formalDetuning A c₀)) = 1 := by
    calc
      _ = (formalScale D (mixedDetuningNode A c₀) * U) * Ring.inverse (formalDetuning A c₀) := by ring
      _ = formalDetuning A c₀ * Ring.inverse (formalDetuning A c₀) := by rw [unitH_scale X ν hν]
      _ = 1 := Ring.mul_inverse_cancel _ (formal_clock_units X ν hν).2
  calc
    _ = Ring.inverse U * (U * (formalScale D (mixedDetuningNode A c₀) * Ring.inverse (formalDetuning A c₀))) := by
      rw [hprod, mul_one]
    _ = _ := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hunit, one_mul]

theorem ratioUnit_evaluation (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    (leafPresentation X ν hν).SmallAnalytic (ratioUnit X.baseData c₀ (X.baseRooms.size ν)) ∧
      (leafPresentation X ν hν).flagEvaluation (ratioUnit X.baseData c₀ (X.baseRooms.size ν)) =
        (formalClock D (A.clockExpression 0) * scaleInverse D (mixedLeadNode A)) *
          (formalScale D (mixedDetuningNode A c₀) * Ring.inverse (formalDetuning A c₀)) := by
  let P := leafPresentation X ν hν
  have hL := unitL_data X ν hν
  have hH := unitH_data X ν hν
  have hfun : ratioUnit X.baseData c₀ (X.baseRooms.size ν) = fun y =>
      clockUnitL X.baseData (X.baseRooms.size ν) y * (clockUnitH X.baseData c₀ (X.baseRooms.size ν) y)⁻¹ := by
    funext y
    unfold ratioUnit clockUnitL clockUnitH
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring <;> rfl
  rw [hfun]
  refine ⟨sa_mul P hL.1 hH.2.1, ?_⟩
  rw [P.flagEvaluation_mul hL.1 hH.2.1, hH.2.2.2, unitL_formal X ν hν, unitH_inverse_formal X ν hν]

theorem delta_evaluation (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    (leafPresentation X ν hν).SmallAnalytic (mixedSepDelta X.baseData c₀ (X.baseRooms.size ν)) ∧
      (leafPresentation X ν hν).flagEvaluation (mixedSepDelta X.baseData c₀ (X.baseRooms.size ν)) =
        formalDetuning A c₀ * Ring.inverse (formalClock D (A.clockExpression 0)) := by
  let P := leafPresentation X ν hν
  let r : Fin P.count := ⟨X.baseRooms.size ν + 1 + (mixedDetuningNode A c₀).val,
    by dsimp [P, MixedSepChargeRooms.presentation]; omega⟩
  have hL := unitL_data X ν hν
  have hH := unitH_data X ν hν
  have hR : P.SmallAnalytic (fun y => y.1 r) := sa_coord P _
  have hfun : mixedSepDelta X.baseData c₀ (X.baseRooms.size ν) = fun y =>
      y.1 r * clockUnitH X.baseData c₀ (X.baseRooms.size ν) y *
        (clockUnitL X.baseData (X.baseRooms.size ν) y)⁻¹ := by
    funext y
    unfold mixedSepDelta clockUnitL clockUnitH
    simp only [div_eq_mul_inv, mul_inv_rev]
    dsimp [r]
    ring <;> rfl
  have hsa := sa_mul P (sa_mul P hR hH.1) hL.2.1
  refine ⟨hfun.symm ▸ hsa, ?_⟩
  let U := P.flagEvaluation (clockUnitL X.baseData (X.baseRooms.size ν))
  let V := P.flagEvaluation (clockUnitH X.baseData c₀ (X.baseRooms.size ν))
  let R := P.flagEvaluation (fun y => y.1 r)
  have heval : P.flagEvaluation (mixedSepDelta X.baseData c₀ (X.baseRooms.size ν)) = R * V * Ring.inverse U := by
    rw [hfun, P.flagEvaluation_mul (sa_mul P hR hH.1) hL.2.1,
      P.flagEvaluation_mul hR hH.1, hL.2.2.2]
  have hscale : formalScale D (mixedLeadNode A) * R = formalScale D (mixedDetuningNode A c₀) := by
    have hslot : P.flagEvaluation (fun y => y.1 r) =
        flagMonomial m (F.coefficient (mixedLeadNode A) - F.coefficient (mixedDetuningNode A c₀)) *
          flagConstant m (fun t =>
            (Real.exp (D.background t (mixedDetuningNode A c₀) - D.background t (mixedLeadNode A)) : ℂ)) :=
      slot_ratioL X ν hν _ X.detuning_lead
    change formalScale D (mixedLeadNode A) * P.flagEvaluation (fun y => y.1 r) =
      formalScale D (mixedDetuningNode A c₀)
    rw [hslot]
    exact formal_ratio _ _
  have hcan : U * Ring.inverse U = 1 := by
    rw [← hL.2.2.2]
    exact hL.2.2.1
  have hLscale : formalScale D (mixedLeadNode A) * U = formalClock D (A.clockExpression 0) :=
    unitL_scale X ν hν
  have hprod : P.flagEvaluation (mixedSepDelta X.baseData c₀ (X.baseRooms.size ν)) *
      formalClock D (A.clockExpression 0) = formalDetuning A c₀ := by
    rw [heval, ← hLscale]
    calc
      _ = (formalScale D (mixedLeadNode A) * R) * V * (U * Ring.inverse U) := by ring
      _ = formalScale D (mixedDetuningNode A c₀) * V := by rw [hscale, hcan, mul_one]
      _ = _ := unitH_scale X ν hν
  calc
    _ = P.flagEvaluation (mixedSepDelta X.baseData c₀ (X.baseRooms.size ν)) *
      (formalClock D (A.clockExpression 0) * Ring.inverse (formalClock D (A.clockExpression 0))) := by
      rw [Ring.mul_inverse_cancel _ (formal_clock_units X ν hν).1, mul_one]
    _ = _ := by rw [← mul_assoc, hprod]

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
