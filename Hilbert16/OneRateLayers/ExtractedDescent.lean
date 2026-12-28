import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ExponentInsertNeg
import Hilbert16.OneRateLayers.Pending.FlagConstantZero
import Hilbert16.OneRateLayers.Pending.LayerClockPrimary
import Hilbert16.OneRateLayers.Pending.LayerJetGermAnalytic
import Hilbert16.OneRateLayers.Pending.OrdinaryAnalytic
import Hilbert16.OneRateLayers.Pending.PrimaryFormalPositive
import Hilbert16.OneRateLayers.Pending.PrimaryFormalUnit
import Hilbert16.OneRateLayers.Pending.RetestAdd
import Hilbert16.OneRateLayers.Pending.RetestApply
import Hilbert16.OneRateLayers.Pending.RetestBoundedArguments
import Hilbert16.OneRateLayers.Pending.RetestConstant
import Hilbert16.OneRateLayers.Pending.RetestInverse
import Hilbert16.OneRateLayers.Pending.RetestMonomial
import Hilbert16.OneRateLayers.Pending.RetestMul
import Hilbert16.OneRateLayers.Pending.RetestPrimaryClock
import Hilbert16.OneRateLayers.Pending.RetestReindex
import Hilbert16.OneRateLayers.Pending.RetestScaleRow
import Hilbert16.OneRateLayers.Pending.RetestTriple
import Hilbert16.OneRateLayers.RetestGerm
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Coefficient descent of the layer extraction along retests

A retest keeps the exact affine clock formula, the logarithm formulas of the
participating nodes, their backgrounds and the bounded kernel arguments. The
finite Taylor transport is additive and multiplicative, moves shift monomials
to their inserted exponents and fixes every ordinary germ that agrees along
the retest. Hence it carries the formal clock, the formal layer exponential and
the formal inverse clock of the old substitution to those of the new one, and
the extracted triple series to the extracted triple series.

Source: `07-regular.tex:643–679`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

/-- The retest transport as an additive map. -/
def retestTransportAddHom (R : RetestCoordinates D D') (sign : Bool) :
    FlagArray m n b →+ FlagArray m' n' b' where
  toFun := retestTransport R sign
  map_zero' := by
    have h := retestTransport_add R sign 0 0
    rw [add_zero] at h
    have h' := h.symm
    simpa using h'
  map_add' := retestTransport_add R sign

theorem retestTransportAddHom_apply (R : RetestCoordinates D D') (sign : Bool) (a : FlagArray m n b) :
    retestTransportAddHom R sign a = retestTransport R sign a := rfl

/-- The formal scale of a dependent node is transported to the formal scale of its new node. -/
theorem retestTransport_formalScale (R : RetestCoordinates D D') (sign : Bool) (i : Fin m)
    (hi : i ∉ Set.range F.freeNode) (hi' : R.oldNode i ∉ Set.range F'.freeNode) :
    retestTransport R sign (formalScale D i) = formalScale D' (R.oldNode i) := by
  obtain ⟨hrow, hbg⟩ := retest_scale_row R i hi hi'
  have hga : AnalyticAt ℝ (fun t => (Real.exp (D.background t i) : ℂ)) b := by
    have h1 : AnalyticAt ℝ (fun t => D.background t i) b :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).analyticAt _).comp
        (D.background_analytic b D.ordinary_contains)
    simpa using (analyticAt_ofReal_exp h1 1).2
  have hga' : AnalyticAt ℝ (fun t => (Real.exp (D'.background t (R.oldNode i)) : ℂ)) b' := by
    have h1 : AnalyticAt ℝ (fun t => D'.background t (R.oldNode i)) b' :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m' => ℝ) (R.oldNode i)).analyticAt _).comp
        (D'.background_analytic b' D'.ordinary_contains)
    simpa using (analyticAt_ofReal_exp h1 1).2
  unfold formalScale
  rw [retestTransport_mul, retestTransport_monomial, exponentCoordinates_insert_neg, ← hrow,
    retestTransport_flagConstant R sign hga hga' (fun x hx => by rw [hbg x hx])]

/-- A retest carries the formal primary clock to the formal primary clock. -/
theorem retestTransport_formalClock {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {A : PrimitiveFlagMap model D} {A' : PrimitiveFlagMap model D'} (R : PrimitiveRetest A A')
    (sign : Bool) (j : Fin 2) {r : Fin A.primaryCount} {r' : Fin A'.primaryCount}
    (hr : A.clockExpression j = .primary r) (hr' : A'.clockExpression j = .primary r') :
    retestTransport R.toRetestCoordinates sign (formalClock D (A.clockExpression j)) =
      formalClock D' (A'.clockExpression j) := by
  obtain ⟨hc, ho⟩ := retest_primary_clock R j hr hr'
  rw [hr, hr']
  simp only [formalClock]
  rw [retestTransport_add]
  congr 1
  · rw [← retestTransportAddHom_apply, map_sum]
    have hre := sum_retest_reindex R.toRetestCoordinates
      (fun s G => flagConstant m' (b := b') (fun _ => (s : ℂ)) * G)
      (fun x => by simp only [Complex.ofReal_zero, flagConstant_zero, zero_mul])
      (A.primary r).coefficient (fun j' => formalScale D' j')
    rw [hc, hre]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [retestTransportAddHom_apply, retestTransport_mul, retestTransport_constant]
    by_cases hci : (A.primary r).coefficient i = 0
    · simp only [hci, Complex.ofReal_zero, flagConstant_zero, zero_mul]
    · have hi := (A.primary r).primary_logs i hci
      have hi' : R.oldNode i ∉ Set.range F'.freeNode := by
        apply (A'.primary r').primary_logs
        rw [hc, R.exponent_coordinates]
        exact hci
      rw [retestTransport_formalScale R.toRetestCoordinates sign i hi hi']
  · exact retestTransport_flagConstant R.toRetestCoordinates sign
      (analyticAt_ofReal_exp ((A.primary r).ordinary.analytic b D.ordinary_contains) 1).1
      (analyticAt_ofReal_exp ((A'.primary r').ordinary.analytic b' D'.ordinary_contains) 1).1
      (fun x hx => by rw [ho x hx])

/-- A retest carries the formal layer exponential of a primary clock to that of the new clock. -/
theorem retestTransport_formalDecay {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {A : PrimitiveFlagMap model D} {A' : PrimitiveFlagMap model D'} (R : PrimitiveRetest A A')
    (sign : Bool) (j : Fin 2) {r : Fin A.primaryCount} {r' : Fin A'.primaryCount}
    (hr : A.clockExpression j = .primary r) (hr' : A'.clockExpression j = .primary r') :
    retestTransport R.toRetestCoordinates sign (formalDecay D (A.clockExpression j)) =
      formalDecay D' (A'.clockExpression j) := by
  obtain ⟨hc, ho⟩ := retest_primary_clock R j hr hr'
  rw [hr, hr']
  simp only [formalDecay]
  have hg : AnalyticAt ℝ (fun t => (Real.exp (-(A.primary r).ordinary.value t) : ℂ)) b := by
    simpa using (analyticAt_ofReal_exp ((A.primary r).ordinary.analytic b D.ordinary_contains) (-1)).2
  have hg' : AnalyticAt ℝ (fun t => (Real.exp (-(A'.primary r').ordinary.value t) : ℂ)) b' := by
    simpa using
      (analyticAt_ofReal_exp ((A'.primary r').ordinary.analytic b' D'.ordinary_contains) (-1)).2
  rw [retestTransport_mul, retestTransport_monomial, ← hc,
    retestTransport_flagConstant R.toRetestCoordinates sign hg hg' (fun x hx => by rw [ho x hx])]

/-- Coefficient descent of the layer extraction: the finite Taylor transport
along a retest of the old extracted array is the new extracted array, on both
lateral sides. Source: `07-regular.tex:643–679`. -/
theorem layerExtracted_retest {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    (X : LayerChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : LayerCertificate K S)
    (hC : B.Compatible C) {A : PrimitiveFlagMap (.layer S C) D}
    {A' : PrimitiveFlagMap (.layer S C) D'} (Rt : PrimitiveRetest A A') (word : List (Fin a))
    (sign : Bool) :
    retestTransport Rt.toRetestCoordinates sign (layerExtractedArray X C A word sign) =
      layerExtractedArray X C A' word sign := by
  obtain ⟨r, hr⟩ := layer_clock_primary A
  obtain ⟨r', hr'⟩ := layer_clock_primary A'
  obtain ⟨hζ, hQ⟩ := primary_formal_positive A 0 hr
  obtain ⟨hu, hy⟩ := primary_formalClock_unit A 0 hr
  simp only [layerExtractedArray]
  rw [retestTransport_tripleSubstitution _ sign _
      (fun i l j => ordinaryGermAt b' fun t => layerJetCoefficient C word X.coefficient (i + l) l j
        (layerBoundedArguments C (A'.boundedArguments t))) _ _ _ hζ hQ hy ?_,
    retestTransport_mul, retestTransport_formalClock Rt sign 0 hr hr',
    retestTransport_formalDecay Rt sign 0 hr hr', retestTransport_ringInverse _ sign _ hu,
    retestTransport_formalClock Rt sign 0 hr hr']
  intro i l j
  exact retestTransport_flagConstant Rt.toRetestCoordinates sign
    (layerJetGerm_analytic X C hC A word _ _ _) (layerJetGerm_analytic X C hC A' word _ _ _)
    (fun x hx => by rw [retest_boundedArguments Rt x hx])

end Hilbert16.OneRateLayers
