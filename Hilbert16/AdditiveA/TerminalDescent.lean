import Hilbert16.AdditiveA.Pending.FlagConstantOne
import Hilbert16.AdditiveA.Pending.GermSumTransport
import Hilbert16.AdditiveA.Pending.GrowthTransport
import Hilbert16.AdditiveA.Pending.InsertionSmul
import Hilbert16.AdditiveA.Pending.RetestClockKind
import Hilbert16.AdditiveA.Pending.RetestLead
import Hilbert16.AdditiveA.Pending.RetestOrdinaryClock
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ExtractedDescent
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.Pending.ExponentInsertNeg
import Hilbert16.OneRateLayers.Pending.FlagConstantZero
import Hilbert16.OneRateLayers.Pending.RetestAdd
import Hilbert16.OneRateLayers.Pending.RetestConstant
import Hilbert16.OneRateLayers.Pending.RetestMonomial
import Hilbert16.OneRateLayers.Pending.RetestMul
import Hilbert16.OneRateLayers.Pending.RetestReindex
import Hilbert16.OneRateLayers.Pending.RetestScaleRow
import Hilbert16.OneRateLayers.RetestGerm
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.HomogeneousTaylor
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-!
# Coefficient descent of the additive terminal arrays along retests

A retest keeps the exact affine formula of each clock, its leading node and
coefficient, the logarithm formulas and backgrounds of the participating
nodes, the bounded kernel arguments and the value of a bounded inner clock.
The finite Taylor transport is a ring homomorphism that commutes with summable
germ sums and fixes every ordinary germ agreeing along the retest. Hence it
carries the charge shift, the rational powers and logarithms of both clocks and
every small argument of the old substitution to those of the new one, and the
terminal array built from the same coefficient data to the terminal array.

Source: `06-additive.tex:1713–1748`; `08-mixed.tex:1426–1469`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

/-- The retest transport as a ring homomorphism. -/
def retestTransportHom (R : RetestCoordinates D D') (sign : Bool) :
    FlagArray m n b →+* FlagArray m' n' b' where
  toFun := retestTransport R sign
  map_one' := by
    have h := retestTransport_constant R sign 1
    rw [flagConstant_one, flagConstant_one] at h
    exact h
  map_mul' := retestTransport_mul R sign
  map_zero' := (retestTransportAddHom R sign).map_zero
  map_add' := retestTransport_add R sign

theorem retestTransportHom_apply (R : RetestCoordinates D D') (sign : Bool) (x : FlagArray m n b) :
    retestTransportHom R sign x = retestTransport R sign x := rfl

/-- Complexified real analytic functions are analytic. -/
theorem analyticAt_ofReal_comp {g : Space n → ℝ} (hg : AnalyticAt ℝ g b) :
    AnalyticAt ℝ (fun t => (g t : ℂ)) b :=
  (Complex.ofRealCLM.analyticAt _).comp hg

/-- One coordinate of the chart background is analytic at the limiting point. -/
theorem background_analyticAt (D : RealFlagCoordinates F n b) (i : Fin m) :
    AnalyticAt ℝ (fun t => D.background t i) b :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).analyticAt _).comp
    (D.background_analytic b D.ordinary_contains)

/-- The transport of a constant power series in a summable variable. -/
theorem retestTransport_constantSeries (R : RetestCoordinates D D') (sign : Bool) (c : ℕ → ℂ)
    (x : FlagArray m n b) (hx : ArraySummable fun j : ℕ => x ^ j) :
    retestTransport R sign (constantSeries c x) = constantSeries c (retestTransport R sign x) := by
  unfold constantSeries
  rw [retestTransport_germSum R sign _ (fun j => ordinaryGermAt b' fun _ => c j) _ hx
    (fun j => retestTransport_constant R sign (c j))]
  congr 1
  funext j
  exact map_pow (retestTransportHom R sign) x j

/-- A germ sum is the unit-weighted sum of its germ multiples. -/
theorem germSum_eq_weighted {ι : Type*} (c : ι → ComplexOrdinaryGerm b) (M : ι → FlagArray m n b) :
    germSum c M = germSum (fun _ => 1) fun i => CoefficientArray.constantHom m _ (c i) * M i := by
  unfold germSum
  congr 1
  funext ν
  refine finsum_congr fun i => ?_
  rw [Retest.CoefficientArray.coeff_constantHom_mul, one_mul]

/-- The retest transport commutes with a germ sum whose weighted family is summable. -/
theorem retestTransport_germSum_weighted (R : RetestCoordinates D D') (sign : Bool) {ι : Type*}
    (c : ι → ComplexOrdinaryGerm b) (c' : ι → ComplexOrdinaryGerm b')
    (M : ι → FlagArray m n b)
    (hM : ArraySummable fun i => CoefficientArray.constantHom m _ (c i) * M i)
    (hc : ∀ i, retestTransport R sign (CoefficientArray.constantHom m _ (c i)) =
      CoefficientArray.constantHom m' _ (c' i)) :
    retestTransport R sign (germSum c M) = germSum c' fun i => retestTransport R sign (M i) := by
  have h1 : ∀ _ : ι, retestTransport R sign (CoefficientArray.constantHom m _ (1 : ComplexOrdinaryGerm b)) =
      CoefficientArray.constantHom m' _ (1 : ComplexOrdinaryGerm b') := fun _ => by
    rw [map_one, map_one]
    exact map_one (retestTransportHom R sign)
  rw [germSum_eq_weighted, retestTransport_germSum R sign _ _ _ hM h1, germSum_eq_weighted c']
  congr 1
  funext i
  rw [retestTransport_mul, hc]

variable {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {A : PrimitiveFlagMap model D} {A' : PrimitiveFlagMap model D'}

/-- The leading node of a primary clock is a dependent node, also after a retest. -/
theorem retest_lead_dependent (R : PrimitiveRetest A A') (j : Fin 2) {r : Fin A.primaryCount}
    {r' : Fin A'.primaryCount} (hr : A.clockExpression j = .primary r)
    (hr' : A'.clockExpression j = .primary r') :
    0 < (A.primary r).coefficient (primaryLead (A.primary r)) ∧
      primaryLead (A.primary r) ∉ Set.range F.freeNode ∧
      R.oldNode (primaryLead (A.primary r)) ∉ Set.range F'.freeNode := by
  obtain ⟨hlead, hcoef⟩ := retest_primaryLead R j hr hr'
  have hpos : 0 < (A.primary r).coefficient (primaryLead (A.primary r)) :=
    (Classical.choose_spec (A.primary r).positive_leading).1
  refine ⟨hpos, (A.primary r).primary_logs _ hpos.ne', ?_⟩
  rw [← hlead]
  exact (A'.primary r').primary_logs _ (by rw [hcoef]; exact hpos.ne')

/-- The transport of the reciprocal leading term of a primary clock. -/
theorem retestTransport_primaryLeadInverse (R : PrimitiveRetest A A') (sign : Bool) (j : Fin 2)
    {r : Fin A.primaryCount} {r' : Fin A'.primaryCount} (hr : A.clockExpression j = .primary r)
    (hr' : A'.clockExpression j = .primary r') :
    retestTransport R.toRetestCoordinates sign (primaryLeadInverse D (A.primary r)) =
      primaryLeadInverse D' (A'.primary r') := by
  obtain ⟨hlead, hcoef⟩ := retest_primaryLead R j hr hr'
  obtain ⟨-, hi, hi'⟩ := retest_lead_dependent R j hr hr'
  obtain ⟨hrow, hbg⟩ := retest_scale_row R.toRetestCoordinates _ hi hi'
  unfold primaryLeadInverse
  rw [retestTransport_mul, retestTransport_mul, retestTransport_constant, retestTransport_monomial,
    ← hrow, hcoef, hlead]
  congr 1
  exact retestTransport_flagConstant R.toRetestCoordinates sign
    (analyticAt_ofReal_comp (background_analyticAt D _).neg.rexp')
    (analyticAt_ofReal_comp (background_analyticAt D' _).neg.rexp')
    (fun x hx => by rw [hbg x hx])

/-- The transport of the unit part of a primary clock. -/
theorem retestTransport_primaryUnitPart (R : PrimitiveRetest A A') (sign : Bool) (j : Fin 2)
    {r : Fin A.primaryCount} {r' : Fin A'.primaryCount} (hr : A.clockExpression j = .primary r)
    (hr' : A'.clockExpression j = .primary r') :
    retestTransport R.toRetestCoordinates sign (primaryUnitPart D (A.primary r)) =
      primaryUnitPart D' (A'.primary r') := by
  have hc := retestTransport_formalClock R sign j hr hr'
  rw [hr, hr'] at hc
  have hc' : retestTransport R.toRetestCoordinates sign (primaryFormal D (A.primary r)) =
      primaryFormal D' (A'.primary r') := hc
  rw [← retestTransportHom_apply]
  unfold primaryUnitPart
  rw [map_sub, map_mul, map_one, retestTransportHom_apply, retestTransportHom_apply, hc',
    retestTransport_primaryLeadInverse R sign j hr hr']

/-- The transport of a rational power of a primary clock. -/
theorem retestTransport_formalClockPower_primary (R : PrimitiveRetest A A') (sign : Bool)
    (j : Fin 2) {r : Fin A.primaryCount} {r' : Fin A'.primaryCount}
    (hr : A.clockExpression j = .primary r) (hr' : A'.clockExpression j = .primary r') (α : ℝ)
    (hΘ : ArraySummable fun i : ℕ => primaryUnitPart D (A.primary r) ^ i) :
    retestTransport R.toRetestCoordinates sign (formalClockPower D α (A.clockExpression j)) =
      formalClockPower D' α (A'.clockExpression j) := by
  obtain ⟨hlead, hcoef⟩ := retest_primaryLead R j hr hr'
  obtain ⟨hpos, hi, hi'⟩ := retest_lead_dependent R j hr hr'
  obtain ⟨hrow, hbg⟩ := retest_scale_row R.toRetestCoordinates _ hi hi'
  rw [hr, hr']
  simp only [formalClockPower]
  rw [retestTransport_mul, retestTransport_mul, retestTransport_monomial,
    exponentCoordinates_insert_neg, retest_insertion_smul, ← hrow,
    retestTransport_constantSeries _ sign _ _ hΘ, retestTransport_primaryUnitPart R sign j hr hr',
    hcoef, hlead]
  congr 2
  exact retestTransport_flagConstant R.toRetestCoordinates sign
    (analyticAt_ofReal_comp (analyticAt_const.mul (analyticAt_const.add (background_analyticAt D _))).rexp')
    (analyticAt_ofReal_comp (analyticAt_const.mul (analyticAt_const.add (background_analyticAt D' _))).rexp')
    (fun x hx => by rw [hbg x hx])

/-- The transport of a rational power of a bounded clock. -/
theorem retestTransport_formalClockPower_ordinary (R : PrimitiveRetest A A') (sign : Bool)
    (j : Fin 2) {v : BoundedOrdinaryInput D.ordinaryDomain}
    {v' : BoundedOrdinaryInput D'.ordinaryDomain}
    (hv : A.clockExpression j = .ordinary v) (hv' : A'.clockExpression j = .ordinary v') (α : ℝ)
    (hpos : 0 < v.value b) (hpos' : 0 < v'.value b') :
    retestTransport R.toRetestCoordinates sign (formalClockPower D α (A.clockExpression j)) =
      formalClockPower D' α (A'.clockExpression j) := by
  rw [hv, hv']
  exact retestTransport_flagConstant R.toRetestCoordinates sign
    (analyticAt_ofReal_comp (analyticAt_const.mul ((analyticAt_log hpos).comp (v.analytic b D.ordinary_contains))).rexp')
    (analyticAt_ofReal_comp (analyticAt_const.mul ((analyticAt_log hpos').comp (v'.analytic b' D'.ordinary_contains))).rexp')
    (fun x hx => by rw [retest_ordinary_clock R j hv hv' x hx])

/-- The transport of the formal logarithm of a primary clock. -/
theorem retestTransport_formalClockLog_primary (R : PrimitiveRetest A A') (sign : Bool)
    (j : Fin 2) {r : Fin A.primaryCount} {r' : Fin A'.primaryCount}
    (hr : A.clockExpression j = .primary r) (hr' : A'.clockExpression j = .primary r')
    (hΘ : ArraySummable fun i : ℕ => primaryUnitPart D (A.primary r) ^ i) :
    retestTransport R.toRetestCoordinates sign (formalClockLog D (A.clockExpression j)) =
      formalClockLog D' (A'.clockExpression j) := by
  obtain ⟨hlead, hcoef⟩ := retest_primaryLead R j hr hr'
  obtain ⟨hpos, hi, hi'⟩ := retest_lead_dependent R j hr hr'
  obtain ⟨hrow, hbg⟩ := retest_scale_row R.toRetestCoordinates _ hi hi'
  rw [hr, hr']
  simp only [formalClockLog]
  rw [retestTransport_add, retestTransport_add, retestTransport_constantSeries _ sign _ _ hΘ,
    retestTransport_primaryUnitPart R sign j hr hr', hcoef, hlead]
  congr 2
  · exact retestTransport_flagConstant R.toRetestCoordinates sign
      (analyticAt_ofReal_comp (analyticAt_const.add (background_analyticAt D _)))
      (analyticAt_ofReal_comp (analyticAt_const.add (background_analyticAt D' _)))
      (fun x hx => by rw [hbg x hx])
  · rw [← retestTransportAddHom_apply, map_sum, hrow]
    have hre := sum_retest_reindex R.toRetestCoordinates
      (fun s G => flagConstant m' (b := b') (fun _ => (s : ℂ)) * G)
      (fun x => by simp only [Complex.ofReal_zero, flagConstant_zero, zero_mul])
      (F.coefficient (primaryLead (A.primary r))) (fun j' => formalScale D' j')
    rw [hre]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [retestTransportAddHom_apply, retestTransport_mul, retestTransport_constant]
    by_cases hcl : F.coefficient (primaryLead (A.primary r)) l = 0
    · simp only [hcl, Complex.ofReal_zero, flagConstant_zero, zero_mul]
    · have hl := (A.primary r).polynomial_logs _ hpos.ne' l hcl
      have hl' : R.oldNode l ∉ Set.range F'.freeNode := by
        apply (A'.primary r').polynomial_logs (primaryLead (A'.primary r'))
          (by rw [hcoef]; exact hpos.ne')
        rw [hlead, hrow, R.exponent_coordinates]
        exact hcl
      rw [retestTransport_formalScale R.toRetestCoordinates sign l hl hl']

/-- The transport of the formal logarithm of a bounded clock. -/
theorem retestTransport_formalClockLog_ordinary (R : PrimitiveRetest A A') (sign : Bool)
    (j : Fin 2) {v : BoundedOrdinaryInput D.ordinaryDomain}
    {v' : BoundedOrdinaryInput D'.ordinaryDomain}
    (hv : A.clockExpression j = .ordinary v) (hv' : A'.clockExpression j = .ordinary v')
    (hpos : 0 < v.value b) (hpos' : 0 < v'.value b') :
    retestTransport R.toRetestCoordinates sign (formalClockLog D (A.clockExpression j)) =
      formalClockLog D' (A'.clockExpression j) := by
  rw [hv, hv']
  exact retestTransport_flagConstant R.toRetestCoordinates sign
    (analyticAt_ofReal_comp ((analyticAt_log hpos).comp (v.analytic b D.ordinary_contains)))
    (analyticAt_ofReal_comp ((analyticAt_log hpos').comp (v'.analytic b' D'.ordinary_contains)))
    (fun x hx => by rw [retest_ordinary_clock R j hv hv' x hx])

/-- The transport of the formal exponential of a bounded clock. -/
theorem retestTransport_formalGrowth_ordinary (R : PrimitiveRetest A A') (sign : Bool)
    (j : Fin 2) {v : BoundedOrdinaryInput D.ordinaryDomain}
    {v' : BoundedOrdinaryInput D'.ordinaryDomain}
    (hv : A.clockExpression j = .ordinary v) (hv' : A'.clockExpression j = .ordinary v') :
    retestTransport R.toRetestCoordinates sign (formalGrowth D (A.clockExpression j)) =
      formalGrowth D' (A'.clockExpression j) := by
  rw [hv, hv']
  exact retestTransport_flagConstant R.toRetestCoordinates sign
    (analyticAt_ofReal_comp (v.analytic b D.ordinary_contains).rexp')
    (analyticAt_ofReal_comp (v'.analytic b' D'.ordinary_contains).rexp')
    (fun x hx => by rw [retest_ordinary_clock R j hv hv' x hx])

/-- The outer clock of a damped additive substitution is primary. -/
theorem additiveA_outer_primary {S : AdditiveASpec} {C : AdditiveACertificate K S}
    (A : PrimitiveFlagMap (.additiveA S C) D) : ∃ r, A.clockExpression 1 = .primary r := by
  obtain ⟨h1, -⟩ := A.large_clock_regime
  revert h1
  cases A.clockExpression 1 with
  | primary r => exact fun _ => ⟨r, rfl⟩
  | ordinary v => exact fun h1 => h1.elim

end Hilbert16.AdditiveA
