import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.SourcePlanKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.CompactComplexExtension
import Hilbert16.OneRateLayers.Pending.FlagChartExtensionExists
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageAnalytic
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageOpen
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The chart, raw jet and request plans of an additive charge dispersal

Along an admitted flag substitution write the outer clock as `Q = Q₀ (1 + Θ_Q)`
with `Q₀ = A₀ Z_i` for its leading node `i`, and a large inner clock as
`q = q₀ (1 + Θ_q)` with `q₀ = A₁ Z_l`; let `s = σ(i)` be the first index of
`h_Q = Q₀⁻¹` and `r ≥ s` that of `log (Q₀ / q₀)` (`r = s` for a bounded inner
clock), and `p₀ = min (l, r) ≤ s`. Up to band `i` the raw functions are the
holomorphic word jets; at the `i` fringe the finite charge expansion is taken to a
large fixed charge with the charge factor kept as its exact affine shift, the
optimal order in `Q⁻¹` and the outer anchor frozen on fixed-factor bins of
`|Q₀|`; later bands Taylor-extract the small arguments whose first index is
current. The anchor retires at `p₀` (optimal `q⁻¹` series of the inner kernels
when `l ≤ r`; positive-profile Taylor expansion and infinite-anchor jets at
`r = s` otherwise), the optimal `Q⁻¹` variable at `s`, the optimal `q⁻¹`
variable at `σ(l)`. Every transition pays its exponential budget on its owning
fringe, the support is iterated left-finite and the leaves are the canonical
terminal coefficients.

Source: `06-additive.tex:1209–1434` (dispersal and retirement), `:1436–1587`
(source precision and independent derivatives), `:1588–1748` (uniformity and
canonical terminal germs); `07-regular.tex:433–641` (the one-clock pattern).
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology BigOperators

section Helpers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-! ### Primary outer clock and positive node count -/

/-- The outer clock of an admitted flag substitution of an additive model is a
primary combination. -/
theorem additiveMap_outer_isPrimary (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) : (G.clockExpression 1).IsPrimary := by
  have hreg := G.large_clock_regime
  cases model with
  | additiveA _ _ => exact hreg.1
  | additiveB _ _ => exact hreg.1
  | layer _ _ => cases hmodel
  | stable _ _ => cases hmodel
  | mixed _ _ => cases hmodel

theorem additiveMap_exists_outer_primary (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) :
    ∃ r : Fin G.primaryCount, G.clockExpression 1 = .primary r := by
  have hprim := additiveMap_outer_isPrimary hmodel G
  cases hc : G.clockExpression 1 with
  | primary r => exact ⟨r, rfl⟩
  | ordinary _ =>
    rw [hc] at hprim
    exact False.elim hprim

/-- The index of the primary combination of the outer clock of an additive flag map. -/
def additiveOuterPrimaryIndex (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) : Fin G.primaryCount :=
  (additiveMap_exists_outer_primary hmodel G).choose

theorem additiveMap_clockExpression_one (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) :
    G.clockExpression 1 = .primary (additiveOuterPrimaryIndex hmodel G) :=
  (additiveMap_exists_outer_primary hmodel G).choose_spec

/-- An admitted flag substitution of an additive model has at least one flag node. -/
theorem additiveMap_nodes_pos (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) : 0 < m := by
  obtain ⟨i, -⟩ := (G.primary (additiveOuterPrimaryIndex hmodel G)).positive_leading
  exact Nat.zero_lt_of_lt i.isLt

/-- The leading node of the outer clock of an additive flag map. -/
def additiveOuterLeadNode (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) : Fin m :=
  primaryLead (G.primary (additiveOuterPrimaryIndex hmodel G))

/-- The leading coefficient of the outer clock of an additive flag map. -/
def additiveOuterLeadCoeff (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) : ℝ :=
  (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient (additiveOuterLeadNode hmodel G)

theorem additiveOuterLeadCoeff_pos (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) : 0 < additiveOuterLeadCoeff hmodel G :=
  (Classical.choose_spec (G.primary (additiveOuterPrimaryIndex hmodel G)).positive_leading).1

/-! ### Real room, clock room and analyticity of terminal coefficients -/

/-- A real point of `D.domain` with prescribed ordinary part `t ∈ D.ordinaryDomain`,
obtained by pairing `t` with the free part of the first reference anchor. -/
def chartPointWithOrdinary (D : RealFlagCoordinates F n b) (t : Space n) :
    Space (n + k) :=
  Fin.append t (fun j => D.reference 0 (Fin.natAdd n j))

theorem chartPointWithOrdinary_ordinary (D : RealFlagCoordinates F n b) (t : Space n) :
    (fun j => chartPointWithOrdinary D t (Fin.castAdd k j)) = t := by
  funext j
  simp [chartPointWithOrdinary]

theorem chartPointWithOrdinary_mem_domain {t : Space n} (ht : t ∈ D.ordinaryDomain) :
    chartPointWithOrdinary D t ∈ D.domain := by
  refine ⟨?_, ?_⟩
  · rw [chartPointWithOrdinary_ordinary]
    exact ht
  · change (fun j => Fin.append t (fun l => D.reference 0 (Fin.natAdd n l)) (Fin.natAdd n j)) ∈
      D.freeDomain
    simpa only [Fin.append_right] using D.reference_free 0

/-- For every real ordinary point in `D.ordinaryDomain`, the complexified bounded
arguments of an admitted flag map lie in the complex bounded room of the charge data. -/
theorem boundedArguments_mem_room (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {t : Space n} (ht : t ∈ D.ordinaryDomain) :
    complexify (G.boundedArguments t) ∈ X.room := by
  let x := chartPointWithOrdinary D t
  have hx : x ∈ D.domain := chartPointWithOrdinary_mem_domain ht
  have hid := G.bounded_identity x hx
  rw [chartPointWithOrdinary_ordinary] at hid
  rw [← hid]
  exact X.real_room (G.arguments x) (G.admitted x hx)

/-- At the germ point `b`, the complexified bounded arguments lie in `X.room`. -/
theorem boundedArguments_germ_mem_room (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) :
    complexify (G.boundedArguments b) ∈ X.room :=
  boundedArguments_mem_room X G D.ordinary_contains

/-- At every real point of `D.domain`, the complexified values of the two clocks
lie in the lateral clock room of the charge data for both determinations. -/
theorem real_clocks_mem_clockRoom (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {x : Space (n + k)} (hx : x ∈ D.domain) (upper : Bool) :
    (((G.clockExpression 0).eval x : ℂ), ((G.clockExpression 1).eval x : ℂ)) ∈
      additiveAClockRoom X.threshold X.slope X.angle upper := by
  have h0 := G.clock_identity x hx 0
  have h1 := G.clock_identity x hx 1
  rw [← h0, ← h1]
  exact X.real_clocks (G.arguments x) (G.admitted x hx) upper

/-- When the inner clock is a bounded ordinary input `v`, its value on
`D.ordinaryDomain` exceeds `X.threshold` and lies in `additiveInnerRoom`. -/
theorem ordinary_innerClock_mem_innerRoom (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hv : G.clockExpression 0 = .ordinary v) {t : Space n} (ht : t ∈ D.ordinaryDomain) :
    X.threshold < v.value t ∧ 0 < v.value t ∧
      ∀ upper : Bool, (v.value t : ℂ) ∈ additiveInnerRoom X.threshold X.angle upper := by
  let x := chartPointWithOrdinary D t
  have hx : x ∈ D.domain := chartPointWithOrdinary_mem_domain ht
  have hroom := real_clocks_mem_clockRoom X G hx true
  have heval : (G.clockExpression 0).eval x = v.value t := by
    rw [hv]
    simp [ClockExpression.eval, x, chartPointWithOrdinary_ordinary]
  rw [heval] at hroom
  have hthresh : X.threshold < v.value t := by
    simpa only [Complex.ofReal_re] using hroom.1
  have hpos : 0 < v.value t := lt_trans (lt_trans zero_lt_one X.threshold_large) hthresh
  refine ⟨hthresh, hpos, fun upper => ?_⟩
  have hroom' := real_clocks_mem_clockRoom X G hx upper
  rw [heval] at hroom'
  exact ⟨hroom'.1, hroom'.2.2.2.1⟩

def complexifySpaceCLM (d : ℕ) : Space d →L[ℝ] ComplexSpace d :=
  ContinuousLinearMap.pi fun j =>
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj j)

theorem complexifySpaceCLM_apply (d : ℕ) (y : Space d) :
    complexifySpaceCLM d y = complexify y := by
  funext j
  simp [complexifySpaceCLM, complexify]

/-- Analyticity of the canonical large terminal coefficient compositions on `D.ordinaryDomain`. -/
theorem additiveCharge_large_analytic (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool)
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (κ : Fin 7 → ℕ) {t : Space n} (ht : t ∈ D.ordinaryDomain) :
    AnalyticAt ℝ (fun s => X.terminal.large word sign n' π κ (G.boundedArguments s)) t := by
  classical
  unfold AdditiveChargeData.terminal
  dsimp only
  by_cases hcond : π ∈ X.prefactors word sign n' ∧ X.denominator ∣ κ 1 ∧ X.denominator ∣ κ 2
  · simp only [ite_eq_left hcond]
    have hformal : AnalyticAt ℂ
        (X.formal word sign n' π (κ 1 / X.denominator) (κ 2 / X.denominator)
          ![κ 0, κ 3, κ 4, κ 5, κ 6])
        (complexify (G.boundedArguments t)) :=
      X.formal_analytic word sign n' π (κ 1 / X.denominator) (κ 2 / X.denominator)
        ![κ 0, κ 3, κ 4, κ 5, κ 6] _ (boundedArguments_mem_room X G ht)
    have hformalR : AnalyticAt ℝ
        (X.formal word sign n' π (κ 1 / X.denominator) (κ 2 / X.denominator)
          ![κ 0, κ 3, κ 4, κ 5, κ 6])
        (complexify (G.boundedArguments t)) :=
      hformal.restrictScalars
    have hcomp1 : AnalyticAt ℝ
        (fun y : Space a =>
          X.formal word sign n' π (κ 1 / X.denominator) (κ 2 / X.denominator)
            ![κ 0, κ 3, κ 4, κ 5, κ 6] (complexify y))
        (G.boundedArguments t) := by
      have hclm := (complexifySpaceCLM a).analyticAt (G.boundedArguments t)
      rw [← complexifySpaceCLM_apply a (G.boundedArguments t)] at hformalR
      exact hformalR.comp hclm
    exact hcomp1.comp (G.bounded_analytic t ht)
  · simp only [ite_eq_right hcond]
    exact analyticAt_const

/-- Analyticity of the canonical bounded terminal coefficient compositions on `D.ordinaryDomain`. -/
theorem additiveCharge_bounded_analytic (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hv : G.clockExpression 0 = .ordinary v) (word : List (Fin a)) (sign : Bool)
    (n' : ℕ) (π : ℤ × ℕ) (κ : Fin 2 → ℕ) {t : Space n} (ht : t ∈ D.ordinaryDomain) :
    AnalyticAt ℝ
      (fun s => X.terminal.bounded word sign n' π κ (v.value s) (G.boundedArguments s)) t := by
  classical
  unfold AdditiveChargeData.terminal
  dsimp only
  by_cases hcond : π ∈ X.boundedPrefactors word sign n'
  · simp only [ite_eq_left hcond]
    have hmem : ((v.value t : ℂ), complexify (G.boundedArguments t)) ∈
        additiveInnerRoom X.threshold X.angle sign ×ˢ X.room :=
      ⟨(ordinary_innerClock_mem_innerRoom X G hv ht).2.2 sign,
        boundedArguments_mem_room X G ht⟩
    have hbf : AnalyticAt ℂ
        (fun p : ℂ × ComplexSpace a => X.boundedFormal word sign n' π κ p.1 p.2)
        ((v.value t : ℂ), complexify (G.boundedArguments t)) :=
      X.boundedFormal_analytic word sign n' π κ _ hmem
    have hbfR : AnalyticAt ℝ
        (fun p : ℂ × ComplexSpace a => X.boundedFormal word sign n' π κ p.1 p.2)
        ((v.value t : ℂ), complexify (G.boundedArguments t)) :=
      hbf.restrictScalars
    have hvC : AnalyticAt ℝ (fun s : Space n => (v.value s : ℂ)) t :=
      (Complex.ofRealCLM.analyticAt (v.value t)).comp (v.analytic t ht)
    have hbC : AnalyticAt ℝ (fun s : Space n => complexify (G.boundedArguments s)) t := by
      have hclm := ((complexifySpaceCLM a).analyticAt (G.boundedArguments t)).comp
        (G.bounded_analytic t ht)
      refine hclm.congr (Filter.Eventually.of_forall fun s => ?_)
      exact complexifySpaceCLM_apply a (G.boundedArguments s)
    exact AnalyticAt.comp
      (g := fun p : ℂ × ComplexSpace a => X.boundedFormal word sign n' π κ p.1 p.2)
      (f := fun s : Space n => ((v.value s : ℂ), complexify (G.boundedArguments s)))
      (x := t) hbfR (hvC.prod hbC)
  · simp only [ite_eq_right hcond]
    exact analyticAt_const

/-! ### Holomorphic extensions of ordinary functions and coefficient germs -/

/-- A real-analytic function on the chart's ordinary domain extends holomorphically
near the closed ordinary ball of a chart extension. -/
theorem nonempty_flagOrdinaryExtension_local (E : FlagChartExtension D) {f : Space n → ℝ}
    (hf : AnalyticOnNhd ℝ f D.ordinaryDomain) : Nonempty (FlagOrdinaryExtension E f) := by
  obtain ⟨W, V, hWopen, hKW, hVanalytic, hVreal⟩ :=
    exists_complexExtension_near_compact D.ordinary_open hf (isCompact_closedBall b E.radius)
      E.ball_inside
  exact ⟨{
    domain := W
    domain_open := hWopen
    ball_domain := fun t ht => hKW t (Metric.ball_subset_closedBall ht)
    value := V
    analytic := hVanalytic
    real_agreement := fun t ht => (hVreal t (hKW t (Metric.ball_subset_closedBall ht))).2
  }⟩

/-- Every complex-valued real-analytic ordinary germ has a holomorphic representative
near the germ point. -/
theorem nonempty_ordinaryCoefficient_local (c : ComplexOrdinaryGerm b) :
    Nonempty (OrdinaryCoefficient n b c) := by
  rcases c.property with ⟨f, hfgerm, hfan⟩
  have hfre : AnalyticAt ℝ (Complex.re ∘ f) b :=
    (Complex.reCLM.analyticAt _).comp hfan
  have hfim : AnalyticAt ℝ (Complex.im ∘ f) b :=
    (Complex.imCLM.analyticAt _).comp hfan
  have hparts : ∀ᶠ x in 𝓝 b,
      AnalyticAt ℝ (Complex.re ∘ f) x ∧ AnalyticAt ℝ (Complex.im ∘ f) x :=
    hfre.eventually_analyticAt.and hfim.eventually_analyticAt
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hparts
  let U : Set (Space n) := Metric.ball b r
  have hU : IsOpen U := Metric.isOpen_ball
  have hfr : AnalyticOnNhd ℝ (Complex.re ∘ f) U := fun x hx => (hball hx).1
  have hfi : AnalyticOnNhd ℝ (Complex.im ∘ f) U := fun x hx => (hball hx).2
  have hbU : b ∈ U := Metric.mem_ball_self hr
  have hKU : ({b} : Set (Space n)) ⊆ U := Set.singleton_subset_iff.mpr hbU
  obtain ⟨Wr, vr, hWro, hKWr, hvr, hvrreal⟩ :=
    exists_complexExtension_near_compact hU hfr
      (isCompact_singleton : IsCompact ({b} : Set (Space n))) hKU
  obtain ⟨Wi, vi, hWio, hKWi, hvi, hvireal⟩ :=
    exists_complexExtension_near_compact hU hfi
      (isCompact_singleton : IsCompact ({b} : Set (Space n))) hKU
  have hbWr : Hilbert16.ComplexExtension.realIntoComplex b ∈ Wr := hKWr b (by simp)
  have hbWi : Hilbert16.ComplexExtension.realIntoComplex b ∈ Wi := hKWi b (by simp)
  let W : Set (ComplexSpace n) := Wr ∩ Wi
  have hWo : IsOpen W := hWro.inter hWio
  have hbW : Hilbert16.ComplexExtension.realIntoComplex b ∈ W := ⟨hbWr, hbWi⟩
  let V : ComplexSpace n → ℂ := fun z => vr z + Complex.I * vi z
  have hV : AnalyticOnNhd ℂ V W := by
    intro z hz
    have hI : AnalyticAt ℂ (fun _ : ComplexSpace n => (Complex.I : ℂ)) z := analyticAt_const
    exact (hvr z hz.1).add (hI.mul (hvi z hz.2))
  have hVreal (x : Space n) (hx : Hilbert16.ComplexExtension.realIntoComplex x ∈ W) :
      V (Hilbert16.ComplexExtension.realIntoComplex x) = (f x : ℂ) := by
    have hre := (hvrreal x hx.1).2
    have him := (hvireal x hx.2).2
    change vr (Hilbert16.ComplexExtension.realIntoComplex x) +
      Complex.I * vi (Hilbert16.ComplexExtension.realIntoComplex x) = f x
    rw [hre, him, mul_comm]
    exact Complex.re_add_im (f x)
  have hcomplexify_cont :
      Continuous (Hilbert16.ComplexExtension.realIntoComplex : Space n → ComplexSpace n) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  have hWnear : ∀ᶠ x in 𝓝 b, Hilbert16.ComplexExtension.realIntoComplex x ∈ W :=
    hcomplexify_cont.continuousAt.eventually (hWo.mem_nhds hbW)
  have hVnear :
      (fun x : Space n => V (Hilbert16.ComplexExtension.realIntoComplex x)) =ᶠ[𝓝 b] f := by
    filter_upwards [hWnear] with x hx
    exact hVreal x hx
  refine ⟨⟨W, hWo, hbW, V, hV, ?_⟩⟩
  change ((fun t : Space n => V (Hilbert16.ComplexExtension.realIntoComplex t)) :
      Germ (𝓝 b) ℂ) = c.val
  exact (Germ.coe_eq.mpr hVnear).trans hfgerm

/-- A holomorphic representative of an ordinary coefficient germ, the zero
function for the zero germ. -/
def flagCoefficient_local (c : ComplexOrdinaryGerm b) : OrdinaryCoefficient n b c := by
  classical
  exact if h : c = 0 then
    { domain := univ
      domain_open := isOpen_univ
      contains_germ := mem_univ _
      value := fun _ => 0
      analytic := analyticOnNhd_const
      coefficient_germ := by rw [h]; rfl }
  else (nonempty_ordinaryCoefficient_local c).some

theorem flagCoefficient_local_value_of_eq_zero {c : ComplexOrdinaryGerm b} (h : c = 0) :
    (flagCoefficient_local c).value = fun _ => 0 := by
  unfold flagCoefficient_local
  rw [dite_eq_left h]

/-! ### Complex clocks and holomorphic chart data for additive flag maps -/

/-- The coefficient vector of a clock expression (zero for an ordinary clock). -/
def clockCoefficients_local {r : ℕ} {primary : Fin r → PrimaryCombination D} :
    ClockExpression D r primary → Space m
  | .primary i => (primary i).coefficient
  | .ordinary _ => 0

/-- The ordinary remainder of a clock expression. -/
def clockOrdinaryPart_local {r : ℕ} {primary : Fin r → PrimaryCombination D} :
    ClockExpression D r primary → Space n → ℝ
  | .primary i => (primary i).ordinary.value
  | .ordinary v => v.value

theorem analyticOnNhd_clockOrdinaryPart_local {r : ℕ}
    {primary : Fin r → PrimaryCombination D} (c : ClockExpression D r primary) :
    AnalyticOnNhd ℝ (clockOrdinaryPart_local c) D.ordinaryDomain := by
  cases c with
  | primary i => exact (primary i).ordinary.analytic
  | ordinary v => exact v.analytic

/-- The complex clock: the clock coefficients times the complex flag scales,
plus the holomorphic extension of the ordinary remainder. -/
def flagComplexClock_local (E : FlagChartExtension D) {r : ℕ}
    {primary : Fin r → PrimaryCombination D} (c : ClockExpression D r primary)
    (o : FlagOrdinaryExtension E (clockOrdinaryPart_local c)) (x : ComplexSpace (n + k)) : ℂ :=
  ∑ l, (clockCoefficients_local c l : ℂ) * flagScales E x l + o.value (complexOrdinaryPart x)

/-- The holomorphic ordinary data of an additive flag map: its inner and outer
clock remainders and its bounded arguments, extended near the closed ordinary ball. -/
structure AdditiveChartData (G : PrimitiveFlagMap model D) (E : FlagChartExtension D) where
  clock0 : FlagOrdinaryExtension E (clockOrdinaryPart_local (G.clockExpression 0))
  clock1 : FlagOrdinaryExtension E (clockOrdinaryPart_local (G.clockExpression 1))
  bounded : ∀ j : Fin a, FlagOrdinaryExtension E (fun t => G.boundedArguments t j)

/-- Every additive flag map has holomorphic ordinary data near the closed ordinary ball. -/
theorem nonempty_additiveChartData (G : PrimitiveFlagMap model D)
    (E : FlagChartExtension D) : Nonempty (AdditiveChartData G E) := by
  classical
  have hclock0 := nonempty_flagOrdinaryExtension_local E
    (analyticOnNhd_clockOrdinaryPart_local (G.clockExpression 0))
  have hclock1 := nonempty_flagOrdinaryExtension_local E
    (analyticOnNhd_clockOrdinaryPart_local (G.clockExpression 1))
  have hbounded (j : Fin a) :
      Nonempty (FlagOrdinaryExtension E (fun t => G.boundedArguments t j)) := by
    let π : Space a →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hπ : AnalyticOnNhd ℝ π Set.univ := π.analyticOnNhd Set.univ
    have hcomp : AnalyticOnNhd ℝ (π ∘ G.boundedArguments) D.ordinaryDomain :=
      hπ.comp G.bounded_analytic (fun _ _ => Set.mem_univ _)
    exact nonempty_flagOrdinaryExtension_local E hcomp
  exact ⟨{
    clock0 := Classical.choice hclock0
    clock1 := Classical.choice hclock1
    bounded := fun j => Classical.choice (hbounded j)
  }⟩

namespace AdditiveChartData

variable {G : PrimitiveFlagMap model D} {E : FlagChartExtension D}

/-- The common complex ordinary domain of the additive chart data. -/
def ordinaryDomain (Y : AdditiveChartData G E) : Set (ComplexSpace n) :=
  E.domain ∩ Y.clock0.domain ∩ Y.clock1.domain ∩ ⋂ j, (Y.bounded j).domain

/-- The complex inner clock at a complex independent point. -/
def clock0Val (Y : AdditiveChartData G E) (x : ComplexSpace (n + k)) : ℂ :=
  flagComplexClock_local E (G.clockExpression 0) Y.clock0 x

/-- The complex outer clock at a complex independent point. -/
def clock1Val (Y : AdditiveChartData G E) (x : ComplexSpace (n + k)) : ℂ :=
  flagComplexClock_local E (G.clockExpression 1) Y.clock1 x

/-- The complex bounded arguments at a complexordinary point. -/
def boundedOrd (Y : AdditiveChartData G E) (w : ComplexSpace n) : ComplexSpace a :=
  fun j => (Y.bounded j).value w

/-- The complex passage point `(q, Q, w)` of a complex independent point. -/
def point (Y : AdditiveChartData G E) (x : ComplexSpace (n + k)) :
    ℂ × ℂ × ComplexSpace a :=
  (Y.clock0Val x, Y.clock1Val x, Y.boundedOrd (complexOrdinaryPart x))

end AdditiveChartData

theorem isOpen_additiveChartData_ordinaryDomain {G : PrimitiveFlagMap model D}
    {E : FlagChartExtension D} (Y : AdditiveChartData G E) : IsOpen Y.ordinaryDomain := by
  unfold AdditiveChartData.ordinaryDomain
  exact ((E.domain_open.inter Y.clock0.domain_open).inter Y.clock1.domain_open).inter
    (isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open)

theorem germ_mem_additiveChartData_ordinaryDomain {G : PrimitiveFlagMap model D}
    {E : FlagChartExtension D} (Y : AdditiveChartData G E) :
    (fun j => (b j : ℂ)) ∈ Y.ordinaryDomain := by
  have hb : b ∈ Metric.ball b E.radius := Metric.mem_ball_self E.radius_positive
  unfold AdditiveChartData.ordinaryDomain
  refine ⟨⟨⟨E.ball_domain b hb, Y.clock0.ball_domain b hb⟩, Y.clock1.ball_domain b hb⟩, ?_⟩
  rw [Set.mem_iInter]
  intro j
  exact (Y.bounded j).ball_domain b hb

theorem dist_complexify_eq_local {d : ℕ} (x y : Space d) :
    dist (complexify x) (complexify y) = dist x y := by
  apply le_antisymm
  · rw [dist_pi_le_iff dist_nonneg]
    intro j
    dsimp [complexify]
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
    exact dist_le_pi_dist x y j
  · rw [dist_pi_le_iff dist_nonneg]
    intro j
    have h := dist_le_pi_dist (complexify x) (complexify y) j
    dsimp [complexify] at h
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm] at h
    exact h

theorem complexify_mem_ball_local {d : ℕ} {t s : Space d} {ρ : ℝ} :
    complexify t ∈ Metric.ball (complexify s) ρ ↔ t ∈ Metric.ball s ρ := by
  rw [Metric.mem_ball, Metric.mem_ball, dist_complexify_eq_local]

/-- Restriction of a chart extension to the complex ordinary ball of radius `ρ`
about the germ point, with real radius at most `ρ / 2`. -/
def restrictChartExtension (E : FlagChartExtension D) (ρ : ℝ) (hρ : 0 < ρ) :
    FlagChartExtension D where
  radius := min E.radius (ρ / 2)
  radius_positive := lt_min E.radius_positive (half_pos hρ)
  ball_inside := (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans E.ball_inside
  domain := E.domain ∩ Metric.ball (complexify b) ρ
  domain_open := E.domain_open.inter Metric.isOpen_ball
  ball_domain := fun t ht =>
    ⟨E.ball_domain t (Metric.ball_subset_ball (min_le_left _ _) ht),
      complexify_mem_ball_local.mpr (Metric.ball_subset_ball
        ((min_le_right _ _).trans (half_le_self hρ.le)) ht)⟩
  background := E.background
  background_analytic := fun l => (E.background_analytic l).mono inter_subset_left
  real_agreement := fun t ht l => E.real_agreement t (Metric.ball_subset_ball (min_le_left _ _) ht) l

def restrictOrdinaryExtension {E : FlagChartExtension D} {f : Space n → ℝ}
    (o : FlagOrdinaryExtension E f) (ρ : ℝ) (hρ : 0 < ρ) :
    FlagOrdinaryExtension (restrictChartExtension E ρ hρ) f where
  domain := o.domain
  domain_open := o.domain_open
  ball_domain := fun t ht => o.ball_domain t (Metric.ball_subset_ball (min_le_left _ _) ht)
  value := o.value
  analytic := o.analytic
  real_agreement := fun t ht => o.real_agreement t (Metric.ball_subset_ball (min_le_left _ _) ht)

def restrictAdditiveChartData {G : PrimitiveFlagMap model D} {E : FlagChartExtension D}
    (Y : AdditiveChartData G E) (ρ : ℝ) (hρ : 0 < ρ) :
    AdditiveChartData G (restrictChartExtension E ρ hρ) where
  clock0 := restrictOrdinaryExtension Y.clock0 ρ hρ
  clock1 := restrictOrdinaryExtension Y.clock1 ρ hρ
  bounded := fun j => restrictOrdinaryExtension (Y.bounded j) ρ hρ

theorem restrictAdditiveChartData_ordinaryDomain {G : PrimitiveFlagMap model D}
    {E : FlagChartExtension D} (Y : AdditiveChartData G E) (ρ : ℝ) (hρ : 0 < ρ) :
    (restrictAdditiveChartData Y ρ hρ).ordinaryDomain ⊆
      Y.ordinaryDomain ∩ Metric.ball (complexify b) ρ :=
  fun _ hw => ⟨⟨⟨⟨hw.1.1.1.1, hw.1.1.2⟩, hw.1.2⟩, hw.2⟩, hw.1.1.1.2⟩

/-- Holomorphic chart backgrounds of the flag chart, before restriction. -/
def additiveBaseExtension (D : RealFlagCoordinates F n b) : FlagChartExtension D :=
  (nonempty_flagChartExtension D).some

/-- Holomorphic ordinary data of an additive flag map, before restriction. -/
def additiveBaseChartData (G : PrimitiveFlagMap model D) :
    AdditiveChartData G (additiveBaseExtension D) :=
  (nonempty_additiveChartData G _).some

/-- A radius `ρ` about the germ point whose quadrupled complex ordinary ball
lies in the domain of the unrestricted chart data. -/
def additiveChartRadius (G : PrimitiveFlagMap model D) : ℝ :=
  (Metric.isOpen_iff.mp (isOpen_additiveChartData_ordinaryDomain (additiveBaseChartData G)) _
    (germ_mem_additiveChartData_ordinaryDomain (additiveBaseChartData G))).choose / 4

theorem additiveChartRadius_pos (G : PrimitiveFlagMap model D) :
    0 < additiveChartRadius G :=
  div_pos (Metric.isOpen_iff.mp (isOpen_additiveChartData_ordinaryDomain (additiveBaseChartData G)) _
    (germ_mem_additiveChartData_ordinaryDomain (additiveBaseChartData G))).choose_spec.1 four_pos

theorem ball_additiveChartRadius (G : PrimitiveFlagMap model D) :
    Metric.ball (complexify b) (4 * additiveChartRadius G) ⊆
      (additiveBaseChartData G).ordinaryDomain := by
  have h := (Metric.isOpen_iff.mp (isOpen_additiveChartData_ordinaryDomain (additiveBaseChartData G)) _
    (germ_mem_additiveChartData_ordinaryDomain (additiveBaseChartData G))).choose_spec.2
  unfold additiveChartRadius
  rwa [mul_div_cancel₀ _ four_ne_zero]

/-- The holomorphic chart backgrounds used by the additive atlas: restricted to
the complex ordinary ball of radius `ρ`. -/
def additiveChartExtension (G : PrimitiveFlagMap model D) : FlagChartExtension D :=
  restrictChartExtension (additiveBaseExtension D) (additiveChartRadius G) (additiveChartRadius_pos G)

/-- The holomorphic ordinary data used by the additive atlas. -/
def additiveChartData (G : PrimitiveFlagMap model D) :
    AdditiveChartData G (additiveChartExtension G) :=
  restrictAdditiveChartData (additiveBaseChartData G) (additiveChartRadius G)
    (additiveChartRadius_pos G)

/-- The complex ordinary room where the chart data are defined and the extended
bounded arguments lie in the charge data's complex room. -/
def additiveBoxRoom (X : AdditiveChargeData K model) {G : PrimitiveFlagMap model D}
    {E : FlagChartExtension D} (Y : AdditiveChartData G E) : Set (ComplexSpace n) :=
  {w ∈ Y.ordinaryDomain | Y.boundedOrd w ∈ X.room}

theorem isOpen_additiveBoxRoom (X : AdditiveChargeData K model)
    {G : PrimitiveFlagMap model D} {E : FlagChartExtension D} (Y : AdditiveChartData G E) :
    IsOpen (additiveBoxRoom X Y) := by
  have hcont : ContinuousOn Y.boundedOrd Y.ordinaryDomain := by
    rw [continuousOn_pi]
    intro j
    exact (Y.bounded j).analytic.continuousOn.mono fun w hw => Set.mem_iInter.mp hw.2 j
  exact hcont.isOpen_inter_preimage (isOpen_additiveChartData_ordinaryDomain Y) X.room_open

theorem germ_mem_additiveBoxRoom (X : AdditiveChargeData K model)
    {G : PrimitiveFlagMap model D} {E : FlagChartExtension D} (Y : AdditiveChartData G E) :
    (fun j => (b j : ℂ)) ∈ additiveBoxRoom X Y := by
  refine ⟨germ_mem_additiveChartData_ordinaryDomain Y, ?_⟩
  have hb : b ∈ Metric.ball b E.radius := Metric.mem_ball_self E.radius_positive
  have hval : Y.boundedOrd (fun j => (b j : ℂ)) = complexify (G.boundedArguments b) := by
    funext j
    exact (Y.bounded j).real_agreement b hb
  rw [hval]
  exact boundedArguments_germ_mem_room X G

/-! ### Central domain, holomorphy, real membership, and actual kernel jet -/

/-- The lateral clock room `additiveAClockRoom` is open for each determination. -/
theorem isOpen_additiveAClockRoom (threshold slope angle : ℝ) (upper : Bool) :
    IsOpen (additiveAClockRoom threshold slope angle upper) := by
  let U1 : Set (ℂ × ℂ) := {p | threshold < p.1.re}
  let U2 : Set (ℂ × ℂ) := {p | 4 * ‖p.1‖ < ‖p.2‖}
  let U4 : Set (ℂ × ℂ) := {p | -(angle * p.1.re) < (if upper then p.1.im else -p.1.im)}
  let U5 : Set (ℂ × ℂ) := {p | -(angle * p.2.re) < (if upper then p.2.im else -p.2.im)}
  have hU1 : IsOpen U1 := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)
  have hU2 : IsOpen U2 :=
    isOpen_lt (continuous_const.mul (continuous_norm.comp continuous_fst))
      (continuous_norm.comp continuous_snd)
  have hU4 : IsOpen U4 := by
    cases upper
    · exact isOpen_lt ((continuous_const.mul (Complex.continuous_re.comp continuous_fst)).neg)
        ((Complex.continuous_im.comp continuous_fst).neg)
    · exact isOpen_lt ((continuous_const.mul (Complex.continuous_re.comp continuous_fst)).neg)
        (Complex.continuous_im.comp continuous_fst)
  have hU5 : IsOpen U5 := by
    cases upper
    · exact isOpen_lt ((continuous_const.mul (Complex.continuous_re.comp continuous_snd)).neg)
        ((Complex.continuous_im.comp continuous_snd).neg)
    · exact isOpen_lt ((continuous_const.mul (Complex.continuous_re.comp continuous_snd)).neg)
        (Complex.continuous_im.comp continuous_snd)
  let f : ℂ × ℂ → ℝ := fun p => (p.2 - p.1).re - slope * Real.log ‖p.2‖
  have hcont_f : ContinuousOn f U2 := by
    intro p hp
    have hpos : 0 < ‖p.2‖ := lt_of_le_of_lt (by positivity) hp
    have hne : ‖p.2‖ ≠ 0 := ne_of_gt hpos
    have hnorm2 : ContinuousAt (fun q : ℂ × ℂ => ‖q.2‖) p :=
      (continuous_norm.comp continuous_snd).continuousAt
    have hlog : ContinuousAt (fun q : ℂ × ℂ => Real.log ‖q.2‖) p :=
      ContinuousAt.comp (g := Real.log) (f := fun q : ℂ × ℂ => ‖q.2‖)
        (Real.continuousAt_log hne) hnorm2
    have hre : ContinuousAt (fun q : ℂ × ℂ => (q.2 - q.1).re) p :=
      (Complex.continuous_re.comp (continuous_snd.sub continuous_fst)).continuousAt
    exact (hre.sub (continuousAt_const.mul hlog)).continuousWithinAt
  have hU23 : IsOpen (U2 ∩ f ⁻¹' Set.Ioi (0 : ℝ)) :=
    hcont_f.isOpen_inter_preimage hU2 isOpen_Ioi
  have heq : additiveAClockRoom threshold slope angle upper =
      U1 ∩ (U2 ∩ f ⁻¹' Set.Ioi (0 : ℝ)) ∩ U4 ∩ U5 := by
    ext p
    simp only [additiveAClockRoom, U1, U2, U4, U5, f, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_preimage, Set.mem_Ioi, sub_pos]
    tauto
  rw [heq]
  exact ((hU1.inter hU23).inter hU4).inter hU5

/-- The passage domain of additive charge data: either lateral clock room, paired
with the complex bounded room. -/
def additivePassageDomain (X : AdditiveChargeData K model) :
    Set (ℂ × ℂ × ComplexSpace a) :=
  {p | ((p.1, p.2.1) ∈ additiveAClockRoom X.threshold X.slope X.angle true ∨
      (p.1, p.2.1) ∈ additiveAClockRoom X.threshold X.slope X.angle false) ∧
    p.2.2 ∈ X.room}

theorem isOpen_additivePassageDomain (X : AdditiveChargeData K model) :
    IsOpen (additivePassageDomain X) := by
  have hclock : IsOpen (additiveAClockRoom X.threshold X.slope X.angle true ∪
      additiveAClockRoom X.threshold X.slope X.angle false) :=
    (isOpen_additiveAClockRoom X.threshold X.slope X.angle true).union
      (isOpen_additiveAClockRoom X.threshold X.slope X.angle false)
  have hproj : Continuous (fun p : ℂ × ℂ × ComplexSpace a => (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  exact (hclock.preimage hproj).inter (X.room_open.preimage (continuous_snd.comp continuous_snd))

/-- The domain of the central function of an additive flag map. -/
def additiveCentralDomain (X : AdditiveChargeData K model)
    {G : PrimitiveFlagMap model D} {E : FlagChartExtension D} (Y : AdditiveChartData G E) :
    Set (ComplexSpace (n + k)) :=
  {x | complexOrdinaryPart x ∈ Y.ordinaryDomain ∧ Y.point x ∈ additivePassageDomain X}

theorem continuous_complexOrdinaryPart_local :
    Continuous (complexOrdinaryPart : ComplexSpace (n + k) → ComplexSpace n) :=
  continuous_pi fun j => continuous_apply (Fin.castAdd k j)

theorem continuousOn_background_local (E : FlagChartExtension D) :
    ContinuousOn (fun x : ComplexSpace (n + k) => E.background (complexOrdinaryPart x))
      (complexOrdinaryPart ⁻¹' E.domain) := by
  rw [continuousOn_pi]
  intro l
  exact (E.background_analytic l).continuousOn.comp
    (continuous_complexOrdinaryPart_local.continuousOn (s := complexOrdinaryPart ⁻¹' E.domain))
    fun _ hx => hx

theorem flagScaleStep_free_local (Bg : ComplexSpace m) (X' : ComplexSpace k)
    (Z : Fin m → ℂ) {i : Fin m} (h : i ∈ Set.range F.freeNode) :
    flagScaleStep F Bg X' Z i = X' (Classical.choose h) := by
  have hstep : flagScaleStep F Bg X' Z i =
      (if h : i ∈ Set.range F.freeNode then X' (Classical.choose h)
        else Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + Bg i)) := by
    classical
    rfl
  rw [hstep, dite_eq_left h]

theorem flagScaleStep_dependent_local (Bg : ComplexSpace m) (X' : ComplexSpace k)
    (Z : Fin m → ℂ) {i : Fin m} (h : i ∉ Set.range F.freeNode) :
    flagScaleStep F Bg X' Z i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + Bg i) := by
  have hstep : flagScaleStep F Bg X' Z i =
      (if h : i ∈ Set.range F.freeNode then X' (Classical.choose h)
        else Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + Bg i)) := by
    classical
    rfl
  rw [hstep, dite_eq_right h]

theorem continuousOn_flagScaleStep_local (E : FlagChartExtension D)
    {Z : ComplexSpace (n + k) → Fin m → ℂ}
    (hZ : ContinuousOn Z (complexOrdinaryPart ⁻¹' E.domain)) :
    ContinuousOn
      (fun x => flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x) (Z x))
      (complexOrdinaryPart ⁻¹' E.domain) := by
  rw [continuousOn_pi]
  intro i
  by_cases hi : i ∈ Set.range F.freeNode
  · refine ((continuous_apply (Fin.natAdd n (Classical.choose hi))).continuousOn
      (s := complexOrdinaryPart ⁻¹' E.domain)).congr ?_
    intro x _hx
    exact flagScaleStep_free_local (E.background (complexOrdinaryPart x)) (complexFreePart x) (Z x) hi
  · have hexp : ContinuousOn
        (fun x => Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z x j +
          E.background (complexOrdinaryPart x) i))
        (complexOrdinaryPart ⁻¹' E.domain) := by
      refine Complex.continuous_exp.comp_continuousOn ?_
      refine ContinuousOn.add ?_ ?_
      · refine continuousOn_finsetSum Finset.univ fun j _ => ?_
        exact ((continuous_apply j).comp_continuousOn hZ).const_mul (F.coefficient i j : ℂ)
      · exact (continuous_apply i).comp_continuousOn (continuousOn_background_local E)
    refine hexp.congr ?_
    intro x _hx
    exact flagScaleStep_dependent_local (E.background (complexOrdinaryPart x)) (complexFreePart x)
      (Z x) hi

theorem continuousOn_flagScaleIter_local (E : FlagChartExtension D) (r : ℕ) :
    ContinuousOn
      (fun x : ComplexSpace (n + k) =>
        (flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x))^[r]
          (0 : Fin m → ℂ))
      (complexOrdinaryPart ⁻¹' E.domain) := by
  induction r with
  | zero =>
    simp only [Function.iterate_zero]
    exact continuousOn_const
  | succ r ih =>
    refine (continuousOn_flagScaleStep_local E ih).congr fun x _ => ?_
    exact Function.iterate_succ_apply'
      (flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x)) r
      (0 : Fin m → ℂ)

theorem continuousOn_additivePoint {G : PrimitiveFlagMap model D}
    {E : FlagChartExtension D} (Y : AdditiveChartData G E) :
    ContinuousOn Y.point (complexOrdinaryPart ⁻¹' Y.ordinaryDomain) := by
  let s : Set (ComplexSpace (n + k)) :=
    (complexOrdinaryPart : ComplexSpace (n + k) → ComplexSpace n) ⁻¹' Y.ordinaryDomain
  have hsub : s ⊆
      (complexOrdinaryPart : ComplexSpace (n + k) → ComplexSpace n) ⁻¹' E.domain :=
    fun _ hx => hx.1.1.1
  have hscales : ContinuousOn (fun x => flagScales E x) s :=
    (continuousOn_flagScaleIter_local E m).mono hsub
  have hclock0 : ContinuousOn Y.clock0Val s := by
    unfold AdditiveChartData.clock0Val flagComplexClock_local
    refine ContinuousOn.add ?_ ?_
    · refine continuousOn_finsetSum Finset.univ fun l _ => ?_
      exact ((continuous_apply l).comp_continuousOn hscales).const_mul _
    · exact Y.clock0.analytic.continuousOn.comp
        (continuous_complexOrdinaryPart_local.continuousOn (s := s)) fun _ hx => hx.1.1.2
  have hclock1 : ContinuousOn Y.clock1Val s := by
    unfold AdditiveChartData.clock1Val flagComplexClock_local
    refine ContinuousOn.add ?_ ?_
    · refine continuousOn_finsetSum Finset.univ fun l _ => ?_
      exact ((continuous_apply l).comp_continuousOn hscales).const_mul _
    · exact Y.clock1.analytic.continuousOn.comp
        (continuous_complexOrdinaryPart_local.continuousOn (s := s)) fun _ hx => hx.1.2
  have hbounded : ContinuousOn (fun x => Y.boundedOrd (complexOrdinaryPart x)) s := by
    rw [continuousOn_pi]
    intro j
    exact (Y.bounded j).analytic.continuousOn.comp
      (continuous_complexOrdinaryPart_local.continuousOn (s := s))
      fun _ hx => Set.mem_iInter.mp hx.2 j
  unfold AdditiveChartData.point
  exact hclock0.prodMk (hclock1.prodMk hbounded)

/-- The central domain of an additive jet is open. -/
theorem isOpen_additiveCentralDomain (X : AdditiveChargeData K model)
    {G : PrimitiveFlagMap model D} {E : FlagChartExtension D} (Y : AdditiveChartData G E) :
    IsOpen (additiveCentralDomain X Y) :=
  (continuousOn_additivePoint Y).isOpen_inter_preimage
    ((isOpen_additiveChartData_ordinaryDomain Y).preimage continuous_complexOrdinaryPart_local)
    (isOpen_additivePassageDomain X)

theorem analyticAt_flagScaleTransition_local (F : FlagSignature m k)
    (q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m) :
    AnalyticAt ℂ (fun q => (q.1, flagScaleStep F q.1.1 q.1.2 q.2)) q := by
  apply AnalyticAt.prod
  · exact analyticAt_fst
  · apply analyticAt_pi_iff.mpr
    intro i
    change AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      flagScaleStep F q.1.1 q.1.2 q.2 i) q
    by_cases hi : i ∈ Set.range F.freeNode
    · have hX : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          q.1.2) q := analyticAt_snd.comp analyticAt_fst
      have hXi := (analyticAt_pi_iff.mp hX) (Classical.choose hi)
      simpa [flagScaleStep, hi] using hXi
    · have hB : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          q.1.1) q := analyticAt_fst.comp analyticAt_fst
      have hZ : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          q.2) q := analyticAt_snd
      have hsum : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          ∑ j : Fin m, (F.coefficient i j : ℂ) * q.2 j) q :=
        Finset.analyticAt_fun_sum _ fun j _ =>
          analyticAt_const.mul ((analyticAt_pi_iff.mp hZ) j)
      have hdep : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          Complex.exp ((∑ j : Fin m, (F.coefficient i j : ℂ) * q.2 j) + q.1.1 i)) q :=
        (hsum.add ((analyticAt_pi_iff.mp hB) i)).cexp
      simpa [flagScaleStep, hi] using hdep

theorem analyticAt_flagScaleTransition_iter_local (F : FlagSignature m k) (r : ℕ)
    (q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m) :
    AnalyticAt ℂ
      (fun z => (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
        (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] z) q := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change AnalyticAt ℂ (fun z => T^[r] z) q
  induction r with
  | zero => exact analyticAt_id
  | succ r ih =>
      have heq : (fun z => T^[r + 1] z) = (fun z => T (T^[r] z)) := by
        funext z
        exact Function.iterate_succ_apply' T r z
      rw [heq]
      exact (analyticAt_flagScaleTransition_local F (T^[r] q)).comp ih

theorem flagScaleTransition_iter_fst_local (F : FlagSignature m k) (r : ℕ)
    (p : ComplexSpace m × ComplexSpace k) :
    ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] (p, (0 : ComplexSpace m))).1 = p := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change (T^[r] (p, (0 : ComplexSpace m))).1 = p
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply']
      simp [T, ih]

theorem flagScaleTransition_iter_snd_local (F : FlagSignature m k) (r : ℕ)
    (p : ComplexSpace m × ComplexSpace k) :
    ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] (p, (0 : ComplexSpace m))).2 =
      (flagScaleStep F p.1 p.2)^[r] 0 := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change (T^[r] (p, (0 : ComplexSpace m))).2 = (flagScaleStep F p.1 p.2)^[r] 0
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [T]
      rw [flagScaleTransition_iter_fst_local F r p, ih]

theorem analyticAt_flagScaleVector_local (F : FlagSignature m k)
    (p : ComplexSpace m × ComplexSpace k) :
    AnalyticAt ℂ (fun z : ComplexSpace m × ComplexSpace k => flagScaleVector F z.1 z.2) p := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  let embed : (ComplexSpace m × ComplexSpace k) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun z => (z, 0)
  have hembed : AnalyticAt ℂ embed p := by
    change AnalyticAt ℂ (fun z => (z, (0 : ComplexSpace m))) p
    exact analyticAt_id.prod analyticAt_const
  have hiter := analyticAt_flagScaleTransition_iter_local F m (p, (0 : ComplexSpace m))
  have hcompMap : AnalyticAt ℂ
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => T^[m] q) ∘ embed) p :=
    AnalyticAt.comp
      (g := fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => T^[m] q)
      (f := embed) (x := p) hiter hembed
  have hcompEq :
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => T^[m] q) ∘ embed) =
        (fun z => T^[m] (z, 0)) := by
    funext z
    rfl
  have hcomp : AnalyticAt ℂ (fun z => T^[m] (z, 0)) p := by
    rw [← hcompEq]
    exact hcompMap
  have houtMap : AnalyticAt ℂ
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.2) ∘
        (fun z => T^[m] (z, 0))) p := analyticAt_snd.comp hcomp
  have houtEq :
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.2) ∘
        (fun z => T^[m] (z, 0))) = (fun z => (T^[m] (z, 0)).2) := by
    funext z
    rfl
  have hout : AnalyticAt ℂ (fun z => (T^[m] (z, 0)).2) p := by
    rw [← houtEq]
    exact houtMap
  have heq : (fun z : ComplexSpace m × ComplexSpace k => (T^[m] (z, 0)).2) =
      (fun z => flagScaleVector F z.1 z.2) := by
    funext z
    simpa [flagScaleVector] using flagScaleTransition_iter_snd_local F m z
  rw [← heq]
  exact hout

theorem analyticAt_complexOrdinaryPart_local (x : ComplexSpace (n + k)) :
    AnalyticAt ℂ complexOrdinaryPart x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.castAdd k j)).analyticAt x

theorem analyticAt_complexFreePart_local (x : ComplexSpace (n + k)) :
    AnalyticAt ℂ complexFreePart x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.natAdd n j)).analyticAt x

theorem analyticAt_flagScales_local (E : FlagChartExtension D) (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℂ (fun z => flagScales E z) x := by
  have hbackground : AnalyticAt ℂ (fun w : ComplexSpace n => E.background w)
      (complexOrdinaryPart x) := by
    apply analyticAt_pi_iff.mpr
    intro l
    exact E.background_analytic l _ hx
  have hinput : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        (E.background (complexOrdinaryPart z), complexFreePart z)) x :=
    (hbackground.comp (analyticAt_complexOrdinaryPart_local x)).prod
      (analyticAt_complexFreePart_local x)
  let z₀ : ComplexSpace m × ComplexSpace k :=
    (E.background (complexOrdinaryPart x), complexFreePart x)
  have hscaleMap : AnalyticAt ℂ
      ((fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2) ∘
        (fun z : ComplexSpace (n + k) =>
          (E.background (complexOrdinaryPart z), complexFreePart z))) x :=
    AnalyticAt.comp
      (g := fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2)
      (f := fun z : ComplexSpace (n + k) =>
        (E.background (complexOrdinaryPart z), complexFreePart z)) (x := x)
      (analyticAt_flagScaleVector_local F z₀) hinput
  have hscaleEq :
      ((fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2) ∘
        (fun z : ComplexSpace (n + k) =>
          (E.background (complexOrdinaryPart z), complexFreePart z))) =
        (fun z : ComplexSpace (n + k) =>
          flagScaleVector F (E.background (complexOrdinaryPart z)) (complexFreePart z)) := by
    funext z
    rfl
  have hscale : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        flagScaleVector F (E.background (complexOrdinaryPart z)) (complexFreePart z)) x := by
    rw [← hscaleEq]
    exact hscaleMap
  simpa [flagScales] using hscale

theorem analyticAt_additiveChartPoint {G : PrimitiveFlagMap model D}
    {E : FlagChartExtension D} (Y : AdditiveChartData G E)
    (x : ComplexSpace (n + k)) (hx : complexOrdinaryPart x ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z => Y.point z) x := by
  rcases hx with ⟨⟨⟨hE, hclock0⟩, hclock1⟩, hbounded⟩
  have hscales := analyticAt_flagScales_local E x hE
  have hclock0All : AnalyticAt ℂ Y.clock0Val x := by
    unfold AdditiveChartData.clock0Val flagComplexClock_local
    refine (Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.mul ((analyticAt_pi_iff.mp hscales) l)).add ?_
    exact (Y.clock0.analytic _ hclock0).comp (analyticAt_complexOrdinaryPart_local x)
  have hclock1All : AnalyticAt ℂ Y.clock1Val x := by
    unfold AdditiveChartData.clock1Val flagComplexClock_local
    refine (Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.mul ((analyticAt_pi_iff.mp hscales) l)).add ?_
    exact (Y.clock1.analytic _ hclock1).comp (analyticAt_complexOrdinaryPart_local x)
  have hboundedAll : AnalyticAt ℂ (fun z => Y.boundedOrd (complexOrdinaryPart z)) x := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hj : complexOrdinaryPart x ∈ (Y.bounded j).domain := Set.mem_iInter.mp hbounded j
    exact ((Y.bounded j).analytic _ hj).comp (analyticAt_complexOrdinaryPart_local x)
  unfold AdditiveChartData.point
  exact hclock0All.prod (hclock1All.prod hboundedAll)

/-- The central function of an additive jet is holomorphic on its domain. -/
theorem analyticOnNhd_additiveCentral (X : AdditiveChargeData K model)
    {G : PrimitiveFlagMap model D} {E : FlagChartExtension D} (Y : AdditiveChartData G E)
    (word : List (Fin a)) :
    AnalyticOnNhd ℂ
      (fun x => X.jet word (Y.clock0Val x) (Y.clock1Val x) (Y.boundedOrd (complexOrdinaryPart x)))
      (additiveCentralDomain X Y) := by
  intro x hx
  rcases hx with ⟨hord, hclock | hclock, hroom⟩
  · have hjet := X.jet_analytic word true (Y.point x)
      (subset_additiveJetRoom X.jetMargin_positive _ _ _ _ _ ⟨hclock, hroom⟩)
    exact hjet.comp (analyticAt_additiveChartPoint Y x hord)
  · have hjet := X.jet_analytic word false (Y.point x)
      (subset_additiveJetRoom X.jetMargin_positive _ _ _ _ _ ⟨hclock, hroom⟩)
    exact hjet.comp (analyticAt_additiveChartPoint Y x hord)

/-- The central lifted function of an additive flag map. -/
def additiveCentral (X : AdditiveChargeData K model)
    {G : PrimitiveFlagMap model D} {E : FlagChartExtension D} (Y : AdditiveChartData G E)
    (word : List (Fin a)) : LiftedFunction (FlagLift F) (n + k) :=
  ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k) (additiveCentralDomain X Y)
    (fun x => X.jet word (Y.clock0Val x) (Y.clock1Val x) (Y.boundedOrd (complexOrdinaryPart x)))
    (isOpen_additiveCentralDomain X Y)
    (analyticOnNhd_additiveCentral X Y word)

theorem flagScaleVector_eq_fixed_local (F : FlagSignature m k)
    (background : ComplexSpace m) (free : ComplexSpace k) (Z : Fin m → ℂ)
    (hfixed : flagScaleStep F background free Z = Z) :
    flagScaleVector F background free = Z := by
  classical
  unfold flagScaleVector
  funext i
  have hcoord : ∀ μ v, ∀ hv : v < m, m - v = μ → ∀ d, μ ≤ d →
      ((flagScaleStep F background free)^[d] 0) ⟨v, hv⟩ = Z ⟨v, hv⟩ := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | h μ ih =>
      intro v hv hmeasure d hd
      cases d with
      | zero => omega
      | succ d' =>
        rw [Function.iterate_succ_apply']
        by_cases hfree : (⟨v, hv⟩ : Fin m) ∈ Set.range F.freeNode
        · have hfix := congrFun hfixed (⟨v, hv⟩ : Fin m)
          simpa [flagScaleStep, hfree] using hfix
        · have hsum :
            (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) *
                (((flagScaleStep F background free)^[d'] 0) j)) =
              (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) * Z j) := by
            apply Finset.sum_congr rfl
            intro j _hj
            by_cases hzero : F.coefficient ⟨v, hv⟩ j = 0
            · simp [hzero]
            · have hlt : v < j.val := by
                by_contra hn
                have hle : j.val ≤ v := Nat.le_of_not_gt hn
                have htri := F.triangular ⟨v, hv⟩ j (Fin.le_iff_val_le_val.mpr hle)
                exact hzero htri
              have hstep : m - j.val ≤ d' := by omega
              have hmeasure' : m - j.val < μ := by omega
              have hrec := ih (m - j.val) hmeasure' j.val j.isLt rfl d' hstep
              rw [hrec]
          have hfix := congrFun hfixed (⟨v, hv⟩ : Fin m)
          simpa [flagScaleStep, hfree, hsum] using hfix
  exact hcoord (m - i.val) i.val i.isLt rfl m (by omega)

theorem flagScales_real_at_local (E : FlagChartExtension D)
    {x : Space (n + k)} (hx : x ∈ flagRealDomain E D.freeDomain) :
    flagScales E (complexify x) = complexify (D.scale x) := by
  classical
  let t : Space n := fun j => x (Fin.castAdd k j)
  let s : Space k := fun j => x (Fin.natAdd n j)
  have ht : t ∈ Metric.ball b E.radius := hx.1
  have hs : s ∈ D.freeDomain := hx.2
  have hsplit : Fin.append t s = x := Fin.append_castAdd_natAdd
  have hordinary : t ∈ D.ordinaryDomain := E.ball_inside (Metric.ball_subset_closedBall ht)
  have hbackground : E.background (complexify t) = complexify (D.background t) := by
    funext i
    exact E.real_agreement t ht i
  have hfree : ∀ l, D.scale x (F.freeNode l) = s l := by
    intro l
    rw [← hsplit]
    exact D.free_identity t hordinary s hs l
  have hfixed :
      flagScaleStep F (E.background (complexify t)) (complexify s)
        (complexify (D.scale x)) = complexify (D.scale x) := by
    funext i
    by_cases hnode : i ∈ Set.range F.freeNode
    · let l : Fin k := Classical.choose hnode
      have hl : F.freeNode l = i := by simpa [l] using Classical.choose_spec hnode
      have hval : D.scale x i = s l := by
        rw [← hl]
        exact hfree l
      simp only [flagScaleStep, dite_eq_left hnode]
      rw [show Classical.choose hnode = l from rfl]
      change (s l : ℂ) = (D.scale x i : ℂ)
      rw [hval]
    · have hdep := D.dependency t hordinary s hs i hnode
      have hdepX : Real.log (D.scale x i) =
          ∑ j, F.coefficient i j * D.scale x j + D.background t i := by
        simpa [hsplit] using hdep
      have hposx : 0 < D.scale x i := by
        rw [← hsplit]
        exact D.positive t hordinary s hs i
      have hsum :
          (∑ j, (F.coefficient i j : ℂ) * (D.scale x j : ℂ)) =
            ((∑ j, F.coefficient i j * D.scale x j : ℝ) : ℂ) := by
        simp only [Complex.ofReal_sum, Complex.ofReal_mul]
      have hexp :
          Complex.exp
              ((∑ j, (F.coefficient i j : ℂ) * (D.scale x j : ℂ)) +
                E.background (complexify t) i) = (D.scale x i : ℂ) := by
        rw [hsum, hbackground]
        simp only [complexify]
        have hcast := congrArg (fun r : ℝ => (r : ℂ)) hdepX
        rw [← Complex.ofReal_add, ← hcast, ← Complex.ofReal_exp, Real.exp_log hposx]
      simpa [flagScaleStep, hnode, complexify] using hexp
  rw [show flagScales E (complexify x) =
      flagScaleVector F (E.background (complexOrdinaryPart (complexify x)))
        (complexFreePart (complexify x)) from rfl]
  have hparts : complexOrdinaryPart (complexify x) = complexify t := by funext _; rfl
  have hfreeparts : complexFreePart (complexify x) = complexify s := by funext _; rfl
  rw [hparts, hfreeparts, hbackground]
  exact flagScaleVector_eq_fixed_local F (complexify (D.background t)) (complexify s)
    (complexify (D.scale x)) (by simpa [hbackground] using hfixed)

theorem flagComplexClock_real_at_local (E : FlagChartExtension D)
    {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (c : ClockExpression D r primary)
    (o : FlagOrdinaryExtension E (clockOrdinaryPart_local c))
    {x : Space (n + k)} (hx : x ∈ flagRealDomain E D.freeDomain) :
    flagComplexClock_local E c o (complexify x) = (c.eval x : ℂ) := by
  classical
  let t : Space n := fun j => x (Fin.castAdd k j)
  have ht : t ∈ Metric.ball b E.radius := hx.1
  have hordpart : complexOrdinaryPart (complexify x) = complexify t := by funext _; rfl
  have hscales := flagScales_real_at_local E hx
  cases c with
  | primary i =>
      simp [flagComplexClock_local, clockCoefficients_local, clockOrdinaryPart_local,
        ClockExpression.eval, PrimaryCombination.eval, hordpart, hscales,
        o.real_agreement t ht, Complex.ofReal_sum, Complex.ofReal_mul, t, complexify]
  | ordinary v =>
      simp [flagComplexClock_local, clockCoefficients_local, clockOrdinaryPart_local,
        ClockExpression.eval, hordpart, o.real_agreement t ht, t]

theorem additiveChartPoint_real {G : PrimitiveFlagMap model D}
    {E : FlagChartExtension D} (Y : AdditiveChartData G E)
    {x : Space (n + k)} (hx : x ∈ flagRealDomain E D.freeDomain) :
    Y.point (complexify x) =
      ((model.clock 0 (G.arguments x) : ℂ),
        (model.clock 1 (G.arguments x) : ℂ),
        complexify (model.withoutClocks (G.arguments x))) := by
  let t : Space n := fun j => x (Fin.castAdd k j)
  have ht : t ∈ Metric.ball b E.radius := hx.1
  have hxD : x ∈ D.domain := ⟨E.ball_inside (Metric.ball_subset_closedBall ht), hx.2⟩
  have hordpart : complexOrdinaryPart (complexify x) = complexify t := by funext _; rfl
  have h0 : Y.clock0Val (complexify x) = (model.clock 0 (G.arguments x) : ℂ) := by
    unfold AdditiveChartData.clock0Val
    rw [flagComplexClock_real_at_local E (G.clockExpression 0) Y.clock0 hx,
      G.clock_identity x hxD 0]
  have h1 : Y.clock1Val (complexify x) = (model.clock 1 (G.arguments x) : ℂ) := by
    unfold AdditiveChartData.clock1Val
    rw [flagComplexClock_real_at_local E (G.clockExpression 1) Y.clock1 hx,
      G.clock_identity x hxD 1]
  have hb : Y.boundedOrd (complexOrdinaryPart (complexify x)) =
      complexify (model.withoutClocks (G.arguments x)) := by
    rw [hordpart, G.bounded_identity x hxD]
    funext j
    exact (Y.bounded j).real_agreement t ht
  unfold AdditiveChartData.point
  rw [h0, h1, hb]

/-- A complexified real packet point lies in the central domain of an additive jet. -/
theorem complexify_mem_additiveCentralDomain (X : AdditiveChargeData K model)
    {G : PrimitiveFlagMap model D} {E : FlagChartExtension D} (Y : AdditiveChartData G E)
    {x : Space (n + k)} (hx : x ∈ flagRealDomain E D.freeDomain) :
    complexify x ∈ additiveCentralDomain X Y := by
  let t : Space n := fun j => x (Fin.castAdd k j)
  have ht : t ∈ Metric.ball b E.radius := hx.1
  have hxD : x ∈ D.domain := ⟨E.ball_inside (Metric.ball_subset_closedBall ht), hx.2⟩
  have hordpart : complexOrdinaryPart (complexify x) = complexify t := by funext _; rfl
  refine ⟨?_, ?_⟩
  · rw [hordpart]
    refine ⟨⟨⟨E.ball_domain t ht, Y.clock0.ball_domain t ht⟩, Y.clock1.ball_domain t ht⟩, ?_⟩
    rw [Set.mem_iInter]
    intro j
    exact (Y.bounded j).ball_domain t ht
  · rw [additiveChartPoint_real Y hx]
    refine ⟨Or.inl (X.real_clocks (G.arguments x) (G.admitted x hxD) true),
      X.real_room (G.arguments x) (G.admitted x hxD)⟩

/-- At real packet points the central function of an additive jet is the actual kernel jet. -/
theorem additiveCentral_real (X : AdditiveChargeData K model)
    {G : PrimitiveFlagMap model D} {E : FlagChartExtension D} (Y : AdditiveChartData G E)
    (word : List (Fin a)) {x : Space (n + k)} (hx : x ∈ flagRealDomain E D.freeDomain) :
    X.jet word (Y.clock0Val (complexify x)) (Y.clock1Val (complexify x))
        (Y.boundedOrd (complexOrdinaryPart (complexify x))) =
      (independentJet word K.transfer (G.arguments x) : ℂ) := by
  let t : Space n := fun j => x (Fin.castAdd k j)
  have ht : t ∈ Metric.ball b E.radius := hx.1
  have hxD : x ∈ D.domain := ⟨E.ball_inside (Metric.ball_subset_closedBall ht), hx.2⟩
  have hpt := additiveChartPoint_real Y hx
  have h0 : Y.clock0Val (complexify x) = (model.clock 0 (G.arguments x) : ℂ) :=
    congrArg Prod.fst hpt
  have h1 : Y.clock1Val (complexify x) = (model.clock 1 (G.arguments x) : ℂ) :=
    congrArg (Prod.fst ∘ Prod.snd) hpt
  have hb : Y.boundedOrd (complexOrdinaryPart (complexify x)) =
      complexify (model.withoutClocks (G.arguments x)) :=
    congrArg (Prod.snd ∘ Prod.snd) hpt
  rw [h0, h1, hb]
  exact (X.jet_real word (G.arguments x) (G.admitted x hxD)).symm

/-! ### Raw functions of an additive jet by label and `FlagRawJet` assembly -/

/-- The label's last entry is not a child of its prefix. -/
def labelAbsent_local (T : PacketTree m n b) (sign : Bool) (α : PacketLabel m) : Prop :=
  ∃ (j : Fin m) (h : j.val + 1 = α.1.val),
    α.2 ⟨j.val, by omega⟩ ∉ T.children sign j (fun i => α.2 ⟨i.val, by omega⟩)

/-- The exponent tuple of a terminal label. -/
def leafExponent_local (α : PacketLabel m) (h : α.1 = Fin.last m) : Space m :=
  fun i => α.2 ⟨i.val, by rw [h]; exact i.isLt⟩

/-- A holomorphic representative of an ordinary coefficient, as a function of
the ordinary part. -/
def ordinaryCoefficientLift_local {g : ComplexOrdinaryGerm b}
    (c : OrdinaryCoefficient n b g) (Tag : Type) : LiftedFunction Tag (n + k) :=
  ExactZeroCharts.holomorphicLiftedFunction Tag (n + k) {x | complexOrdinaryPart x ∈ c.domain}
    (fun x => c.value (complexOrdinaryPart x)) (isOpen_complexOrdinaryPreimage c.domain_open)
    (analyticOnNhd_comp_complexOrdinaryPart c.analytic)

/-- The zero lifted function. -/
def zeroLifted_local (Tag : Type) (d : ℕ) : LiftedFunction Tag d :=
  ExactZeroCharts.holomorphicLiftedFunction Tag d univ (fun _ => 0) isOpen_univ analyticOnNhd_const

/-- The raw function of an additive jet at a label, with the dispersal's prefix
functions at the remaining non-root, present, non-terminal labels. -/
def additiveRaw (X : AdditiveChargeData K model) {G : PrimitiveFlagMap model D}
    {E : FlagChartExtension D} (Y : AdditiveChartData G E) (word : List (Fin a))
    (T : PacketTree m n b) (prefixRaw : Bool → PacketLabel m → LiftedFunction (FlagLift F) (n + k))
    (sign : Bool) (α : PacketLabel m) : LiftedFunction (FlagLift F) (n + k) := by
  classical
  exact if α.1 = 0 then additiveCentral X Y word
    else if labelAbsent_local T sign α then zeroLifted_local (FlagLift F) (n + k)
    else if h : α.1 = Fin.last m then
      ordinaryCoefficientLift_local
        (flagCoefficient_local ((T.array sign).coeff (exponentOfCoordinates m (leafExponent_local α h))))
        (FlagLift F)
    else prefixRaw sign α

theorem additiveRaw_root (X : AdditiveChargeData K model) {G : PrimitiveFlagMap model D}
    {E : FlagChartExtension D} (Y : AdditiveChartData G E) (word : List (Fin a))
    (T : PacketTree m n b) (prefixRaw : Bool → PacketLabel m → LiftedFunction (FlagLift F) (n + k))
    (sign : Bool) :
    additiveRaw X Y word T prefixRaw sign (PacketLabel.root m) = additiveCentral X Y word := by
  unfold additiveRaw
  exact ite_eq_left (rfl : (PacketLabel.root m).1 = 0)

/-- Additive raw functions do not depend on free inputs before their band, given
that the dispersal's prefix functions do not. -/
theorem additiveRaw_independent (X : AdditiveChargeData K model)
    {G : PrimitiveFlagMap model D} {E : FlagChartExtension D} (Y : AdditiveChartData G E)
    (word : List (Fin a)) (T : PacketTree m n b)
    (prefixRaw : Bool → PacketLabel m → LiftedFunction (FlagLift F) (n + k))
    (hprefix : ∀ sign α, (prefixRaw sign α).IndependentBefore (fun l => (F.freeNode l).val) α.1.val)
    (sign : Bool) (α : PacketLabel m) :
    (additiveRaw X Y word T prefixRaw sign α).IndependentBefore
      (fun l => (F.freeNode l).val) α.1.val := by
  classical
  by_cases hroot : α.1 = 0
  · simp only [additiveRaw, ite_eq_left hroot]
    intro r x y _hx _hy hord hfree
    have hdepth : α.1.val = 0 := congrArg Fin.val hroot
    have hxy : x = y := by
      funext i
      refine Fin.addCases (fun j => hord j) (fun j => ?_) i
      exact hfree j (by rw [hdepth]; exact Nat.zero_le _)
    rw [hxy]
  · by_cases habsent : labelAbsent_local T sign α
    · simp only [additiveRaw, ite_eq_right hroot, ite_eq_left habsent]
      intro _ _ _ _ _ _ _
      rfl
    · by_cases hterminal : α.1 = Fin.last m
      · simp only [additiveRaw, ite_eq_right hroot, ite_eq_right habsent, dite_eq_left hterminal]
        intro _ x y _ _ hord _
        simp only [ordinaryCoefficientLift_local, ExactZeroCharts.holomorphicLiftedFunction]
        have hordinary : complexOrdinaryPart x = complexOrdinaryPart y := funext hord
        rw [hordinary]
      · simpa only [additiveRaw, ite_eq_right hroot, ite_eq_right habsent, dite_eq_right hterminal] using
          (hprefix sign α)

lemma additiveRaw_leaf_absent_coefficient_zero {T : PacketTree m n b}
    {sign : Bool} {ν : Space m} (h : labelAbsent_local T sign (PacketLabel.leaf m ν)) :
    (T.array sign).coeff (exponentOfCoordinates m ν) = 0 := by
  rcases h with ⟨j, hj, hnot⟩
  have hlastIndex : (⟨j.val, by omega⟩ : Fin m) = j := Fin.ext rfl
  have hprefix : (fun i : Fin j.val => ν ⟨i.val, by omega⟩) =
      PacketLabel.takePrefix ν j := by
    funext i
    exact congrArg ν (Fin.ext rfl)
  have hnot' : ν j ∉ T.children sign j (PacketLabel.takePrefix ν j) := by
    simpa only [PacketLabel.leaf, hlastIndex, hprefix] using hnot
  exact T.absent_leaf sign ν j hnot'

lemma liftedFunction_value_transport_local {Tag : Type} {d : ℕ}
    {g h : LiftedFunction Tag d} (e : g = h) (r : g.Representative)
    (x : ComplexSpace d) : g.value r x = h.value (e ▸ r) x := by
  cases e
  rfl

/-- An additive raw function at a terminal label is the chosen holomorphic
coefficient of its germ, as a function of the ordinary part. -/
theorem additiveRaw_leaf_value (hm : 0 < m) (X : AdditiveChargeData K model)
    {G : PrimitiveFlagMap model D} {E : FlagChartExtension D} (Y : AdditiveChartData G E)
    (word : List (Fin a)) (T : PacketTree m n b)
    (prefixRaw : Bool → PacketLabel m → LiftedFunction (FlagLift F) (n + k))
    (sign : Bool) (ν : Space m) (r) (x : ComplexSpace (n + k)) :
    (additiveRaw X Y word T prefixRaw sign (PacketLabel.leaf m ν)).value r x =
      (flagCoefficient_local ((T.array sign).coeff (exponentOfCoordinates m ν))).value
        (complexOrdinaryPart x) := by
  classical
  have hroot : (PacketLabel.leaf m ν).1 ≠ 0 := by
    change (Fin.last m : Fin (m + 1)) ≠ 0
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_last, Fin.val_zero] at hval
    omega
  have hlast : (PacketLabel.leaf m ν).1 = Fin.last m := rfl
  by_cases ha : labelAbsent_local T sign (PacketLabel.leaf m ν)
  · have hraw : additiveRaw X Y word T prefixRaw sign (PacketLabel.leaf m ν) =
        zeroLifted_local (FlagLift F) (n + k) := by
      unfold additiveRaw
      rw [ite_eq_right hroot, ite_eq_left ha]
    have hc := additiveRaw_leaf_absent_coefficient_zero ha
    calc
      (additiveRaw X Y word T prefixRaw sign (PacketLabel.leaf m ν)).value r x =
          (zeroLifted_local (FlagLift F) (n + k)).value (hraw ▸ r) x :=
        liftedFunction_value_transport_local hraw r x
      _ = (flagCoefficient_local ((T.array sign).coeff (exponentOfCoordinates m ν))).value
          (complexOrdinaryPart x) := by
        rw [flagCoefficient_local_value_of_eq_zero hc]
        rfl
  · have hleaf : leafExponent_local (PacketLabel.leaf m ν) hlast = ν := by
      funext i
      rfl
    have hraw : additiveRaw X Y word T prefixRaw sign (PacketLabel.leaf m ν) =
        ordinaryCoefficientLift_local
          (flagCoefficient_local ((T.array sign).coeff (exponentOfCoordinates m ν)))
          (FlagLift F) := by
      unfold additiveRaw
      rw [ite_eq_right hroot, ite_eq_right ha, dite_eq_left hlast, hleaf]
    calc
      (additiveRaw X Y word T prefixRaw sign (PacketLabel.leaf m ν)).value r x =
          (ordinaryCoefficientLift_local
            (flagCoefficient_local ((T.array sign).coeff (exponentOfCoordinates m ν)))
            (FlagLift F)).value (hraw ▸ r) x :=
        liftedFunction_value_transport_local hraw r x
      _ = (flagCoefficient_local ((T.array sign).coeff (exponentOfCoordinates m ν))).value
          (complexOrdinaryPart x) := rfl

theorem packetChild_fst_ne_zero_local (j : Fin m) (α : Space j.val) (c : ℝ) :
    (PacketLabel.child j α c).1 ≠ 0 := by
  intro h
  have hcoe := congrArg (fun i : Fin (m + 1) => (i : ℕ)) h
  simp only [PacketLabel.child, Fin.val_zero] at hcoe
  exact Nat.succ_ne_zero _ hcoe

theorem labelAbsent_of_not_mem_children_local {T : PacketTree m n b} {sign : Bool}
    {j : Fin m} {α : Space j.val} {c : ℝ} (ha : c ∉ T.children sign j α) :
    labelAbsent_local T sign (PacketLabel.child j α c) := by
  have hsuff (idx : Fin (j.val + 1)) (pref : Fin j.val → Fin (j.val + 1))
      (hidx : idx.1 = j.val) (hpref : ∀ i, (pref i).1 = (i : ℕ)) :
      (PacketLabel.child j α c).2 idx ∉
        T.children sign j (fun i => (PacketLabel.child j α c).2 (pref i)) := by
    intro hmem
    have hidx' : idx = Fin.last j.val := Fin.ext (hidx.trans (Fin.val_last j.val).symm)
    have hv : (PacketLabel.child j α c).2 idx = c := by
      simp only [PacketLabel.child, hidx', Fin.snoc_last]
    have hp : (fun i => (PacketLabel.child j α c).2 (pref i)) = α := by
      funext i
      have hpi : pref i = Fin.castSucc i := Fin.ext ((hpref i).trans (Fin.val_castSucc i).symm)
      simp only [PacketLabel.child, hpi, Fin.snoc_castSucc]
    rw [hv, hp] at hmem
    exact ha hmem
  exact ⟨j, by simp [PacketLabel.child], hsuff _ _ rfl (fun _ => rfl)⟩

/-- Additive raw functions vanish at absent children. -/
theorem additiveRaw_absent_value (X : AdditiveChargeData K model)
    {G : PrimitiveFlagMap model D} {E : FlagChartExtension D} (Y : AdditiveChartData G E)
    (word : List (Fin a)) (T : PacketTree m n b)
    (prefixRaw : Bool → PacketLabel m → LiftedFunction (FlagLift F) (n + k))
    (sign : Bool) (j : Fin m) (α : Space j.val) (c : ℝ) (ha : c ∉ T.children sign j α) (r)
    (x : ComplexSpace (n + k)) :
    (additiveRaw X Y word T prefixRaw sign (PacketLabel.child j α c)).value r x = 0 := by
  have hraw : additiveRaw X Y word T prefixRaw sign (PacketLabel.child j α c) =
      zeroLifted_local (FlagLift F) (n + k) := by
    unfold additiveRaw
    rw [ite_eq_right (packetChild_fst_ne_zero_local j α c)]
    rw [ite_eq_left (labelAbsent_of_not_mem_children_local ha)]
  have transport (g : LiftedFunction (FlagLift F) (n + k))
      (hg : g = zeroLifted_local (FlagLift F) (n + k)) (r : g.Representative) :
      g.value r x = 0 := by
    subst hg
    rfl
  exact transport _ hraw r

/-- The data of an additive dispersal that are not fixed by the charge data: the
retained child exponents of the coefficient tree (a prefix-left-finite set: children
are kept even where the terminal subtree vanishes), the raw functions at the present
non-root, non-terminal labels with their free-input independence, the cutoff rules (the
truncation weights of the optimal orders in `Q⁻¹` and `q⁻¹` and of the outer anchor,
frozen on fixed-factor bins of `|Q₀|` and `|q₀|`), an open ordinary room about the germ
for each request, and the side weight of each plan.
Source: `03-separation.tex:62–76`; `06-additive.tex:1209–1434`; `07-regular.tex:433–509`. -/
structure AdditivePrefixData (F : FlagSignature m k) (n : ℕ) (b : Space n) where
  shifts : Set (Retest.FlagExponent m)
  shifts_prefixLeftFinite : Retest.PrefixLeftFinite shifts
  raw : Bool → PacketLabel m → LiftedFunction (FlagLift F) (n + k)
  raw_independent : ∀ sign α, (raw sign α).IndependentBefore (fun l => (F.freeNode l).val) α.1.val
  Cutoff : Type
  cutoff : Cutoff → LiftedFunction (FlagLift F) (n + k)
  cutoff_real : ∀ c r x, x ∈ (cutoff c).domain r →
    ((cutoff c).value r x).im = 0 ∧
      0 ≤ ((cutoff c).value r x).re ∧ ((cutoff c).value r x).re ≤ 1
  room : PacketRequest m n k b → Set (ComplexSpace n)
  room_open : ∀ W, IsOpen (room W)
  germ_mem_room : ∀ W, (fun j => (b j : ℂ)) ∈ room W
  sideWeight : PacketRequest m n k b → ℝ

/-- The coefficient tree of an additive jet: the children after a prefix are the next
coordinates of the support of the canonical terminal array together with the retained
exponents of the prefix data (absent exponents inserted with zero packets).
Source: `03-separation.tex:62–76`; `07-regular.tex:448–457`. -/
def additiveTree (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (pd : AdditivePrefixData F n b) : PacketTree m n b :=
  supportPacketTree (additiveATerminalArray X.terminal G word) pd.shifts
    pd.shifts_prefixLeftFinite

/-- The raw jet of an additive primitive over the real chart, given its prefix
raw functions and their free-input independence. -/
def additiveRawJet (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) {E : FlagChartExtension D}
    (Y : AdditiveChartData G E)
    (pd : AdditivePrefixData F n b) :
    FlagRawJet G word (additiveATerminalArray X.terminal G word) E where
  tree := additiveTree X G word pd
  raw := additiveRaw X Y word (additiveTree X G word pd) pd.raw
  raw_independent := additiveRaw_independent X Y word _ pd.raw pd.raw_independent
  central := additiveCentral X Y word
  central_holomorphic := fun _ => analyticOnNhd_additiveCentral X Y word
  root_coverage := by
    intro sign r x hx
    revert r
    rw [additiveRaw_root]
    intro r hx
    exact ⟨⟨r, hx, rfl⟩⟩
  root_identity := by
    intro sign lift x r s
    revert r
    rw [additiveRaw_root]
    intro r
    rfl
  coefficient := fun _ _ => flagCoefficient_local _
  terminal_identity := by
    intro sign ν r x _ _
    exact additiveRaw_leaf_value (additiveMap_nodes_pos hmodel G) X Y word _ pd.raw sign ν r x
  absent_raw := by
    intro sign j α c hc r x _
    exact additiveRaw_absent_value X Y word _ pd.raw sign j α c hc r x
  tree_array := supportPacketTree_array _ _ _
  freeDomain := D.freeDomain
  freeDomain_open := D.free_open
  freeDomain_inside := subset_rfl
  reference_free := Eventually.of_forall D.reference_free
  realCentral := fun _ hx => ⟨none, complexify_mem_additiveCentralDomain X Y hx, rfl⟩
  realRawRoot := by
    intro sign _ hx
    rw [additiveRaw_root]
    exact ⟨⟨none, complexify_mem_additiveCentralDomain X Y hx, rfl⟩⟩
  actual_jet := fun _ hx => additiveCentral_real X Y word hx
  Cutoff := pd.Cutoff
  cutoff := pd.cutoff
  cutoff_real := pd.cutoff_real

/-! ### Finite source plans, room shrinking, and lift coherence -/

theorem bounded_refinement_within_local (R : OrdinaryRoom n b)
    (U : Set (ComplexSpace n)) (hU : IsOpen U) (hb : (fun j => (b j : ℂ)) ∈ U) :
    ∃ Q : OrdinaryRoom n b, Q.larger ⊆ R.smaller ∧ Q.larger ⊆ U ∧
      ∃ K : ℝ, 0 < K ∧ ∀ z ∈ Q.larger, ‖z‖ ≤ K := by
  let p : ComplexSpace n := fun j => (b j : ℂ)
  obtain ⟨ε, hε, hεroom⟩ := Metric.isOpen_iff.mp (R.smaller_open.inter hU) p ⟨R.contains_germ, hb⟩
  let r := ε / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hclosed : ∀ x ∈ closure (Metric.ball p r), dist x p ≤ r := fun x hx =>
    Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hx)
  have hlarge : Metric.ball p (2 * r) ⊆ R.smaller ∩ U := by
    intro x hx
    apply hεroom
    apply Metric.mem_ball.mpr
    have hd := Metric.mem_ball.mp hx
    dsimp [r] at hd
    linarith
  let Q : OrdinaryRoom n b :=
    { smaller := Metric.ball p r
      larger := Metric.ball p (2 * r)
      smaller_open := Metric.isOpen_ball
      larger_open := Metric.isOpen_ball
      smaller_convex := convex_ball _ _
      larger_convex := convex_ball _ _
      contains_germ := Metric.mem_ball_self hr
      compact_closure := (isCompact_closedBall p r).of_isClosed_subset
        isClosed_closure Metric.closure_ball_subset_closedBall
      larger_compact_closure := by
        apply (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        exact Metric.closure_ball_subset_closedBall
      closure_inside := by
        intro x hx
        apply Metric.mem_ball.mpr
        have h := hclosed x hx
        linarith
      slack := r / 2
      slack_positive := by positivity
      slack_ball := by
        intro x hx z hz
        apply Metric.mem_ball.mpr
        have hx' := hclosed x hx
        have hz' := Metric.mem_ball.mp hz
        have htriangle := dist_triangle z x p
        linarith }
  refine ⟨Q, fun _ hx => (hlarge hx).1, fun _ hx => (hlarge hx).2,
    ‖p‖ + 2 * r + 1, by positivity, ?_⟩
  intro z hz
  have hd : ‖z - p‖ < 2 * r := by
    simpa only [Q, Metric.mem_ball, dist_eq_norm] using hz
  calc
    ‖z‖ = ‖(z - p) + p‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - p‖ + ‖p‖ := norm_add_le _ _
    _ ≤ _ := by linarith

abbrev sourcePrefixTruncation_local (T : PacketTree m n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) (M : ℝ) : PrefixTruncation T sign j α M :=
  sourcePrefixTruncation T sign j α M

def ownBandUse_local (u : PacketDomainUse m) (h : u.label.1.val < m) :
    PacketDomainUse m :=
  { u with owner := ⟨u.label.1.val, h⟩, region := .band }

def completeSourceUses_local (uses : List (PacketDomainUse m)) :
    List (PacketDomainUse m) :=
  uses ++ uses.flatMap fun u => if h : u.label.1.val < m then [ownBandUse_local u h] else []

theorem sourceUses_mem_local {uses : List (PacketDomainUse m)} {u : PacketDomainUse m}
    (hu : u ∈ uses) : u ∈ completeSourceUses_local uses := List.mem_append_left _ hu

theorem sourceUses_own_local {uses : List (PacketDomainUse m)} {u : PacketDomainUse m}
    (hu : u ∈ completeSourceUses_local uses) (h : u.label.1.val < m) :
    ownBandUse_local u h ∈ completeSourceUses_local uses := by
  classical
  rcases List.mem_append.mp hu with hu | hu
  · apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨u, hu, by simp only [dite_eq_left h, List.mem_singleton]⟩
  · obtain ⟨v, hv, huv⟩ := List.mem_flatMap.mp hu
    split_ifs at huv with hval
    · simp only [List.mem_singleton] at huv
      subst u
      have hmem : ownBandUse_local v hval ∈ completeSourceUses_local uses :=
        List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨v, hv, by simp only [dite_eq_left hval, List.mem_singleton]⟩)
      exact hmem
    · cases huv

def sourceMainChildUses_local {Tag : Type}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  R.transitions.flatMap fun t =>
    { sign := t.sign, label := ⟨t.band.castSucc, t.prefixValues⟩,
      backgroundNode := none, owner := t.band, region := .band } ::
    ((sourcePrefixTruncation_local C.tree t.sign t.band t.prefixValues t.budget).terms.toList).map
      fun a' =>
        { sign := t.sign, label := PacketLabel.child t.band t.prefixValues a',
          backgroundNode := none, owner := t.band, region := .fringe }

def sourceBackgroundChildUses_local {Tag : Type}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  (List.finRange m).flatMap fun l => [true, false].flatMap fun sign =>
    (List.finRange m).flatMap fun j => R.transitions.flatMap fun t =>
      ((sourcePrefixTruncation_local (C.backgroundAtlas l).tree sign j 0 t.budget).terms.toList).map
        fun a' =>
          { sign := sign, label := PacketLabel.child j 0 a',
            backgroundNode := some l, owner := j, region := .fringe }

theorem mainChild_mem_local {Tag : Type}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (a' : ℝ)
    (ha : a' ∈ (sourcePrefixTruncation_local C.tree t.sign t.band t.prefixValues t.budget).terms) :
    ({sign := t.sign, label := PacketLabel.child t.band t.prefixValues a',
      backgroundNode := none, owner := t.band, region := .fringe} : PacketDomainUse m) ∈
      sourceMainChildUses_local C R := by
  simp only [sourceMainChildUses_local, List.mem_flatMap, List.mem_cons, List.mem_map,
    Finset.mem_toList]
  exact ⟨t, ht, Or.inr ⟨a', ha, rfl⟩⟩

theorem backgroundChild_mem_local {Tag : Type}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (a' : ℝ)
    (ha : a' ∈ (sourcePrefixTruncation_local (C.backgroundAtlas l).tree sign j 0 t.budget).terms) :
    ({sign := sign, label := PacketLabel.child j 0 a',
      backgroundNode := some l, owner := j, region := .fringe} : PacketDomainUse m) ∈
      sourceBackgroundChildUses_local C R := by
  simp only [sourceBackgroundChildUses_local, List.mem_flatMap, List.mem_map, Finset.mem_toList]
  exact ⟨l, by simp, sign, by cases sign <;> simp, j, by simp, t, ht, a', ha, rfl⟩

def sourceZeroPrefixUses_local (m : ℕ) : List (PacketDomainUse m) :=
  [true, false].flatMap fun sign => (List.finRange m).map fun j =>
    { sign := sign, label := ⟨j.castSucc, 0⟩, backgroundNode := none,
      owner := j, region := .band }

/-- Choose the ordinary domain and the finite transition data for this charge chart.
See 04-calculus.tex:34–39,46–53 and 06-additive.tex:1209–1235. -/
def buildInitialPlan_local {Tag : Type}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b) : PlannedPacketRequest C R :=
  (buildInitialSourcePlan C R).toPlannedPacketRequest

theorem buildInitialPlan_local_ordinary_source {Tag : Type}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b) (t : Space n)
    (ht : (fun j => (t j : ℂ)) ∈ (buildInitialPlan_local C R).working.ordinary.larger) :
    t ∈ C.ordinaryDomain :=
  (buildInitialSourcePlan C R).ordinary_source t ht

theorem buildInitialPlan_local_laterExtension {Tag : Type}
    (C : PacketCore Tag F n b) {O R : PacketRequest m n k b}
    (extension : LaterRequestExtension O R) :
    LaterRequestExtension O (buildInitialPlan_local C R).working :=
  buildInitialSourcePlan_laterExtension C extension

/-- Shrink the working ordinary room of a plan into an open set around the
germ point and raise its minimal side weight to at least `w`. -/
def shrinkPlanRoom_local {Tag : Type} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} (P : PlannedPacketRequest C R)
    (U : Set (ComplexSpace n)) (hU : IsOpen U)
    (hb : (fun j => (b j : ℂ)) ∈ U) (w : ℝ) : PlannedPacketRequest C R :=
  let room := bounded_refinement_within_local P.working.ordinary U hU hb
  let Q := room.choose
  have hQ : Q.larger ⊆ P.working.ordinary.smaller := room.choose_spec.1
  { working := { P.working with
      ordinary := Q
      minimumSideWeight := max P.working.minimumSideWeight w
      minimumSideWeight_positive :=
        lt_max_of_lt_left P.working.minimumSideWeight_positive }
    refines := by
      rcases P.refines with ⟨hlabels, hjoins, hder, huse, hside, heps, htrans, hnorm,
        hjet, htaylor, hback, hsmall, _, hreq⟩
      refine ⟨hlabels, hjoins, hder, huse, le_max_of_le_left hside, heps, htrans, hnorm, hjet,
        htaylor, hback, ?_, ?_, hreq⟩
      · intro x hx
        exact hsmall (hQ (Q.closure_inside (subset_closure hx)))
      · intro x hx
        exact R.ordinary.closure_inside (subset_closure (hsmall (hQ hx)))
    comparisons := P.comparisons
    comparisons_clockFree := P.comparisons_clockFree
    buffer_requests := P.buffer_requests
    safe_interval := P.safe_interval
    collar_window := P.collar_window
    truncation := P.truncation
    child_use := P.child_use
    backgroundTruncation := P.backgroundTruncation
    background_child_use := P.background_child_use
    truncation_terms := P.truncation_terms
    backgroundTruncation_terms := P.backgroundTruncation_terms }

theorem shrinkPlanRoom_local_inside {Tag : Type} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} (P : PlannedPacketRequest C R)
    (U : Set (ComplexSpace n)) (hU : IsOpen U)
    (hb : (fun j => (b j : ℂ)) ∈ U) {w : ℝ} :
    (shrinkPlanRoom_local P U hU hb w).working.ordinary.larger ⊆ U :=
  (bounded_refinement_within_local P.working.ordinary U hU hb).choose_spec.2.1

theorem shrinkPlanRoom_local_old {Tag : Type} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} (P : PlannedPacketRequest C R)
    (U : Set (ComplexSpace n)) (hU : IsOpen U)
    (hb : (fun j => (b j : ℂ)) ∈ U) {w : ℝ} :
    (shrinkPlanRoom_local P U hU hb w).working.ordinary.larger ⊆
      P.working.ordinary.larger := fun _ hx =>
  P.working.ordinary.closure_inside
    (subset_closure ((bounded_refinement_within_local P.working.ordinary U hU hb).choose_spec.1 hx))

theorem shrinkPlanRoom_local_later {Tag : Type} {C : PacketCore Tag F n b}
    {R O : PacketRequest m n k b} (P : PlannedPacketRequest C R)
    (U : Set (ComplexSpace n)) (hU : IsOpen U)
    (hb : (fun j => (b j : ℂ)) ∈ U) {w : ℝ} (h : LaterRequestExtension O P.working) :
    LaterRequestExtension O (shrinkPlanRoom_local P U hU hb w).working := by
  have hQ := (bounded_refinement_within_local P.working.ordinary U hU hb).choose_spec.1
  rcases h with ⟨⟨hlabels, hjoins, hder, huse, hside, heps, htrans, hnorm, hjet, htaylor, hback,
    hsmall, hlarge, hreq⟩, hepsilon, hsafe, hcollar, hnormal⟩
  refine ⟨⟨hlabels, hjoins, hder, huse, le_max_of_le_left hside, heps, htrans, hnorm, hjet,
    htaylor, hback, ?_, ?_, hreq⟩, hepsilon, hsafe, hcollar, hnormal⟩
  · intro x hx
    exact hsmall (hQ ((bounded_refinement_within_local P.working.ordinary U hU hb).choose.closure_inside
      (subset_closure hx)))
  · intro x hx
    exact hlarge (P.working.ordinary.closure_inside (subset_closure (hQ hx)))

/-- The common domain of the terminal coefficients used by a request: those of its terminal
domain uses and those of its terminal label pairs. -/
def leafCoefficientRoom_local {Tag : Type} (A : PacketAtlas Tag F n b)
    (W : PacketRequest m n k b) : Set (ComplexSpace n) := by
  classical
  exact (⋂ u ∈ W.domainUses,
    if h : u.label.1 = Fin.last m then (A.coefficient u.sign (leafExponent_local u.label h)).domain
    else univ) ∩
    ⋂ l ∈ W.labels,
      if h : l.2.1 = Fin.last m then (A.coefficient l.1 (l.2.terminalExponent h)).domain
      else univ

theorem isOpen_leafCoefficientRoom_local {Tag : Type} (A : PacketAtlas Tag F n b)
    (W : PacketRequest m n k b) : IsOpen (leafCoefficientRoom_local A W) := by
  unfold leafCoefficientRoom_local
  refine (W.domainUses.finite_toSet.isOpen_biInter fun u _ => ?_).inter
    (isOpen_biInter_finset fun l _ => ?_)
  · split
    · exact (A.coefficient _ _).domain_open
    · exact isOpen_univ
  · split
    · exact (A.coefficient _ _).domain_open
    · exact isOpen_univ

theorem germ_mem_leafCoefficientRoom_local {Tag : Type} (A : PacketAtlas Tag F n b)
    (W : PacketRequest m n k b) : (fun j => (b j : ℂ)) ∈ leafCoefficientRoom_local A W := by
  unfold leafCoefficientRoom_local
  refine ⟨?_, ?_⟩
  · rw [Set.mem_iInter₂]
    intro u _
    split_ifs with h
    · exact (A.coefficient _ _).contains_germ
    · exact Set.mem_univ _
  · rw [Set.mem_iInter₂]
    intro l _
    split_ifs with h
    · exact (A.coefficient _ _).contains_germ
    · exact Set.mem_univ _

/-- The connected terminal coefficient room of a request inside an open set:
for every terminal use and every terminal label pair, the connected component of the germ
point in the coefficient's domain intersected with the set. -/
def leafComponentRoom_local {Tag : Type} (A : PacketAtlas Tag F n b)
    (W : PacketRequest m n k b) (U : Set (ComplexSpace n)) : Set (ComplexSpace n) := by
  classical
  exact (⋂ u ∈ W.domainUses,
    if h : u.label.1 = Fin.last m then
      connectedComponentIn ((A.coefficient u.sign (leafExponent_local u.label h)).domain ∩ U)
        (fun j => (b j : ℂ))
    else univ) ∩
    ⋂ l ∈ W.labels,
      if h : l.2.1 = Fin.last m then
        connectedComponentIn ((A.coefficient l.1 (l.2.terminalExponent h)).domain ∩ U)
          (fun j => (b j : ℂ))
      else univ

theorem leafComponentRoom_open_mem_local {Tag : Type} (A : PacketAtlas Tag F n b)
    (W : PacketRequest m n k b) {U : Set (ComplexSpace n)} (hU : IsOpen U)
    (hb : (fun j => (b j : ℂ)) ∈ U) :
    IsOpen (leafComponentRoom_local A W U) ∧
      (fun j => (b j : ℂ)) ∈ leafComponentRoom_local A W U := by
  refine ⟨?_, ?_⟩
  · unfold leafComponentRoom_local
    refine (W.domainUses.finite_toSet.isOpen_biInter fun u _ => ?_).inter
      (isOpen_biInter_finset fun l _ => ?_)
    · split
      · exact ((A.coefficient _ _).domain_open.inter hU).connectedComponentIn
      · exact isOpen_univ
    · split
      · exact ((A.coefficient _ _).domain_open.inter hU).connectedComponentIn
      · exact isOpen_univ
  · unfold leafComponentRoom_local
    refine ⟨?_, ?_⟩
    · rw [Set.mem_iInter₂]
      intro u _
      split_ifs with h
      · exact mem_connectedComponentIn ⟨(A.coefficient _ _).contains_germ, hb⟩
      · exact Set.mem_univ _
    · rw [Set.mem_iInter₂]
      intro l _
      split_ifs with h
      · exact mem_connectedComponentIn ⟨(A.coefficient _ _).contains_germ, hb⟩
      · exact Set.mem_univ _

/-- If the primitive lift of a packet core determines its determination, the core
has coherence order zero for every family of finite plans. -/
theorem packetCoherence_of_injective_lift_local {Tag : Type}
    (C : PacketCore Tag F n b) (hinj : Function.Injective C.primitiveLift)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R) :
    PacketCoherence C 0 plan := by
  refine ⟨fun R R' ι ι' A A' E E' _ _ => ?_,
    fun R R' ι ι' A A' E E' _ _ => ?_⟩
  refine ⟨⟨[]⟩, ⟨[]⟩, (fun _ h => by cases h), (fun _ h => by cases h),
    fun i i' z a' _ _ _ _ hjet hlift _ _ _ _ r r' => ?_⟩
  have htag : (a'.evaluation (E i)).lift = (a'.evaluation (E' i')).lift := hinj hlift
  have hinput : (A.test i).input z = (A'.test i').input z := by
    simp only [PacketTest.input, hjet.1, hjet.2.1]
  revert r'
  rw [← htag, ← hinput]
  intro r'
  exact Filter.eventuallyEq_of_mem
    (((a'.function.domain_open r.representative).inter
      (a'.function.domain_open r'.representative)).mem_nhds
      ⟨r.contains, r'.contains⟩)
    (a'.function.overlap r.representative r'.representative
      (r.same_lift.trans r'.same_lift.symm))
  -- The flag atoms: the same argument.
  refine ⟨⟨[]⟩, ⟨[]⟩, (fun _ h => by cases h), (fun _ h => by cases h),
    fun i i' z a' _ _ _ _ hjet hlift _ _ _ _ r r' => ?_⟩
  have htag : (a'.evaluation (E i)).lift = (a'.evaluation (E' i')).lift := hinj hlift
  have hinput : (A.test i).input z = (A'.test i').input z := by
    simp only [PacketTest.input, hjet.1, hjet.2.1]
  revert r'
  rw [← htag, ← hinput]
  intro r'
  exact Filter.eventuallyEq_of_mem
    (((a'.function.domain_open r.representative).inter
      (a'.function.domain_open r'.representative)).mem_nhds
      ⟨r.contains, r'.contains⟩)
    (a'.function.overlap r.representative r'.representative
      (r.same_lift.trans r'.same_lift.symm))

/-! ### Plans and dispersal assembly for additive charge data -/

/-- The largest nonnegative transition budget of a request. -/
def maxTransitionBudget_local (W : PacketRequest m n k b) : ℝ :=
  W.transitions.foldr (fun t s => max (max 0 t.budget) s) 0

theorem maxTransitionBudget_nonneg_local (W : PacketRequest m n k b) :
    0 ≤ maxTransitionBudget_local W := by
  unfold maxTransitionBudget_local
  generalize W.transitions = l
  induction l with
  | nil => exact le_rfl
  | cons _ _ ih => exact ih.trans (le_max_right _ _)

/-- The largest total size of the prefix of a transition of a request. -/
def maxPrefixMass_local (W : PacketRequest m n k b) : ℝ :=
  W.transitions.foldr (fun t s => max (∑ l, |t.prefixValues l|) s) 0

theorem maxPrefixMass_nonneg_local (W : PacketRequest m n k b) :
    0 ≤ maxPrefixMass_local W := by
  unfold maxPrefixMass_local
  generalize W.transitions = l
  induction l with
  | nil => exact le_rfl
  | cons _ _ ih => exact ih.trans (le_max_right _ _)

/-- The largest length of a requested independent derivative. -/
def maxDerivativeLength_local (W : PacketRequest m n k b) : ℕ :=
  W.derivatives.sup List.length

/-- Requested labels of a band at most the outer leading node whose raw function is
the central function: the root, and present labels of bands up to the outer leading node. -/
def additiveLabelCentral (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (pd : AdditivePrefixData F n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) : Prop :=
  j.val = 0 ∨ (¬ labelAbsent_local (additiveTree X G word pd) sign ⟨j.castSucc, α⟩ ∧
    j.val ≤ (additiveOuterLeadNode hmodel G).val)

/-- Present labels after the outer leading node. -/
def additiveLabelPrefix (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (pd : AdditivePrefixData F n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) : Prop :=
  j.val ≠ 0 ∧ ¬ labelAbsent_local (additiveTree X G word pd) sign ⟨j.castSucc, α⟩ ∧
    (additiveOuterLeadNode hmodel G).val < j.val

/-- Absent labels other than the root: their raw functions vanish. -/
def additiveLabelAbsent (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (pd : AdditivePrefixData F n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) : Prop :=
  j.val ≠ 0 ∧ labelAbsent_local (additiveTree X G word pd) sign ⟨j.castSucc, α⟩

theorem additiveLabel_cover (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (pd : AdditivePrefixData F n b) (sign : Bool) (j : Fin m) (α : Space j.val) :
    additiveLabelCentral hmodel X G word pd sign j α ∨
      additiveLabelPrefix hmodel X G word pd sign j α ∨
      additiveLabelAbsent X G word pd sign j α := by
  unfold additiveLabelCentral additiveLabelPrefix additiveLabelAbsent
  by_cases h0 : j.val = 0
  · exact Or.inl (Or.inl h0)
  by_cases ha : labelAbsent_local (additiveTree X G word pd) sign ⟨j.castSucc, α⟩
  · exact Or.inr (Or.inr ⟨h0, ha⟩)
  by_cases hl : j.val ≤ (additiveOuterLeadNode hmodel G).val
  · exact Or.inl (Or.inr ⟨ha, hl⟩)
  · exact Or.inr (Or.inl ⟨h0, ha, by omega⟩)

/-- The working ordinary room of an additive plan: inside the additive chart data's
domain, with the bounded arguments in the charge room, inside the room of the prefix data,
and inside the connected components of the germ point in the domains of the terminal
coefficients used, taken within that room (the terminal identity is local:
`06-additive.tex:1738–1739`). -/
def additivePlanRoom (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) {E : FlagChartExtension D}
    (Y : AdditiveChartData G E)
    (pd : AdditivePrefixData F n b)
    (W : PacketRequest m n k b) : Set (ComplexSpace n) :=
  additiveBoxRoom X Y ∩
    (leafComponentRoom_local (additiveRawJet hmodel X G word Y pd).toPacketAtlas W
      (additiveBoxRoom X Y ∩ pd.room W) ∩ pd.room W)

theorem isOpen_additivePlanRoom (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {E : FlagChartExtension D} (Y : AdditiveChartData G E)
    (pd : AdditivePrefixData F n b)
    (W : PacketRequest m n k b) :
    IsOpen (additivePlanRoom hmodel X G word Y pd W) :=
  (isOpen_additiveBoxRoom X Y).inter
    ((leafComponentRoom_open_mem_local _ W ((isOpen_additiveBoxRoom X Y).inter (pd.room_open W))
      ⟨germ_mem_additiveBoxRoom X Y, pd.germ_mem_room W⟩).1.inter (pd.room_open W))

theorem germ_mem_additivePlanRoom (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {E : FlagChartExtension D} (Y : AdditiveChartData G E)
    (pd : AdditivePrefixData F n b)
    (W : PacketRequest m n k b) :
    (fun j => (b j : ℂ)) ∈ additivePlanRoom hmodel X G word Y pd W :=
  ⟨germ_mem_additiveBoxRoom X Y,
    (leafComponentRoom_open_mem_local _ W ((isOpen_additiveBoxRoom X Y).inter (pd.room_open W))
      ⟨germ_mem_additiveBoxRoom X Y, pd.germ_mem_room W⟩).2, pd.germ_mem_room W⟩

/-- The finite request plans of an additive raw jet. -/
def additiveRequestPlan (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {E : FlagChartExtension D} (Y : AdditiveChartData G E)
    (pd : AdditivePrefixData F n b) :
    ∀ R' : PacketRequest m n k b,
      PlannedPacketRequest
        ((additiveRawJet hmodel X G word Y pd).toCore
          (additiveMap_nodes_pos hmodel G)) R' :=
  fun R' =>
    let core := (additiveRawJet hmodel X G word Y pd).toCore
      (additiveMap_nodes_pos hmodel G)
    let P := buildInitialPlan_local core R'
    fitPlanRoom P
      (additivePlanRoom hmodel X G word Y pd P.working)
      (isOpen_additivePlanRoom hmodel X G word Y pd P.working)
      (germ_mem_additivePlanRoom hmodel X G word Y pd P.working)
      (pd.sideWeight P.working)

/-- Fitting the selected additive chart preserves its held request items.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:141–158. -/
theorem additiveRequestPlan_held (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {E : FlagChartExtension D} (Y : AdditiveChartData G E) (pd : AdditivePrefixData F n b) :
    PreparationKeepsHeld ((additiveRawJet hmodel X G word Y pd).toCore (additiveMap_nodes_pos hmodel G)) (fun R => (additiveRequestPlan hmodel X G word Y pd R).working) := by
  intro L R zeros kept
  obtain ⟨⟨labels, uses, normalizations, transitions, earlierTransitions⟩, entries⟩ :=
    buildInitialSourcePlan_keepsHeld ((additiveRawJet hmodel X G word Y pd).toCore (additiveMap_nodes_pos hmodel G)) zeros kept
  exact ⟨⟨labels, uses, normalizations, transitions, earlierTransitions⟩, entries⟩

#print axioms additiveRequestPlan_held

/-- The closed ordinary room of each planned request lies in every set which
contains the closed prefix room. Source: 04-calculus.tex:46–53. -/
theorem additiveRequestPlan_closure (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {E : FlagChartExtension D} (Y : AdditiveChartData G E)
    (pd : AdditivePrefixData F n b) {U : Set (ComplexSpace n)}
    (inside : ∀ W : PacketRequest m n k b, closure (pd.room W) ⊆ U)
    (R' : PacketRequest m n k b) :
    closure (additiveRequestPlan hmodel X G word Y pd R').working.ordinary.larger ⊆ U :=
  (closure_mono fun _ hz => (fitPlanRoom_inside _ _
    (isOpen_additivePlanRoom hmodel X G word Y pd _)
    (germ_mem_additivePlanRoom hmodel X G word Y pd _) hz).2.2).trans (inside _)

theorem additiveRequestPlan_chart (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {E : FlagChartExtension D} (Y : AdditiveChartData G E)
    (pd : AdditivePrefixData F n b)
    (R' : PacketRequest m n k b) :
    (additiveRequestPlan hmodel X G word Y pd R').working.ordinary.larger ⊆
      E.domain :=
  fun _ hz => (fitPlanRoom_inside _ _
    (isOpen_additivePlanRoom hmodel X G word Y pd _)
    (germ_mem_additivePlanRoom hmodel X G word Y pd _) hz).1.1.1.1.1

theorem additiveRequestPlan_ordinary_room (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {E : FlagChartExtension D} (Y : AdditiveChartData G E)
    (pd : AdditivePrefixData F n b)
    (R' : PacketRequest m n k b) (t : Space n)
    (ht : (fun j => (t j : ℂ)) ∈
      (additiveRequestPlan hmodel X G word Y pd R').working.ordinary.larger) :
    t ∈ ((additiveRawJet hmodel X G word Y pd).toCore
      (additiveMap_nodes_pos hmodel G)).ordinaryDomain :=
  fitPlanRoom_source _ _
    (isOpen_additivePlanRoom hmodel X G word Y pd _)
    (germ_mem_additivePlanRoom hmodel X G word Y pd _)
    (buildInitialPlan_local_ordinary_source _ R') t ht

theorem additiveRequestPlan_later (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {E : FlagChartExtension D} (Y : AdditiveChartData G E)
    (pd : AdditivePrefixData F n b)
    {O R' : PacketRequest m n k b}
    (h : LaterRequestExtension O R') :
    LaterRequestExtension O
      (additiveRequestPlan hmodel X G word Y pd R').working :=
  fitPlanRoom_later _ _
    (isOpen_additivePlanRoom hmodel X G word Y pd _)
    (germ_mem_additivePlanRoom hmodel X G word Y pd _) h
    (buildInitialPlan_local_laterExtension _ h)

end Helpers

end Hilbert16.AdditiveA
