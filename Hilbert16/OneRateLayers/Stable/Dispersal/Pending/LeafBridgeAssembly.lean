import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.FlagEvaluationAdd
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoeff
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoordinate
import Hilbert16.OneRateLayers.Pending.FlagEvaluationInverse
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.OneRateLayers.Pending.FlagEvaluationOrdinary
import Hilbert16.OneRateLayers.Pending.LayerEvaluation
import Hilbert16.OneRateLayers.Pending.LayerLeadIndex
import Hilbert16.OneRateLayers.Pending.LeafBridgeAssembly
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ChartDataRoomGerm
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ChartDataRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableBoxOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableBoxRoomGerm
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableClockPrimary
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableExponentPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableFactorAnalytic
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableValueAnalytic
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableValueWide
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WideRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableLeafBridge
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-!
# The terminal coefficients of the extracted stable array

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

private theorem sba_germ_congr {g₁ g₂ : Space n → ℂ} (h : g₁ =ᶠ[nhds b] g₂) :
    ordinaryGermAt b g₁ = ordinaryGermAt b g₂ := by
  unfold ordinaryGermAt
  by_cases h₁ : AnalyticAt ℝ g₁ b
  · have h₂ : AnalyticAt ℝ g₂ b := h₁.congr h
    rw [dite_eq_left h₁, dite_eq_left h₂]
    exact (ComplexOrdinaryGerm.ofFun_eq_iff h₁ h₂).2 h
  · have h₂ : ¬ AnalyticAt ℝ g₂ b := fun h₂ => h₁ (h₂.congr h.symm)
    rw [dite_eq_right h₁, dite_eq_right h₂]

private theorem sba_flagConstant_congr {g₁ g₂ : Space n → ℂ}
    (h : g₁ =ᶠ[nhds b] g₂) :
    flagConstant (b := b) m g₁ = flagConstant (b := b) m g₂ := by
  unfold flagConstant
  rw [sba_germ_congr h]

private theorem sba_clock_primary {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} :
    A.clockExpression 0 = .primary (stable_clock_primary A).choose :=
  (stable_clock_primary A).choose_spec

private theorem sba_count_neZero (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} :
    NeZero (stablePresentation X C word (stableChartData A) 0 0).count :=
  ⟨by
    show (stablePresentation X C word (stableChartData A) 0 0).count ≠ 0
    change m + 3 ≠ 0
    omega⟩

attribute [local instance] sba_count_neZero

private theorem sba_lit_zero : (0 : Fin (m + 3)).val = 0 := rfl

private theorem sba_lit_one : (1 : Fin (m + 3)).val = 1 := by simp

private theorem sba_lit_two : (2 : Fin (m + 3)).val = 2 := by simp

private theorem sba_formalDecay_eq {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} :
    formalDecay D (A.clockExpression 0) =
      flagMonomial (b := b) m (stablePrimary A).coefficient *
        flagConstant (b := b) m (fun t => ((Real.exp (-(stablePrimary A).ordinary.value t) : ℝ) : ℂ)) := by
  rw [sba_clock_primary]
  rfl

private theorem sba_stableSlotZero (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}
    (Y : StableChartData A E) :
    (stablePresentation X C word Y 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 0) =
      flagMonomial (b := b) m (stablePrimary A).coefficient *
        flagConstant (b := b) m (fun t => ((Real.exp (-(stablePrimary A).ordinary.value t) : ℝ) : ℂ)) := by
  let P := stablePresentation X C word Y 0 0
  letI : NeZero P.count := sba_count_neZero X C word (A := A)
  have hc : P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 0) =
      flagMonomial (b := b) m (P.exponent (0 : Fin (m + 3))) *
        flagConstant (b := b) m (fun s => P.factor (0 : Fin (m + 3)) (complexify s)) :=
    P.flagEvaluation_coordinate (0 : Fin (m + 3))
  have hex : P.exponent (0 : Fin (m + 3)) = (stablePrimary A).coefficient := by
    rfl
  rw [hc, hex]
  congr 1
  apply sba_flagConstant_congr
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds b E.radius_positive) fun s hs => ?_
  show stableFactor Y 0 (complexify s) = _
  dsimp only
  have hcl := sba_clock_primary (A := A)
  have hval : clockOrdinaryPart (A.clockExpression 0) s = (stablePrimary A).ordinary.value s := by
    rw [hcl]
    rfl
  rw [show stableFactor Y 0 (complexify s) = Complex.exp (-Y.clock.value (complexify s)) by
    simp [stableFactor]]
  rw [Y.clock.real_agreement s hs, hval, Complex.ofReal_exp, Complex.ofReal_neg]

private theorem sba_stableSlotTwo (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}
    (Y : StableChartData A E) :
    (stablePresentation X C word Y 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2) =
      flagMonomial (b := b) m (F.coefficient (stableLeadNode A)) *
        flagConstant (b := b) m (fun t => ((Real.exp (-D.background t (stableLeadNode A)) /
          stableLeadCoeff A : ℝ) : ℂ)) := by
  let P := stablePresentation X C word Y 0 0
  letI : NeZero P.count := sba_count_neZero X C word (A := A)
  have hc : P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2) =
      flagMonomial (b := b) m (P.exponent (2 : Fin (m + 3))) *
        flagConstant (b := b) m (fun s => P.factor (2 : Fin (m + 3)) (complexify s)) :=
    P.flagEvaluation_coordinate (2 : Fin (m + 3))
  have hex : P.exponent (2 : Fin (m + 3)) = F.coefficient (stableLeadNode A) := by
    change stableExponent A (2 : Fin (m + 3)) = F.coefficient (stableLeadNode A)
    have h0 : (2 : Fin (m + 3)).val ≠ 0 := by rw [sba_lit_two]; omega
    have h1 : (2 : Fin (m + 3)).val ≠ 1 := by rw [sba_lit_two]; omega
    unfold stableExponent
    rw [if_neg h0, if_neg h1, if_pos sba_lit_two]
  rw [hc, hex]
  congr 1
  apply sba_flagConstant_congr
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds b E.radius_positive) fun s hs => ?_
  show stableFactor Y 2 (complexify s) = _
  dsimp only
  rw [show stableFactor Y 2 (complexify s) =
      Complex.exp (-E.background (complexify s) (stableLeadNode A)) /
        (stableLeadCoeff A : ℂ) by
      have h0 : (2 : Fin (m + 3)).val ≠ 0 := by rw [sba_lit_two]; omega
      have h1 : (2 : Fin (m + 3)).val ≠ 1 := by rw [sba_lit_two]; omega
      unfold stableFactor
      rw [if_neg h0, if_neg h1, if_pos sba_lit_two]]
  rw [E.real_agreement s hs, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_neg]

private theorem sba_stableSlotOne (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D}
    {E : FlagChartExtension D} (Y : StableChartData A E) :
    (stablePresentation X C word Y 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 1) =
      flagMonomial (b := b) m ((stablePrimary A).coefficient - F.coefficient (stableLeadNode A)) *
        flagConstant (b := b) m (fun t => ((Real.exp (D.background t (stableLeadNode A) -
          (stablePrimary A).ordinary.value t) : ℝ) : ℂ)) := by
  let P := stablePresentation X C word Y 0 0
  letI : NeZero P.count := sba_count_neZero X C word (A := A)
  have hc : P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 1) =
      flagMonomial (b := b) m (P.exponent (1 : Fin (m + 3))) *
        flagConstant (b := b) m (fun s => P.factor (1 : Fin (m + 3)) (complexify s)) :=
    P.flagEvaluation_coordinate (1 : Fin (m + 3))
  have hex : P.exponent (1 : Fin (m + 3)) =
      (stablePrimary A).coefficient - F.coefficient (stableLeadNode A) := by
    change stableExponent A (1 : Fin (m + 3)) =
      (stablePrimary A).coefficient - F.coefficient (stableLeadNode A)
    have h0 : (1 : Fin (m + 3)).val ≠ 0 := by rw [sba_lit_one]; omega
    unfold stableExponent
    rw [if_neg h0, if_pos sba_lit_one]
  rw [hc, hex]
  congr 1
  apply sba_flagConstant_congr
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds b E.radius_positive) fun s hs => ?_
  show stableFactor Y 1 (complexify s) = _
  dsimp only
  have hcl := sba_clock_primary (A := A)
  have hval : clockOrdinaryPart (A.clockExpression 0) s = (stablePrimary A).ordinary.value s := by
    rw [hcl]
    rfl
  rw [show stableFactor Y 1 (complexify s) =
      Complex.exp (E.background (complexify s) (stableLeadNode A) - Y.clock.value (complexify s)) by
    have h0 : (1 : Fin (m + 3)).val ≠ 0 := by rw [sba_lit_one]; omega
    unfold stableFactor
    rw [if_neg h0, if_pos sba_lit_one]]
  rw [E.real_agreement s hs, Y.clock.real_agreement s hs, hval,
    Complex.ofReal_exp, Complex.ofReal_sub]

private theorem sba_complexify_real_sum {ι n : ℕ} (c : Fin ι → ℝ) (f : Fin ι → Space n) :
    ∑ j, (c j : ℂ) • complexify (f j) = complexify (∑ j, c j • f j) := by
  funext i
  simp [complexify, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_mul]

private theorem sba_stableComplexLayout_real (C : StableCertificate K S) (y : Space a) :
    stableComplexLayout C (complexify y) =
      ((stableClock C y : ℂ), stableBoundedArguments C y) := by
  classical
  have hdecomp : y = ∑ j, y j • (Pi.single j (1 : ℝ)) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  have hmap : C.layout y = ∑ j, y j • C.layout (Pi.single j (1 : ℝ)) := by
    calc
      C.layout y = C.layout (∑ j, y j • (Pi.single j (1 : ℝ))) := congrArg C.layout hdecomp
      _ = ∑ j, C.layout (y j • (Pi.single j (1 : ℝ))) := map_sum C.layout _ _
      _ = ∑ j, y j • C.layout (Pi.single j (1 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact C.layout.map_smul (y j) (Pi.single j (1 : ℝ))
  apply Prod.ext
  · simp [stableComplexLayout, stableDirection, stableClock, hmap, Prod.fst_sum,
      smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, complexify]
  · simp only [stableComplexLayout, Prod.snd_sum, stableDirection, stableBoundedDirection,
      stableBoundedArguments, complexify]
    rw [hmap]
    simp only [Prod.snd_sum, Prod.fst_sum]
    apply Prod.ext
    · simp only [Prod.fst_sum]
      simp [Complex.ofReal_sum, Complex.ofReal_mul, smul_eq_mul]
    · simp only [Prod.snd_sum]
      exact sba_complexify_real_sum (fun j => y j)
        (fun j => (C.layout (Pi.single j (1 : ℝ))).2.2)

private theorem sba_analyticAt_stableBoundedPointAt {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}
    (Y : StableChartData A E) (w : ComplexSpace n) (hw : w ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z => stableBoundedPointAt Y z) w := by
  change w ∈ (E.domain ∩ Y.clock.domain) ∩ ⋂ j, (Y.bounded j).domain at hw
  have hboundedValues : AnalyticAt ℂ
      (fun z : ComplexSpace n => fun j : Fin a => (Y.bounded j).value z) w := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hj : w ∈ (Y.bounded j).domain := Set.mem_iInter.mp hw.2 j
    exact (Y.bounded j).analytic _ hj
  let layoutCLM : ComplexSpace a →L[ℂ] ℂ × StableBoundedPoint S :=
    LinearMap.toContinuousLinearMap
      { toFun := stableComplexLayout C
        map_add' := by
          intro x z
          simp [stableComplexLayout, Finset.sum_add_distrib, add_smul]
        map_smul' := by
          intro c x
          simp [stableComplexLayout, Finset.smul_sum, smul_smul] }
  have hlayout : AnalyticAt ℂ
      (fun z : ComplexSpace n =>
        stableComplexLayout C (fun j => (Y.bounded j).value z)) w :=
    layoutCLM.analyticAt _ |>.comp hboundedValues
  have hpart : AnalyticAt ℂ
      (fun z : ComplexSpace n =>
        (stableComplexLayout C (fun j => (Y.bounded j).value z)).2) w :=
    analyticAt_snd.comp hlayout
  change AnalyticAt ℂ (fun z =>
    (stableComplexLayout C (fun j => (Y.bounded j).value z)).2) w
  exact hpart

private theorem sba_stableChargeDerivative_analyticOnNhd {c : ℕ → ℕ → StableBoundedPoint S → ℂ}
    {U : Set (StableBoundedPoint S)} (hU : IsOpen U)
    (hc : ∀ k j, AnalyticOnNhd ℂ (c k j) U) (v : StableArguments S.ordinaryDimension)
    (k j : ℕ) : AnalyticOnNhd ℂ (stableChargeDerivative v c k j) U := by
  let dir : StableBoundedPoint S := stableBoundedDirection v
  have hderiv : AnalyticOnNhd ℂ (fun w => fderiv ℂ (c k j) w dir) U :=
    (ContinuousLinearMap.apply ℂ ℂ dir).comp_analyticOnNhd ((hc k j).fderiv_of_isOpen hU)
  change AnalyticOnNhd ℂ (fun w => (v.1 : ℂ) *
    (-(k : ℂ) * c k j w +
      (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) w)) +
    fderiv ℂ (c k j) w dir) U
  refine (analyticOnNhd_const.mul ?_).add hderiv
  by_cases hj : j = 0
  · subst hj
    refine AnalyticOnNhd.congr hU
      (analyticOnNhd_const (v := -(k : ℂ)).mul (hc k 0)) ?_
    intro w _
    simp
  · simp only [ite_eq_right hj]
    exact (analyticOnNhd_const.mul (hc k j)).add
      (analyticOnNhd_const.mul (hc k (j - 1)))

private theorem sba_stableJetCoefficient_analyticOnNhd (X : StableChargeDescription Φ)
    {C : StableCertificate K S}
    (word : List (Fin a)) :
    ∀ i j, AnalyticOnNhd ℂ (stableJetCoefficient C word X.coefficient i j)
      (stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) := by
  let U := stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)
  have hU : IsOpen U := isOpen_stableBoundedBox S _ _
  induction word with
  | nil =>
    intro i j
    exact X.analytic i j
  | cons r rest ih =>
    intro i j
    exact sba_stableChargeDerivative_analyticOnNhd hU ih
      (C.layout (Pi.single r 1)) i j

private theorem sba_stableTripleJetCoefficient_analyticOnNhd (X : StableChargeDescription Φ)
    {C : StableCertificate K S} (word : List (Fin a)) (κ : ℕ) :
    ∀ l j, AnalyticOnNhd ℂ (stableTripleJetCoefficient C word X.coefficient κ l j)
      (stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) := by
  intro l j
  by_cases hl : l = 0
  · subst hl
    have hfun : stableTripleJetCoefficient C word X.coefficient κ 0 j =
        stableJetCoefficient C word X.coefficient κ j := by
      funext w
      show (if (0 : ℕ) = 0 then stableJetCoefficient C word X.coefficient κ j w else 0) =
        stableJetCoefficient C word X.coefficient κ j w
      exact ite_eq_left rfl
    rw [hfun]
    exact sba_stableJetCoefficient_analyticOnNhd (C := C) X word κ j
  · have hzero : stableTripleJetCoefficient C word X.coefficient κ l j = fun _ => 0 := by
      funext w
      simp [stableTripleJetCoefficient, hl]
    rw [hzero]
    intro w _
    exact analyticAt_const

private theorem sba_stableBoundedPoint_real_early {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}
    (Y : StableChartData A E) {t : Space n} (ht : t ∈ Metric.ball b E.radius) :
    stableBoundedPointAt Y (complexify t) = stableBoundedArguments C (A.boundedArguments t) := by
  have hfun : (fun j : Fin a => (Y.bounded j).value (complexify t)) =
      complexify (A.boundedArguments t) := funext fun j => (Y.bounded j).real_agreement t ht
  unfold stableBoundedPointAt
  rw [hfun, sba_stableComplexLayout_real]

private theorem sba_mem_wideRoom_early {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} (hC : B.Compatible C) :
    ((0 : Fin (m + 3) → ℂ), complexify b) ∈
      stableWideRoom (B := B) (stableChartData A) := by
  have hbox := germ_mem_stableBoxRoom (B := B) (C := C) (A := A) hC (stableChartData A)
  have hmargin : 0 ≤ stableBoxMargin B A := by
    unfold stableBoxMargin
    exact le_max_left _ _
  refine ⟨hbox.1, ?_, ?_⟩
  · exact stableBoundedBox_mono (by linarith [B.input_positive, hmargin])
      (by linarith [B.parameter_positive, hmargin]) hbox.2
  · simp [stableTheta]

private theorem sba_stableTripleJetCoefficient_eval (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} (κ ℓ d : ℕ) :
    (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
        (fun y => stableTripleJetCoefficient C word X.coefficient κ ℓ d
          (stableBoundedPointAt (stableChartData A) y.2)) =
      flagConstant (b := b) m (fun t => stableTripleJetCoefficient C word X.coefficient κ ℓ d
        (stableBoundedArguments C (A.boundedArguments t))) := by
  let Y := stableChartData A
  let P := stablePresentation X C word Y 0 0
  let Ω := stableWideRoom (B := B) Y
  let V : Set (ComplexSpace n) := {w | ((0 : Fin (m + 3) → ℂ), w) ∈ Ω}
  have hΩ : IsOpen Ω := isOpen_stableWideRoom (B := B) (A := A) Y
  have h0 : ((0 : Fin (m + 3) → ℂ), complexify b) ∈ Ω := by
    simpa [Ω] using sba_mem_wideRoom_early (A := A) hC
  have hmap : Continuous (fun w : ComplexSpace n => ((0 : Fin (m + 3) → ℂ), w)) :=
    continuous_const.prodMk continuous_id
  have hV : IsOpen V := hΩ.preimage hmap
  have hbV : complexify b ∈ V := h0
  have hanalytic : AnalyticOnNhd ℂ
      (fun w : ComplexSpace n => stableTripleJetCoefficient C word X.coefficient κ ℓ d
        (stableBoundedPointAt Y w)) V := by
    intro w hw
    have hroom : ((0 : Fin (m + 3) → ℂ), w) ∈ Ω := hw
    have hjet : AnalyticAt ℂ (stableTripleJetCoefficient C word X.coefficient κ ℓ d)
        (stableBoundedPointAt Y w) :=
      sba_stableTripleJetCoefficient_analyticOnNhd (C := C) X word κ ℓ d
        (stableBoundedPointAt Y w) hroom.2.1
    exact hjet.comp (sba_analyticAt_stableBoundedPointAt Y w hroom.1)
  have heval := P.flagEvaluation_ordinary
    (h := fun w => stableTripleJetCoefficient C word X.coefficient κ ℓ d
      (stableBoundedPointAt Y w)) hV hbV hanalytic
  rw [heval]
  apply sba_flagConstant_congr
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds b (stableChartExtension A).radius_positive)
    fun t ht => ?_
  change stableTripleJetCoefficient C word X.coefficient κ ℓ d
      (stableBoundedPointAt Y (complexify t)) =
    stableTripleJetCoefficient C word X.coefficient κ ℓ d
      (stableBoundedArguments C (A.boundedArguments t))
  rw [sba_stableBoundedPoint_real_early Y ht]

private theorem sba_stableBoundedPoint_real {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}
    (Y : StableChartData A E) {t : Space n} (ht : t ∈ Metric.ball b E.radius) :
    stableBoundedPointAt Y (complexify t) = stableBoundedArguments C (A.boundedArguments t) := by
  have hfun : (fun j : Fin a => (Y.bounded j).value (complexify t)) =
      complexify (A.boundedArguments t) := funext fun j => (Y.bounded j).real_agreement t ht
  unfold stableBoundedPointAt
  rw [hfun, sba_stableComplexLayout_real]

private theorem sba_germ_one : ordinaryGermAt b (fun _ => (1 : ℂ)) = 1 := by
  unfold ordinaryGermAt
  rw [dif_pos analyticAt_const]
  apply Subtype.ext
  rfl

private theorem sba_smallAnalytic_of_open {E : FlagChartExtension D}
    (P : FlagPresentation E) {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    {Ω : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hΩ : IsOpen Ω)
    (h0 : ((0 : Fin P.count → ℂ), complexify b) ∈ Ω) (hf : AnalyticOnNhd ℂ f Ω) :
    P.SmallAnalytic f := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp (hΩ.mem_nhds h0)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hu
  have hcv : complexify b ∈ interior v := mem_interior_iff_mem_nhds.mpr hv
  refine ⟨ρ, interior v, hρ, isOpen_interior, hcv, ?_⟩
  refine hf.mono ?_
  exact (Set.prod_mono hball interior_subset).trans huv

private theorem sba_flagEvaluation_one {E : FlagChartExtension D}
    (P : FlagPresentation E) : P.flagEvaluation (fun _ => (1 : ℂ)) = 1 := by
  have h := P.flagEvaluation_ordinary (V := Set.univ) (h := fun _ : ComplexSpace n => (1 : ℂ))
    isOpen_univ (Set.mem_univ _) analyticOnNhd_const
  have hc : flagConstant (b := b) m (fun _ : Space n => (1 : ℂ)) = 1 := by
    unfold flagConstant
    rw [sba_germ_one, map_one]
  simpa [hc] using h

private theorem sba_theta_analyticAt {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}
    (Y : StableChartData A E) (y : (Fin (m + 3) → ℂ) × ComplexSpace n)
    (hy : y.2 ∈ Y.ordinaryDomain) : AnalyticAt ℂ (stableTheta Y) y := by
  have hclockDom : y.2 ∈ Y.clock.domain := by
    change y.2 ∈ (E.domain ∩ Y.clock.domain) ∩ ⋂ j, (Y.bounded j).domain at hy
    exact hy.1.2
  have hsmall : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1) y :=
    analyticAt_fst
  have hratio : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      ∑ l : Fin m, (stableRatioCoeff A l : ℂ) * z.1 (stableRatioIndex l)) y :=
    Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.mul ((analyticAt_pi_iff.mp hsmall) (stableRatioIndex l))
  have hclock : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value z.2) y :=
    (Y.clock.analytic _ hclockDom).comp analyticAt_snd
  have hcoord : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 2) y :=
    (analyticAt_pi_iff.mp hsmall) 2
  have hcorrection : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value z.2 * z.1 2) y :=
    hclock.mul hcoord
  change AnalyticAt ℂ (fun z =>
    (∑ l : Fin m, (stableRatioCoeff A l : ℂ) * z.1 (stableRatioIndex l)) +
      Y.clock.value z.2 * z.1 2) y
  exact hratio.add hcorrection

private theorem sba_mem_wideRoom {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} (hC : B.Compatible C) :
    ((0 : Fin (m + 3) → ℂ), complexify b) ∈
      stableWideRoom (B := B) (stableChartData A) := by
  have hbox := germ_mem_stableBoxRoom (B := B) (C := C) (A := A) hC (stableChartData A)
  have hmargin : 0 ≤ stableBoxMargin B A := by
    unfold stableBoxMargin
    exact le_max_left _ _
  refine ⟨hbox.1, ?_, ?_⟩
  · exact stableBoundedBox_mono (by linarith [B.input_positive, hmargin])
      (by linarith [B.parameter_positive, hmargin]) hbox.2
  · simp [stableTheta]

private theorem sba_mem_wideRoom_data {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}
    (Y : StableChartData A E) (hC : B.Compatible C) :
    ((0 : Fin (m + 3) → ℂ), complexify b) ∈ stableWideRoom (B := B) Y := by
  have hbox := germ_mem_stableBoxRoom (B := B) (C := C) (A := A) hC Y
  have hmargin : 0 ≤ stableBoxMargin B A := by
    unfold stableBoxMargin
    exact le_max_left _ _
  refine ⟨hbox.1, ?_, ?_⟩
  · exact stableBoundedBox_mono (by linarith [B.input_positive, hmargin])
      (by linarith [B.parameter_positive, hmargin]) hbox.2
  · simp [stableTheta]

private theorem sba_unit_ne {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}
    (Y : StableChartData A E) {y : (Fin (m + 3) → ℂ) × ComplexSpace n}
    (hy : y ∈ stableWideRoom (B := B) Y) : 1 + stableTheta Y y ≠ 0 := by
  intro h
  have h1 : stableTheta Y y = -1 := by linear_combination h
  have h2 := hy.2.2
  rw [h1, norm_neg, norm_one] at h2
  norm_num at h2

private theorem sba_stableTheta_inverse (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A (stableChartExtension A)) :
    (stablePresentation X C word Y 0 0).flagEvaluation
        (fun y => (1 + stableTheta Y y)⁻¹) =
      Ring.inverse ((stablePresentation X C word Y 0 0).flagEvaluation
        (fun y => 1 + stableTheta Y y)) := by
  let P := stablePresentation X C word Y 0 0
  letI : NeZero P.count := sba_count_neZero X C word (A := A)
  let Ω := stableWideRoom (B := B) Y
  have hΩ : IsOpen Ω := isOpen_stableWideRoom (B := B) (A := A) Y
  have h0 : ((0 : Fin (m + 3) → ℂ), complexify b) ∈ Ω := by
    simpa [Ω] using sba_mem_wideRoom_data Y hC
  have hSA : ∀ f : (Fin (m + 3) → ℂ) × ComplexSpace n → ℂ,
      AnalyticOnNhd ℂ f Ω → P.SmallAnalytic f :=
    fun f hf => sba_smallAnalytic_of_open P hΩ h0 hf
  have htheta : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      1 + stableTheta Y y) Ω := by
    intro y hy
    exact analyticAt_const.add (sba_theta_analyticAt Y y hy.1)
  have hinv : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (1 + stableTheta Y y)⁻¹) Ω := by
    intro y hy
    exact (analyticAt_const.add (sba_theta_analyticAt Y y hy.1)).inv (sba_unit_ne Y hy)
  have hfg : ∃ (ρ : ℝ) (V : Set (ComplexSpace n)), 0 < ρ ∧ IsOpen V ∧
      complexify b ∈ V ∧ ∀ y ∈ Metric.ball (0 : Fin (m + 3) → ℂ) ρ ×ˢ V,
        (1 + stableTheta Y y) * (1 + stableTheta Y y)⁻¹ = 1 := by
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp (hΩ.mem_nhds h0)
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hu
    have hcv : complexify b ∈ interior v := mem_interior_iff_mem_nhds.mpr hv
    refine ⟨ρ, interior v, hρ, isOpen_interior, hcv, ?_⟩
    intro y hy
    have hy' : y ∈ u ×ˢ v := (Set.prod_mono hball interior_subset) hy
    have hyΩ : y ∈ Ω := huv hy'
    have hyWide : y ∈ stableWideRoom (B := B) Y := by simpa [Ω] using hyΩ
    exact mul_inv_cancel₀ (sba_unit_ne Y hyWide)
  exact P.flagEvaluation_inverse (hSA _ htheta) (hSA _ hinv) hfg

private theorem sba_germ_zero : ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
  unfold ordinaryGermAt
  rw [dif_pos analyticAt_const]
  rfl

private theorem sba_flagEvaluation_zero {E : FlagChartExtension D}
    (P : FlagPresentation E) : P.flagEvaluation (fun _ => (0 : ℂ)) = 0 := by
  have h := P.flagEvaluation_ordinary (V := Set.univ) (h := fun _ : ComplexSpace n => (0 : ℂ))
    isOpen_univ (Set.mem_univ _) analyticOnNhd_const
  have hc : flagConstant (b := b) m (fun _ : Space n => (0 : ℂ)) = 0 := by
    unfold flagConstant
    rw [sba_germ_zero, map_zero]
  simpa [hc] using h

private theorem sba_analyticOnNhd_sum {ι : Type*} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (s : Finset ι) (g : ι → V → ℂ) (Ω : Set V)
    (h : ∀ i ∈ s, AnalyticOnNhd ℂ (g i) Ω) :
    AnalyticOnNhd ℂ (fun y => ∑ i ∈ s, g i y) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : V => (0 : ℂ)) Ω)
  | insert a s ha ih =>
    have h1 : AnalyticOnNhd ℂ (g a) Ω := h a (Finset.mem_insert_self _ _)
    have h2 : AnalyticOnNhd ℂ (fun y => ∑ i ∈ s, g i y) Ω :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 : AnalyticOnNhd ℂ (fun y => g a y + ∑ i ∈ s, g i y) Ω := h1.add h2
    simpa only [Finset.sum_insert ha] using h3

private theorem sba_eval_sum {ι : Type*} {E : FlagChartExtension D}
    (P : FlagPresentation E) (Ω : Set ((Fin P.count → ℂ) × ComplexSpace n))
    (hΩ : IsOpen Ω) (h0 : ((0 : Fin P.count → ℂ), complexify b) ∈ Ω)
    (s : Finset ι) (g : ι → (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    (hg : ∀ i ∈ s, AnalyticOnNhd ℂ (g i) Ω) :
    P.flagEvaluation (fun y => ∑ i ∈ s, g i y) = ∑ i ∈ s, P.flagEvaluation (g i) := by
  classical
  have hSA : ∀ f : (Fin P.count → ℂ) × ComplexSpace n → ℂ,
      AnalyticOnNhd ℂ f Ω → P.SmallAnalytic f :=
    fun f hf => sba_smallAnalytic_of_open P hΩ h0 hf
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact sba_flagEvaluation_zero P
  | insert a s ha ih =>
    have h1 : AnalyticOnNhd ℂ (g a) Ω := hg a (Finset.mem_insert_self _ _)
    have h2 : ∀ i ∈ s, AnalyticOnNhd ℂ (g i) Ω := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have h2' : AnalyticOnNhd ℂ (fun y => ∑ i ∈ s, g i y) Ω := sba_analyticOnNhd_sum s g Ω h2
    have hsplit : (fun y => ∑ i ∈ insert a s, g i y) =
        fun y => g a y + ∑ i ∈ s, g i y := by
      funext y
      rw [Finset.sum_insert ha]
    rw [hsplit, P.flagEvaluation_add (hSA _ h1) (hSA _ h2'), ih h2, Finset.sum_insert ha]

private theorem sba_expCoord_add {m : ℕ} (x y : Space m) :
    exponentOfCoordinates m (x + y) = exponentOfCoordinates m x + exponentOfCoordinates m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show toLex ((x + y) 0, exponentOfCoordinates m (Fin.tail (x + y))) =
      toLex (x 0, exponentOfCoordinates m (Fin.tail x)) +
        toLex (y 0, exponentOfCoordinates m (Fin.tail y))
    rw [show Fin.tail (x + y) = Fin.tail x + Fin.tail y from rfl, ih]
    rfl

private theorem sba_flagMonomial_mul (x y : Space m) :
    flagMonomial (b := b) m x * flagMonomial (b := b) m y = flagMonomial (b := b) m (x + y) := by
  unfold flagMonomial
  rw [sba_expCoord_add, Retest.CoefficientArray.monomial_mul]

private theorem sba_flagMonomial_zero : flagMonomial (b := b) m (0 : Space m) = 1 := by
  unfold flagMonomial
  rw [exponentOfCoordinates_zero]
  exact Retest.CoefficientArray.monomial_zero

private theorem sba_germ_mul {g₁ g₂ : Space n → ℂ} (h₁ : AnalyticAt ℝ g₁ b)
    (h₂ : AnalyticAt ℝ g₂ b) :
    ordinaryGermAt b (fun t => g₁ t * g₂ t) = ordinaryGermAt b g₁ * ordinaryGermAt b g₂ := by
  unfold ordinaryGermAt
  have h₃ : AnalyticAt ℝ (fun t => g₁ t * g₂ t) b := h₁.mul h₂
  rw [dite_eq_left h₁, dite_eq_left h₂, dite_eq_left h₃]
  rfl

private theorem sba_flagConstant_mul {g₁ g₂ : Space n → ℂ} (h₁ : AnalyticAt ℝ g₁ b)
    (h₂ : AnalyticAt ℝ g₂ b) :
    flagConstant (b := b) m (fun t => g₁ t * g₂ t) = flagConstant (b := b) m g₁ * flagConstant (b := b) m g₂ := by
  unfold flagConstant
  rw [sba_germ_mul h₁ h₂, map_mul]

private theorem sba_analyticAt_exp {g : Space n → ℝ} (hg : AnalyticAt ℝ g b) :
    AnalyticAt ℝ (fun t => ((Real.exp (g t) : ℝ) : ℂ)) b :=
  (Complex.ofRealCLM.analyticAt _).comp hg.rexp

private theorem sba_analyticAt_neg_div {g : Space n → ℝ} (hg : AnalyticAt ℝ g b) (c : ℝ) :
    AnalyticAt ℝ (fun t => ((Real.exp (-g t) / c : ℝ) : ℂ)) b :=
  (Complex.ofRealCLM.analyticAt _).comp hg.neg.rexp.div_const

private theorem sba_formalClock_eq {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} :
    formalClock D (A.clockExpression 0) =
      (∑ j : Fin m,
        flagConstant (b := b) m (fun _ => ((stablePrimary A).coefficient j : ℂ)) * formalScale D j) +
        flagConstant (b := b) m (fun t => (((stablePrimary A).ordinary.value t : ℝ) : ℂ)) := by
  rw [sba_clock_primary]
  rfl

private theorem sba_flagEvaluation_const {E : FlagChartExtension D}
    (P : FlagPresentation E) (c : ℂ) :
    P.flagEvaluation (fun _ => c) = flagConstant (b := b) m (fun _ => c) :=
  P.flagEvaluation_ordinary (V := Set.univ) (h := fun _ => c) isOpen_univ (Set.mem_univ _) analyticOnNhd_const

private theorem sba_stableClock_eval (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}
    (Y : StableChartData A E) :
    (stablePresentation X C word Y 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value y.2) =
      flagConstant (b := b) m (fun t => (((stablePrimary A).ordinary.value t : ℝ) : ℂ)) := by
  have hb : complexify b ∈ Y.ordinaryDomain := germ_mem_stableChartData_ordinaryDomain Y
  have hopen : IsOpen Y.ordinaryDomain := isOpen_stableChartData_ordinaryDomain Y
  have hclock : AnalyticOnNhd ℂ Y.clock.value Y.ordinaryDomain := by
    intro w hw
    change w ∈ (E.domain ∩ Y.clock.domain) ∩ ⋂ j, (Y.bounded j).domain at hw
    exact Y.clock.analytic w hw.1.2
  have hEval : (stablePresentation X C word Y 0 0).flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value y.2) =
      flagConstant (b := b) m (fun t => Y.clock.value (complexify t)) :=
    (stablePresentation X C word Y 0 0).flagEvaluation_ordinary
      (h := Y.clock.value) hopen hb hclock
  calc
    (stablePresentation X C word Y 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value y.2) =
        flagConstant (b := b) m (fun t => Y.clock.value (complexify t)) := hEval
    _ = flagConstant (b := b) m
        (fun t => (((stablePrimary A).ordinary.value t : ℝ) : ℂ)) := by
      apply sba_flagConstant_congr
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds b E.radius_positive) fun t ht => ?_
      change Y.clock.value (complexify t) = ((stablePrimary A).ordinary.value t : ℂ)
      have hval : clockOrdinaryPart (A.clockExpression 0) t = (stablePrimary A).ordinary.value t := by
        rw [sba_clock_primary]
        rfl
      rw [Y.clock.real_agreement t ht, hval]

private theorem sba_term_identity (c A₀ : ℝ) (hA : A₀ ≠ 0) (u v : Space m)
    {gj gi : Space n → ℝ} (hgj : AnalyticAt ℝ gj b) (hgi : AnalyticAt ℝ gi b) :
    flagConstant (b := b) m (fun _ => (c : ℂ)) *
        (flagMonomial (b := b) m (-u) *
          flagConstant (b := b) m (fun t => ((Real.exp (gj t) : ℝ) : ℂ))) *
      (flagMonomial (b := b) m v *
          flagConstant (b := b) m (fun t => ((Real.exp (-gi t) / A₀ : ℝ) : ℂ))) =
    flagConstant (b := b) m (fun _ => ((c / A₀ : ℝ) : ℂ)) *
      (flagMonomial (b := b) m (v - u) *
          flagConstant (b := b) m (fun t => ((Real.exp (gj t - gi t) : ℝ) : ℂ))) := by
  have hc : AnalyticAt ℝ (fun _ : Space n => (c : ℂ)) b := analyticAt_const
  have hej : AnalyticAt ℝ (fun t => ((Real.exp (gj t) : ℝ) : ℂ)) b := sba_analyticAt_exp hgj
  have heg : AnalyticAt ℝ (fun t => ((Real.exp (-gi t) / A₀ : ℝ) : ℂ)) b :=
    sba_analyticAt_neg_div hgi A₀
  have hejg : AnalyticAt ℝ (fun t => ((Real.exp (gj t - gi t) : ℝ) : ℂ)) b :=
    sba_analyticAt_exp (hgj.sub hgi)
  have hcA : AnalyticAt ℝ (fun _ : Space n => ((c / A₀ : ℝ) : ℂ)) b := analyticAt_const
  have hkey : flagConstant (b := b) m (fun t => (c : ℂ) * ((Real.exp (gj t) : ℝ) : ℂ) *
      ((Real.exp (-gi t) / A₀ : ℝ) : ℂ)) =
      flagConstant (b := b) m (fun t => ((c / A₀ : ℝ) : ℂ) * ((Real.exp (gj t - gi t) : ℝ) : ℂ)) := by
    apply sba_flagConstant_congr
    refine Filter.Eventually.of_forall fun t => ?_
    dsimp only
    have hr : c * Real.exp (gj t) * (Real.exp (-gi t) / A₀) =
        c / A₀ * Real.exp (gj t - gi t) := by
      rw [Real.exp_sub, Real.exp_neg]
      field_simp
    exact_mod_cast hr
  have hmon : flagMonomial (b := b) m (-u) * flagMonomial (b := b) m v = flagMonomial (b := b) m (v - u) := by
    rw [sba_flagMonomial_mul, neg_add_eq_sub]
  have h1 : flagConstant (b := b) m (fun t => (c : ℂ) * ((Real.exp (gj t) : ℝ) : ℂ)) =
      flagConstant (b := b) m (fun _ => (c : ℂ)) *
        flagConstant (b := b) m (fun t => ((Real.exp (gj t) : ℝ) : ℂ)) :=
    sba_flagConstant_mul hc hej
  have h2 : flagConstant (b := b) m (fun t => (c : ℂ) * ((Real.exp (gj t) : ℝ) : ℂ) *
      ((Real.exp (-gi t) / A₀ : ℝ) : ℂ)) =
      flagConstant (b := b) m (fun t => (c : ℂ) * ((Real.exp (gj t) : ℝ) : ℂ)) *
        flagConstant (b := b) m (fun t => ((Real.exp (-gi t) / A₀ : ℝ) : ℂ)) :=
    sba_flagConstant_mul (hc.mul hej) heg
  have h3 : flagConstant (b := b) m (fun t => ((c / A₀ : ℝ) : ℂ) *
      ((Real.exp (gj t - gi t) : ℝ) : ℂ)) =
      flagConstant (b := b) m (fun _ => ((c / A₀ : ℝ) : ℂ)) *
        flagConstant (b := b) m (fun t => ((Real.exp (gj t - gi t) : ℝ) : ℂ)) :=
    sba_flagConstant_mul hcA hejg
  have hsplit : flagConstant (b := b) m (fun _ => (c : ℂ)) *
        (flagMonomial (b := b) m (-u) * flagConstant (b := b) m (fun t => ((Real.exp (gj t) : ℝ) : ℂ))) *
      (flagMonomial (b := b) m v * flagConstant (b := b) m (fun t => ((Real.exp (-gi t) / A₀ : ℝ) : ℂ))) =
      (flagConstant (b := b) m (fun _ => (c : ℂ)) *
          flagConstant (b := b) m (fun t => ((Real.exp (gj t) : ℝ) : ℂ)) *
          flagConstant (b := b) m (fun t => ((Real.exp (-gi t) / A₀ : ℝ) : ℂ))) *
        (flagMonomial (b := b) m (-u) * flagMonomial (b := b) m v) := by ring
  rw [hsplit, hmon, ← h1, ← h2, hkey, h3]
  ring

private theorem sba_W_H (c v : Space m) (A₀ : ℝ) (hA : A₀ ≠ 0)
    {gB go : Space n → ℝ} (hB : AnalyticAt ℝ gB b) (ho : AnalyticAt ℝ go b) :
    flagConstant (b := b) m (fun _ => (A₀ : ℂ)) *
        (flagMonomial (b := b) m (c - v) *
          flagConstant (b := b) m (fun t => ((Real.exp (gB t - go t) : ℝ) : ℂ))) *
      (flagMonomial (b := b) m v *
          flagConstant (b := b) m (fun t => ((Real.exp (-gB t) / A₀ : ℝ) : ℂ))) =
    flagMonomial (b := b) m c * flagConstant (b := b) m (fun t => ((Real.exp (-go t) : ℝ) : ℂ)) := by
  have hc : AnalyticAt ℝ (fun _ : Space n => (A₀ : ℂ)) b := analyticAt_const
  have he1 : AnalyticAt ℝ (fun t => ((Real.exp (gB t - go t) : ℝ) : ℂ)) b :=
    sba_analyticAt_exp (hB.sub ho)
  have he2 : AnalyticAt ℝ (fun t => ((Real.exp (-gB t) / A₀ : ℝ) : ℂ)) b :=
    sba_analyticAt_neg_div hB A₀
  have hkey : flagConstant (b := b) m (fun t => (A₀ : ℂ) * ((Real.exp (gB t - go t) : ℝ) : ℂ) *
      ((Real.exp (-gB t) / A₀ : ℝ) : ℂ)) =
      flagConstant (b := b) m (fun t => ((Real.exp (-go t) : ℝ) : ℂ)) := by
    apply sba_flagConstant_congr
    refine Filter.Eventually.of_forall fun t => ?_
    dsimp only
    have hr : A₀ * Real.exp (gB t - go t) * (Real.exp (-gB t) / A₀) = Real.exp (-go t) := by
      rw [Real.exp_sub, Real.exp_neg, Real.exp_neg]
      field_simp
    exact_mod_cast hr
  have hmon : flagMonomial (b := b) m (c - v) * flagMonomial (b := b) m v = flagMonomial (b := b) m c := by
    rw [sba_flagMonomial_mul, sub_add_cancel]
  have h1 : flagConstant (b := b) m (fun t => (A₀ : ℂ) *
      ((Real.exp (gB t - go t) : ℝ) : ℂ)) =
      flagConstant (b := b) m (fun _ => (A₀ : ℂ)) *
        flagConstant (b := b) m (fun t => ((Real.exp (gB t - go t) : ℝ) : ℂ)) :=
    sba_flagConstant_mul hc he1
  have h2 : flagConstant (b := b) m (fun t => (A₀ : ℂ) *
      ((Real.exp (gB t - go t) : ℝ) : ℂ) * ((Real.exp (-gB t) / A₀ : ℝ) : ℂ)) =
      flagConstant (b := b) m (fun t => (A₀ : ℂ) * ((Real.exp (gB t - go t) : ℝ) : ℂ)) *
        flagConstant (b := b) m (fun t => ((Real.exp (-gB t) / A₀ : ℝ) : ℂ)) :=
    sba_flagConstant_mul (hc.mul he1) he2
  have hsplit : flagConstant (b := b) m (fun _ => (A₀ : ℂ)) *
        (flagMonomial (b := b) m (c - v) * flagConstant (b := b) m (fun t => ((Real.exp (gB t - go t) : ℝ) : ℂ))) *
      (flagMonomial (b := b) m v * flagConstant (b := b) m (fun t => ((Real.exp (-gB t) / A₀ : ℝ) : ℂ))) =
      (flagConstant (b := b) m (fun _ => (A₀ : ℂ)) *
          flagConstant (b := b) m (fun t => ((Real.exp (gB t - go t) : ℝ) : ℂ)) *
          flagConstant (b := b) m (fun t => ((Real.exp (-gB t) / A₀ : ℝ) : ℂ))) *
        (flagMonomial (b := b) m (c - v) * flagMonomial (b := b) m v) := by ring
  rw [hsplit, hmon, ← h1, ← h2, hkey]
  ring

private theorem sba_exponent_ratio {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} (l : Fin m) (hused : StableRatioUsed A l) :
    stableExponent A (stableRatioIndex l) =
      F.coefficient (stableLeadNode A) - F.coefficient l := by
  have h0 : (stableRatioIndex l).val ≠ 0 := by simp [stableRatioIndex]
  have h1 : (stableRatioIndex l).val ≠ 1 := by simp [stableRatioIndex]
  have h2 : (stableRatioIndex l).val ≠ 2 := by simp [stableRatioIndex]
  have h3 : 3 ≤ (stableRatioIndex l).val := by simp [stableRatioIndex]
  have hn : stableRatioNode (stableRatioIndex l) h3 = l := by
    apply Fin.ext
    simp [stableRatioNode, stableRatioIndex]
  have hu : StableRatioUsed A (stableRatioNode (stableRatioIndex l) h3) := by
    rw [hn]
    exact hused
  unfold stableExponent
  rw [if_neg h0, if_neg h1, if_neg h2, dif_pos h3, if_pos hu, hn]

private theorem sba_factor_ratio {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}
    (Y : StableChartData A E) (w : ComplexSpace n) (l : Fin m) (hused : StableRatioUsed A l) :
    stableFactor Y (stableRatioIndex l) w =
      Complex.exp (E.background w l - E.background w (stableLeadNode A)) := by
  have h0 : (stableRatioIndex l).val ≠ 0 := by simp [stableRatioIndex]
  have h1 : (stableRatioIndex l).val ≠ 1 := by simp [stableRatioIndex]
  have h2 : (stableRatioIndex l).val ≠ 2 := by simp [stableRatioIndex]
  have h3 : 3 ≤ (stableRatioIndex l).val := by simp [stableRatioIndex]
  have hn : stableRatioNode (stableRatioIndex l) h3 = l := by
    apply Fin.ext
    simp [stableRatioNode, stableRatioIndex]
  have hu : StableRatioUsed A (stableRatioNode (stableRatioIndex l) h3) := by
    rw [hn]
    exact hused
  unfold stableFactor
  rw [if_neg h0, if_neg h1, if_neg h2, dif_pos h3, if_pos hu, hn]

private theorem sba_stableRatioEval (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D}
    {E : FlagChartExtension D} (Y : StableChartData A E) (l : Fin m)
    (hused : StableRatioUsed A l) :
    (stablePresentation X C word Y 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 (stableRatioIndex l)) =
      flagMonomial (b := b) m (F.coefficient (stableLeadNode A) - F.coefficient l) *
        flagConstant (b := b) m (fun t => ((Real.exp (D.background t l -
          D.background t (stableLeadNode A)) : ℝ) : ℂ)) := by
  have hc : (stablePresentation X C word Y 0 0).flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 (stableRatioIndex l)) =
      flagMonomial (b := b) m
        ((stablePresentation X C word Y 0 0).exponent (stableRatioIndex l)) *
        flagConstant (b := b) m
          (fun s => (stablePresentation X C word Y 0 0).factor (stableRatioIndex l) (complexify s)) :=
    (stablePresentation X C word Y 0 0).flagEvaluation_coordinate (stableRatioIndex l)
  have hex : (stablePresentation X C word Y 0 0).exponent (stableRatioIndex l) =
      F.coefficient (stableLeadNode A) - F.coefficient l := sba_exponent_ratio l hused
  rw [hc, hex]
  congr 1
  apply sba_flagConstant_congr
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds b E.radius_positive) fun s hs => ?_
  show stableFactor Y (stableRatioIndex l) (complexify s) = _
  rw [sba_factor_ratio Y (complexify s) l hused, E.real_agreement s hs, E.real_agreement s hs,
    ← Complex.ofReal_sub, ← Complex.ofReal_exp]

private theorem sba_stableTheta_eval (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D}
    :
    (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
        (stableTheta (stableChartData A)) =
      (∑ l : Fin m,
        flagConstant (b := b) m (fun _ => (stableRatioCoeff A l : ℂ)) *
          (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
            (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 (stableRatioIndex l))) +
        flagConstant (b := b) m (fun t => (((stablePrimary A).ordinary.value t : ℝ) : ℂ)) *
          (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
            (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2) := by
  let Y := stableChartData A
  let P := stablePresentation X C word Y 0 0
  letI : NeZero P.count := sba_count_neZero X C word (A := A)
  let Ω := stableWideRoom (B := B) Y
  have hΩ : IsOpen Ω := isOpen_stableWideRoom (B := B) (A := A) Y
  have h0 : ((0 : Fin (m + 3) → ℂ), complexify b) ∈ Ω := by
    simpa [Ω, Y] using sba_mem_wideRoom (A := A) hC
  have hSA : ∀ f : (Fin (m + 3) → ℂ) × ComplexSpace n → ℂ,
      AnalyticOnNhd ℂ f Ω → P.SmallAnalytic f :=
    fun f hf => sba_smallAnalytic_of_open P hΩ h0 hf
  have htheta : AnalyticOnNhd ℂ (stableTheta Y) Ω := by
    intro y hy
    have hy' : y ∈ stableWideRoom (B := B) Y := by simpa [Ω] using hy
    exact sba_theta_analyticAt Y y hy'.1
  have hcoord : ∀ i : Fin (m + 3), AnalyticOnNhd ℂ
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 i) Ω := by
    intro i y hy
    exact (analyticAt_pi_iff.mp analyticAt_fst) i
  have hratio : ∀ l : Fin m, AnalyticOnNhd ℂ
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        (stableRatioCoeff A l : ℂ) * y.1 (stableRatioIndex l)) Ω := by
    intro l y hy
    exact analyticAt_const.mul (hcoord (stableRatioIndex l) y hy)
  have hclock : AnalyticOnNhd ℂ
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value y.2) Ω := by
    intro y hy
    have hy' : y ∈ stableWideRoom (B := B) Y := by simpa [Ω] using hy
    have hOrd : y.2 ∈ Y.ordinaryDomain := hy'.1
    have hdom : y.2 ∈ Y.clock.domain := by
      change y.2 ∈ ((stableChartExtension A).domain ∩ Y.clock.domain) ∩
        ⋂ j, (Y.bounded j).domain at hOrd
      exact hOrd.1.2
    exact (Y.clock.analytic y.2 hdom).comp analyticAt_snd
  have hclockMul : AnalyticOnNhd ℂ
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value y.2 * y.1 2) Ω := by
    intro y hy
    exact (hclock y hy).mul (hcoord 2 y hy)
  have hratioSum : AnalyticOnNhd ℂ
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        ∑ l : Fin m, (stableRatioCoeff A l : ℂ) * y.1 (stableRatioIndex l)) Ω :=
    sba_analyticOnNhd_sum Finset.univ
      (fun l y => (stableRatioCoeff A l : ℂ) * y.1 (stableRatioIndex l)) Ω
      (fun l _ => hratio l)
  have hratioEval : P.flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      ∑ l : Fin m, (stableRatioCoeff A l : ℂ) * y.1 (stableRatioIndex l)) =
      ∑ l : Fin m, P.flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
          (stableRatioCoeff A l : ℂ) * y.1 (stableRatioIndex l)) :=
    sba_eval_sum P Ω hΩ h0 Finset.univ
      (fun l y => (stableRatioCoeff A l : ℂ) * y.1 (stableRatioIndex l))
      (fun l _ => hratio l)
  have hratioTerm (l : Fin m) :
      P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        (stableRatioCoeff A l : ℂ) * y.1 (stableRatioIndex l)) =
        flagConstant (b := b) m (fun _ => (stableRatioCoeff A l : ℂ)) *
          P.flagEvaluation
            (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 (stableRatioIndex l)) := by
    have hm : P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        (stableRatioCoeff A l : ℂ) * y.1 (stableRatioIndex l)) =
        P.flagEvaluation (fun _ => (stableRatioCoeff A l : ℂ)) *
        P.flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 (stableRatioIndex l)) :=
      P.flagEvaluation_mul (f := fun _ => (stableRatioCoeff A l : ℂ))
        (g := fun y => y.1 (stableRatioIndex l))
        (hSA _ analyticOnNhd_const) (hSA _ (hcoord (stableRatioIndex l)))
    rw [sba_flagEvaluation_const P (stableRatioCoeff A l)] at hm
    exact hm
  have hclockTerm : P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      Y.clock.value y.2 * y.1 2) =
      flagConstant (b := b) m (fun t => (((stablePrimary A).ordinary.value t : ℝ) : ℂ)) *
        P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2) := by
    have hm : P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        Y.clock.value y.2 * y.1 2) =
        P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value y.2) *
          P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2) :=
      P.flagEvaluation_mul (f := fun y => Y.clock.value y.2) (g := fun y => y.1 2)
        (hSA _ hclock) (hSA _ (hcoord 2))
    have hclockEval : P.flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value y.2) =
        flagConstant (b := b) m
          (fun t => (((stablePrimary A).ordinary.value t : ℝ) : ℂ)) := by
      change (stablePresentation X C word Y 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value y.2) = _
      exact sba_stableClock_eval X C word Y
    rw [hclockEval] at hm
    exact hm
  have hsum : P.flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      ∑ l : Fin m, (stableRatioCoeff A l : ℂ) * y.1 (stableRatioIndex l)) =
      ∑ l : Fin m,
        flagConstant (b := b) m (fun _ => (stableRatioCoeff A l : ℂ)) *
          P.flagEvaluation
            (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 (stableRatioIndex l)) := by
    rw [hratioEval]
    exact Finset.sum_congr rfl fun l _ => hratioTerm l
  have hsumMul : (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => stableTheta Y y) = fun y =>
      (∑ l : Fin m, (stableRatioCoeff A l : ℂ) * y.1 (stableRatioIndex l)) +
        Y.clock.value y.2 * y.1 2 := rfl
  change P.flagEvaluation
    (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => stableTheta Y y) =
      (∑ l : Fin m,
        flagConstant (b := b) m (fun _ => (stableRatioCoeff A l : ℂ)) *
          P.flagEvaluation
            (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 (stableRatioIndex l))) +
      flagConstant (b := b) m
        (fun t => (((stablePrimary A).ordinary.value t : ℝ) : ℂ)) *
          P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2)
  have hAdd : P.flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        (∑ l : Fin m, (stableRatioCoeff A l : ℂ) * y.1 (stableRatioIndex l)) +
          Y.clock.value y.2 * y.1 2) =
      P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        ∑ l : Fin m, (stableRatioCoeff A l : ℂ) * y.1 (stableRatioIndex l)) +
      P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        Y.clock.value y.2 * y.1 2) := by
    exact P.flagEvaluation_add (hSA _ hratioSum) (hSA _ hclockMul)
  rw [hsumMul, hAdd, hsum, hclockTerm]

private theorem sba_flagConstant_zero : flagConstant (b := b) m (fun _ : Space n => (0 : ℂ)) = 0 := by
  unfold flagConstant
  rw [sba_germ_zero, map_zero]

private theorem sba_flagConstant_one : flagConstant (b := b) m (fun _ : Space n => (1 : ℂ)) = 1 := by
  unfold flagConstant
  rw [sba_germ_one, map_one]

private theorem sba_background_analytic (i : Fin m) :
    AnalyticAt ℝ (fun t : Space n => D.background t i) b :=
  (analyticAt_pi_iff.mp (D.background_analytic b D.ordinary_contains)) i

private theorem sba_stableRatioTerm (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D}
    {E : FlagChartExtension D} (Y : StableChartData A E) (l : Fin m)
    (hli : l ≠ stableLeadNode A) :
    flagConstant (b := b) m (fun _ => (stableRatioCoeff A l : ℂ)) *
        (stablePresentation X C word Y 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 (stableRatioIndex l)) =
      flagConstant (b := b) m (fun _ => ((stablePrimary A).coefficient l : ℂ)) * formalScale D l *
        (flagMonomial (b := b) m (F.coefficient (stableLeadNode A)) *
          flagConstant (b := b) m (fun t => ((Real.exp (-D.background t (stableLeadNode A)) /
            stableLeadCoeff A : ℝ) : ℂ))) := by
  by_cases hc : (stablePrimary A).coefficient l = 0
  · have hrho : stableRatioCoeff A l = 0 := by
      simp [stableRatioCoeff, hli, hc]
    rw [hrho]
    simp [hc, sba_flagConstant_zero]
  · have hused : StableRatioUsed A l := ⟨hli, hc⟩
    have hrho : stableRatioCoeff A l = (stablePrimary A).coefficient l / stableLeadCoeff A := by
      simp [stableRatioCoeff, hli]
    rw [hrho, sba_stableRatioEval X C word Y l hused]
    exact (sba_term_identity ((stablePrimary A).coefficient l) (stableLeadCoeff A)
      (stableLeadCoeff_pos A).ne' (F.coefficient l) (F.coefficient (stableLeadNode A))
      (sba_background_analytic l) (sba_background_analytic (stableLeadNode A))).symm

private theorem sba_stableLeadTerm (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D}
    {E : FlagChartExtension D} (Y : StableChartData A E) :
    flagConstant (b := b) m (fun _ => (stableLeadCoeff A : ℂ)) * formalScale D (stableLeadNode A) *
        (flagMonomial (b := b) m (F.coefficient (stableLeadNode A)) *
          flagConstant (b := b) m (fun t => ((Real.exp (-D.background t (stableLeadNode A)) /
            stableLeadCoeff A : ℝ) : ℂ))) = 1 := by
  have h := sba_W_H (0 : Space m) (F.coefficient (stableLeadNode A))
    (stableLeadCoeff A) (stableLeadCoeff_pos A).ne'
    (gB := fun t => D.background t (stableLeadNode A)) (go := fun _ => (0 : ℝ))
    (sba_background_analytic (stableLeadNode A)) analyticAt_const
  simpa [formalScale, sub_zero, sba_flagMonomial_zero, sba_flagConstant_one] using h

private theorem sba_stableOnePlusTheta_eval (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} :
    (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
        (fun y => 1 + stableTheta (stableChartData A) y) =
      formalClock D (A.clockExpression 0) *
        (flagMonomial (b := b) m (F.coefficient (stableLeadNode A)) *
          flagConstant (b := b) m (fun t => ((Real.exp (-D.background t (stableLeadNode A)) /
            stableLeadCoeff A : ℝ) : ℂ))) := by
  let Y := stableChartData A
  let P := stablePresentation X C word Y 0 0
  letI : NeZero P.count := sba_count_neZero X C word (A := A)
  let i := stableLeadNode A
  let H := flagMonomial (b := b) m (F.coefficient i) *
    flagConstant (b := b) m (fun t => ((Real.exp (-D.background t i) / stableLeadCoeff A : ℝ) : ℂ))
  let ratioTerm := fun l : Fin m =>
    flagConstant (b := b) m (fun _ => (stableRatioCoeff A l : ℂ)) *
      (stablePresentation X C word Y 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 (stableRatioIndex l))
  let clockTerm := flagConstant (b := b) m
    (fun t => (((stablePrimary A).ordinary.value t : ℝ) : ℂ)) * H
  let formalTerm := fun l : Fin m =>
    flagConstant (b := b) m (fun _ => ((stablePrimary A).coefficient l : ℂ)) * formalScale D l * H
  have htheta := sba_stableTheta_eval X C hC word (A := A)
  change P.flagEvaluation (stableTheta Y) =
    (∑ l : Fin m,
      flagConstant (b := b) m (fun _ => (stableRatioCoeff A l : ℂ)) *
        P.flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 (stableRatioIndex l))) +
      flagConstant (b := b) m
        (fun t => (((stablePrimary A).ordinary.value t : ℝ) : ℂ)) *
        P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2) at htheta
  have hΩ : IsOpen (stableWideRoom (B := B) Y) :=
    isOpen_stableWideRoom (B := B) (A := A) Y
  have h0 : ((0 : Fin (m + 3) → ℂ), complexify b) ∈ stableWideRoom (B := B) Y :=
    sba_mem_wideRoom (A := A) hC
  have hSA : ∀ f : (Fin (m + 3) → ℂ) × ComplexSpace n → ℂ,
      AnalyticOnNhd ℂ f (stableWideRoom (B := B) Y) → P.SmallAnalytic f :=
    fun f hf => sba_smallAnalytic_of_open P hΩ h0 hf
  have hthetaA : AnalyticOnNhd ℂ (stableTheta Y) (stableWideRoom (B := B) Y) := by
    intro y hy
    exact sba_theta_analyticAt Y y hy.1
  have hone : P.flagEvaluation (fun _ => (1 : ℂ)) = 1 := sba_flagEvaluation_one P
  have hplus : P.flagEvaluation (fun y => 1 + stableTheta Y y) =
      1 + P.flagEvaluation (stableTheta Y) := by
    have honeSmall : P.SmallAnalytic
        (fun _ : (Fin P.count → ℂ) × ComplexSpace n => (1 : ℂ)) := by
      exact ⟨1, Set.univ, one_pos, isOpen_univ, Set.mem_univ _, fun _ _ => analyticAt_const⟩
    have hthetaSmall : P.SmallAnalytic (stableTheta Y) :=
      sba_smallAnalytic_of_open P hΩ h0 hthetaA
    have h := P.flagEvaluation_add
      (f := fun _ : (Fin P.count → ℂ) × ComplexSpace n => (1 : ℂ))
      (g := stableTheta Y) honeSmall hthetaSmall
    simpa [hone] using h
  have hratioLead : ratioTerm i = 0 := by
    simp [ratioTerm, stableRatioCoeff, i, sba_flagConstant_zero]
  have hratioErase : (∑ l : Fin m, ratioTerm l) =
      ∑ l ∈ (Finset.univ : Finset (Fin m)).erase i, ratioTerm l := by
    exact (Finset.sum_erase (Finset.univ : Finset (Fin m))
      (f := ratioTerm) (a := i) hratioLead).symm
  have hformalErase : (∑ l : Fin m, formalTerm l) =
      formalTerm i + ∑ l ∈ (Finset.univ : Finset (Fin m)).erase i, formalTerm l := by
    exact (Finset.add_sum_erase (Finset.univ : Finset (Fin m)) formalTerm
      (Finset.mem_univ i)).symm
  have hformalLead : formalTerm i = 1 := by
    dsimp [formalTerm, i, H]
    simpa [stableLeadCoeff] using sba_stableLeadTerm X C word Y
  have hformalRest :
      (∑ l ∈ (Finset.univ : Finset (Fin m)).erase i, formalTerm l) =
        ∑ l ∈ (Finset.univ : Finset (Fin m)).erase i, ratioTerm l := by
    apply Finset.sum_congr rfl
    intro l hl
    simpa [formalTerm, ratioTerm, H, i] using
      (sba_stableRatioTerm X C word Y l (Finset.ne_of_mem_erase hl)).symm
  have hclock : P.flagEvaluation (fun y => Y.clock.value y.2) =
      flagConstant (b := b) m (fun t => (((stablePrimary A).ordinary.value t : ℝ) : ℂ)) :=
    sba_stableClock_eval X C word Y
  have hslot2 : P.flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2) = H := by
    change (stablePresentation X C word Y 0 0).flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2) = H
    simpa [H, i] using sba_stableSlotTwo X C word Y
  have hclockTerm :
      flagConstant (b := b) m (fun t => (((stablePrimary A).ordinary.value t : ℝ) : ℂ)) *
        P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2) = clockTerm := by
    rw [hslot2]
  have hformalClock : formalClock D (A.clockExpression 0) * H =
      (∑ l : Fin m, formalTerm l) + clockTerm := by
    rw [sba_formalClock_eq, add_mul, Finset.sum_mul]
  calc
    P.flagEvaluation (fun y => 1 + stableTheta Y y)
        = 1 + (∑ l : Fin m, ratioTerm l) + clockTerm := by
            rw [hplus, htheta, hclockTerm]
            simp [ratioTerm, P, stablePresentation]
            ring
    _ = (∑ l : Fin m, formalTerm l) + clockTerm := by
          rw [hratioErase, hformalErase, hformalLead, hformalRest]
    _ = formalClock D (A.clockExpression 0) * H := hformalClock.symm

private theorem sba_stableClockDecay_eval (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} :
    (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
        (fun y => (stableLeadCoeff A : ℂ) * y.1 1 *
          (1 + stableTheta (stableChartData A) y)) =
      formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0) := by
  let Y := stableChartData A
  let P := stablePresentation X C word Y 0 0
  letI : NeZero P.count := sba_count_neZero X C word (A := A)
  let H := flagMonomial (b := b) m (F.coefficient (stableLeadNode A)) *
    flagConstant (b := b) m (fun t => ((Real.exp (-D.background t (stableLeadNode A)) /
      stableLeadCoeff A : ℝ) : ℂ))
  have hΩ : IsOpen (stableWideRoom (B := B) Y) :=
    isOpen_stableWideRoom (B := B) (A := A) Y
  have h0 : ((0 : Fin (m + 3) → ℂ), complexify b) ∈ stableWideRoom (B := B) Y :=
    sba_mem_wideRoom (A := A) hC
  have hSA : ∀ f : (Fin (m + 3) → ℂ) × ComplexSpace n → ℂ,
      AnalyticOnNhd ℂ f (stableWideRoom (B := B) Y) → P.SmallAnalytic f :=
    fun f hf => sba_smallAnalytic_of_open P hΩ h0 hf
  have hcoord : AnalyticOnNhd ℂ
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 1)
      (stableWideRoom (B := B) Y) := by
    intro y _
    exact (analyticAt_pi_iff.mp analyticAt_fst) 1
  have htheta : AnalyticOnNhd ℂ (stableTheta Y) (stableWideRoom (B := B) Y) := by
    intro y hy
    exact sba_theta_analyticAt Y y hy.1
  have hunit : AnalyticOnNhd ℂ
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => 1 + stableTheta Y y)
      (stableWideRoom (B := B) Y) := by
    intro y hy
    exact analyticAt_const.add (sba_theta_analyticAt Y y hy.1)
  have hcoordEval : P.flagEvaluation (fun y => y.1 1) =
      flagMonomial (b := b) m ((stablePrimary A).coefficient - F.coefficient (stableLeadNode A)) *
        flagConstant (b := b) m (fun t => ((Real.exp (D.background t (stableLeadNode A) -
          (stablePrimary A).ordinary.value t) : ℝ) : ℂ)) :=
    sba_stableSlotOne X C word Y
  have hthetaEval := sba_stableOnePlusTheta_eval X C hC word (A := A)
  have hprod : P.flagEvaluation (fun y =>
      (stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta Y y)) =
      flagConstant (b := b) m (fun _ => (stableLeadCoeff A : ℂ)) *
        P.flagEvaluation (fun y => y.1 1) *
          P.flagEvaluation (fun y => 1 + stableTheta Y y) := by
    calc
      P.flagEvaluation (fun y => (stableLeadCoeff A : ℂ) * y.1 1 *
          (1 + stableTheta Y y)) =
          P.flagEvaluation (fun y => (stableLeadCoeff A : ℂ) *
            (y.1 1 * (1 + stableTheta Y y))) := by
              congr 1
              funext y
              ring
      _ = P.flagEvaluation (fun _ => (stableLeadCoeff A : ℂ)) *
          P.flagEvaluation (fun y => y.1 1 * (1 + stableTheta Y y)) :=
        P.flagEvaluation_mul (f := fun _ => (stableLeadCoeff A : ℂ))
          (g := fun y => y.1 1 * (1 + stableTheta Y y))
          (hSA _ analyticOnNhd_const) (hSA _ (hcoord.mul hunit))
      _ = P.flagEvaluation (fun _ => (stableLeadCoeff A : ℂ)) *
          (P.flagEvaluation (fun y => y.1 1) *
            P.flagEvaluation (fun y => 1 + stableTheta Y y)) := by
        rw [P.flagEvaluation_mul (f := fun y => y.1 1)
          (g := fun y => 1 + stableTheta Y y) (hSA _ hcoord) (hSA _ hunit)]
      _ = flagConstant (b := b) m (fun _ => (stableLeadCoeff A : ℂ)) *
          P.flagEvaluation (fun y => y.1 1) *
            P.flagEvaluation (fun y => 1 + stableTheta Y y) := by
        rw [sba_flagEvaluation_const P (stableLeadCoeff A)]
        ring
  rw [hprod, hcoordEval, hthetaEval]
  have hW := sba_W_H (stablePrimary A).coefficient (F.coefficient (stableLeadNode A))
    (stableLeadCoeff A) (stableLeadCoeff_pos A).ne'
    (gB := fun t => D.background t (stableLeadNode A))
    (go := fun t => (stablePrimary A).ordinary.value t)
    (sba_background_analytic (stableLeadNode A))
    ((stablePrimary A).ordinary.analytic b D.ordinary_contains)
  calc
    flagConstant (b := b) m (fun _ => (stableLeadCoeff A : ℂ)) *
        (flagMonomial (b := b) m ((stablePrimary A).coefficient - F.coefficient (stableLeadNode A)) *
          flagConstant (b := b) m (fun t => ((Real.exp (D.background t (stableLeadNode A) -
            (stablePrimary A).ordinary.value t) : ℝ) : ℂ))) *
        (formalClock D (A.clockExpression 0) * H) =
      formalClock D (A.clockExpression 0) *
        (flagConstant (b := b) m (fun _ => (stableLeadCoeff A : ℂ)) *
          (flagMonomial (b := b) m ((stablePrimary A).coefficient - F.coefficient (stableLeadNode A)) *
            flagConstant (b := b) m (fun t => ((Real.exp (D.background t (stableLeadNode A) -
              (stablePrimary A).ordinary.value t) : ℝ) : ℂ))) * H) := by ring
    _ = formalClock D (A.clockExpression 0) *
        (flagMonomial (b := b) m (stablePrimary A).coefficient *
          flagConstant (b := b) m (fun t => ((Real.exp (-(stablePrimary A).ordinary.value t) : ℝ) : ℂ))) := by
      rw [hW]
    _ = formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0) := by
      rw [sba_formalDecay_eq (A := A)]

private theorem sba_stableInverseClock_eval (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} :
    (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
        (fun y => y.1 2 * (1 + stableTheta (stableChartData A) y)⁻¹) =
      Ring.inverse (formalClock D (A.clockExpression 0)) := by
  let Y := stableChartData A
  let P := stablePresentation X C word Y 0 0
  letI : NeZero P.count := sba_count_neZero X C word (A := A)
  let Ω := stableWideRoom (B := B) Y
  let H := flagMonomial (b := b) m (F.coefficient (stableLeadNode A)) *
    flagConstant (b := b) m (fun t => ((Real.exp (-D.background t (stableLeadNode A)) /
      stableLeadCoeff A : ℝ) : ℂ))
  have hΩ : IsOpen Ω := isOpen_stableWideRoom (B := B) (A := A) Y
  have h0 : ((0 : Fin (m + 3) → ℂ), complexify b) ∈ Ω := by
    simpa [Ω] using sba_mem_wideRoom (A := A) hC
  have hSA : ∀ f : (Fin (m + 3) → ℂ) × ComplexSpace n → ℂ,
      AnalyticOnNhd ℂ f Ω → P.SmallAnalytic f :=
    fun f hf => sba_smallAnalytic_of_open P hΩ h0 hf
  have hcoord : AnalyticOnNhd ℂ
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2) Ω := by
    intro y _
    exact (analyticAt_pi_iff.mp analyticAt_fst) 2
  have hunit : AnalyticOnNhd ℂ
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => 1 + stableTheta Y y) Ω := by
    intro y hy
    exact analyticAt_const.add (sba_theta_analyticAt Y y hy.1)
  have hinv : AnalyticOnNhd ℂ
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => (1 + stableTheta Y y)⁻¹) Ω := by
    intro y hy
    exact (analyticAt_const.add (sba_theta_analyticAt Y y hy.1)).inv (sba_unit_ne Y hy)
  have hprod : P.flagEvaluation (fun y => y.1 2 * (1 + stableTheta Y y)⁻¹) =
      P.flagEvaluation (fun y => y.1 2) * P.flagEvaluation (fun y => (1 + stableTheta Y y)⁻¹) :=
    P.flagEvaluation_mul (f := fun y => y.1 2) (g := fun y => (1 + stableTheta Y y)⁻¹)
      (hSA _ hcoord) (hSA _ hinv)
  have hHunit : IsUnit H := by
    have h := sba_W_H (0 : Space m) (F.coefficient (stableLeadNode A))
      (stableLeadCoeff A) (stableLeadCoeff_pos A).ne'
      (gB := fun t => D.background t (stableLeadNode A)) (go := fun _ => (0 : ℝ))
      (sba_background_analytic (stableLeadNode A)) analyticAt_const
    have hprod : H *
        (flagConstant (b := b) m (fun _ => (stableLeadCoeff A : ℂ)) *
          formalScale D (stableLeadNode A)) = 1 := by
      calc
        H * (flagConstant (b := b) m (fun _ => (stableLeadCoeff A : ℂ)) *
            formalScale D (stableLeadNode A)) =
          (flagConstant (b := b) m (fun _ => (stableLeadCoeff A : ℂ)) *
            formalScale D (stableLeadNode A)) * H := by ring
        _ = 1 := by
          simpa [formalScale, sub_zero, sba_flagMonomial_zero, sba_flagConstant_one, H] using h
    exact IsUnit.of_mul_eq_one _ hprod
  rw [hprod]
  change P.flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2) *
      P.flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => (1 + stableTheta Y y)⁻¹) = _
  have hslot2 : P.flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2) = H := by
    change (stablePresentation X C word Y 0 0).flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2) = H
    simpa [H] using sba_stableSlotTwo X C word Y
  have hinvEval := sba_stableTheta_inverse X C hC word Y
  change P.flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => (1 + stableTheta Y y)⁻¹) =
    Ring.inverse (P.flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => 1 + stableTheta Y y)) at hinvEval
  have hOnePlus := sba_stableOnePlusTheta_eval X C hC word (A := A)
  change P.flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => 1 + stableTheta Y y) =
    formalClock D (A.clockExpression 0) * H at hOnePlus
  rw [hslot2, hinvEval, hOnePlus]
  rw [Ring.inverse_mul (Or.inr hHunit), ← mul_assoc,
    Ring.mul_inverse_cancel _ hHunit, one_mul]

private def sbaLevel (i : Fin m) (r : ℝ) : Set (Retest.FlagExponent m) :=
  {e | exponentCoordinates m e i = r}

private theorem sba_coords_add (m : ℕ) :
    ∀ x y : Retest.FlagExponent m,
      exponentCoordinates m (x + y) = exponentCoordinates m x +
        exponentCoordinates m y := by
  induction m with
  | zero => intro x y; exact Subsingleton.elim _ _
  | succ m ih =>
    intro x y
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact congrFun (ih (ofLex x).2 (ofLex y).2) j

private theorem sba_coords_zero (m : ℕ) :
    exponentCoordinates m (0 : Retest.FlagExponent m) = 0 := by
  have h := exponentCoordinates_ofCoordinates m (0 : Space m)
  rw [exponentOfCoordinates_zero] at h
  exact h

private theorem sba_level_zero_mem (i : Fin m) : (0 : Retest.FlagExponent m) ∈ sbaLevel i 0 := by
  show exponentCoordinates m 0 i = 0
  rw [sba_coords_zero]
  rfl

private theorem sba_level_add (i : Fin m) {x y : Retest.FlagExponent m} {r s : ℝ}
    (hx : x ∈ sbaLevel i r) (hy : y ∈ sbaLevel i s) : x + y ∈ sbaLevel i (r + s) := by
  have hx' : exponentCoordinates m x i = r := hx
  have hy' : exponentCoordinates m y i = s := hy
  show exponentCoordinates m (x + y) i = r + s
  rw [sba_coords_add, Pi.add_apply, hx', hy']

private theorem sba_level_sub_mem (i : Fin m) {x y : Retest.FlagExponent m}
    (hx : x ∈ sbaLevel i 0) (hxy : x + y ∈ sbaLevel i 0) : y ∈ sbaLevel i 0 := by
  have hx' : exponentCoordinates m x i = 0 := hx
  have hxy' : exponentCoordinates m (x + y) i = 0 := hxy
  show exponentCoordinates m y i = 0
  rw [sba_coords_add, Pi.add_apply, hx'] at hxy'
  simpa using hxy'

private theorem sba_add_support {R : Type*} [CommRing R]
    {T : Set (Retest.FlagExponent m)} {x y : Retest.CoefficientArray m R}
    (hx : Function.support x.coeff ⊆ T) (hy : Function.support y.coeff ⊆ T) :
    Function.support (x + y).coeff ⊆ T := by
  intro ν hν
  rw [Retest.CoefficientArray.coeff_add] at hν
  rcases Function.support_add _ _ hν with h | h
  · exact hx h
  · exact hy h

private theorem sba_sum_support {R : Type*} [CommRing R] {T : Set (Retest.FlagExponent m)}
    {ι : Type*} (s : Finset ι) (f : ι → Retest.CoefficientArray m R)
    (hf : ∀ i ∈ s, Function.support (f i).coeff ⊆ T) :
    Function.support (∑ i ∈ s, f i).coeff ⊆ T := by
  refine Finset.sum_induction f
    (fun x : Retest.CoefficientArray m R => Function.support x.coeff ⊆ T)
    (fun x y hx hy => sba_add_support hx hy) ?_ hf
  intro ν hν
  simp at hν

private theorem sba_mul_support {R : Type*} [CommRing R] {T : Set (Retest.FlagExponent m)}
    (hadd : ∀ x ∈ T, ∀ y ∈ T, x + y ∈ T)
    {x y : Retest.CoefficientArray m R}
    (hx : Function.support x.coeff ⊆ T) (hy : Function.support y.coeff ⊆ T) :
    Function.support (x * y).coeff ⊆ T := by
  intro ν hν
  obtain ⟨μ, hμ, η, hη, rfl⟩ := Retest.CoefficientArray.support_mul_subset x y hν
  exact hadd μ (hx hμ) η (hy hη)

private theorem sba_level_mul {R : Type*} [CommRing R] {i : Fin m} {r s : ℝ}
    {x y : Retest.CoefficientArray m R}
    (hx : Function.support x.coeff ⊆ sbaLevel i r)
    (hy : Function.support y.coeff ⊆ sbaLevel i s) :
    Function.support (x * y).coeff ⊆ sbaLevel i (r + s) := by
  intro e he
  obtain ⟨μ, hμ, η, hη, rfl⟩ := Retest.CoefficientArray.support_mul_subset x y he
  exact sba_level_add i (hx hμ) (hy hη)

private theorem sba_mul_eq_one_support {R : Type*} [CommRing R]
    {T : Set (Retest.FlagExponent m)}
    (h0 : (0 : Retest.FlagExponent m) ∈ T)
    (hadd : ∀ x ∈ T, ∀ y ∈ T, x + y ∈ T)
    (hsub : ∀ x ∈ T, ∀ y, x + y ∈ T → y ∈ T)
    {x u : Retest.CoefficientArray m R}
    (hx : Function.support x.coeff ⊆ T) (hxu : x * u = 1) :
    Function.support u.coeff ⊆ T := by
  classical
  obtain ⟨u1, hu1⟩ : ∃ u1 : Retest.CoefficientArray m R,
      u1.coeff = fun ν => if ν ∈ T then u.coeff ν else 0 := by
    refine ⟨⟨fun ν => if ν ∈ T then u.coeff ν else 0,
      Retest.PrefixLeftFinite.mono u.prefixLeftFinite ?_⟩, rfl⟩
    intro ν hν
    rw [Function.mem_support] at hν ⊢
    intro h
    apply hν
    simp [h]
  obtain ⟨u2, hu2⟩ : ∃ u2 : Retest.CoefficientArray m R,
      u2.coeff = fun ν => if ν ∈ T then 0 else u.coeff ν := by
    refine ⟨⟨fun ν => if ν ∈ T then 0 else u.coeff ν,
      Retest.PrefixLeftFinite.mono u.prefixLeftFinite ?_⟩, rfl⟩
    intro ν hν
    rw [Function.mem_support] at hν ⊢
    intro h
    apply hν
    simp [h]
  have hu1c : ∀ ν, u1.coeff ν = if ν ∈ T then u.coeff ν else 0 := fun ν => by rw [hu1]
  have hu2c : ∀ ν, u2.coeff ν = if ν ∈ T then 0 else u.coeff ν := fun ν => by rw [hu2]
  have hsplit : u = u1 + u2 := by
    apply Retest.CoefficientArray.ext
    funext ν
    by_cases hν : ν ∈ T
    · simp [hu1c, hu2c, Retest.CoefficientArray.coeff_add, hν]
    · simp [hu1c, hu2c, Retest.CoefficientArray.coeff_add, hν]
  have hsu1 : Function.support u1.coeff ⊆ T := by
    intro ν hν
    by_contra hT
    exact (Function.mem_support.1 hν) (by rw [hu1c, if_neg hT])
  have hsu2 : ∀ ν, ν ∈ Function.support u2.coeff → ν ∉ T := by
    intro ν hν hT
    exact (Function.mem_support.1 hν) (by rw [hu2c, if_pos hT])
  have hxu1 : Function.support (x * u1).coeff ⊆ T := sba_mul_support hadd hx hsu1
  have hxu2 : ∀ ν, ν ∈ Function.support (x * u2).coeff → ν ∉ T := by
    intro ν hν hT
    obtain ⟨μ, hμ, η, hη, rfl⟩ := Retest.CoefficientArray.support_mul_subset x u2 hν
    exact hsu2 η hη (hsub μ (hx hμ) η hT)
  have hsum : x * u1 + x * u2 = 1 := by rw [← mul_add, ← hsplit, hxu]
  have hpt : ∀ ν, (x * u1).coeff ν + (x * u2).coeff ν =
      (1 : Retest.CoefficientArray m R).coeff ν := by
    intro ν
    have h := congrArg (fun z : Retest.CoefficientArray m R => z.coeff ν) hsum
    simpa [Retest.CoefficientArray.coeff_add] using h
  have hxu1one : x * u1 = 1 := by
    apply Retest.CoefficientArray.ext
    funext ν
    by_cases hν : ν ∈ T
    · have h2 : (x * u2).coeff ν = 0 := by
        by_contra h
        exact hxu2 ν (Function.mem_support.2 h) hν
      have h3 := hpt ν
      rw [h2, add_zero] at h3
      exact h3
    · have h1 : (x * u1).coeff ν = 0 := by
        by_contra h
        exact hν (hxu1 (Function.mem_support.2 h))
      have hne : ν ≠ 0 := fun h => hν (by rw [h]; exact h0)
      rw [h1, Retest.CoefficientArray.coeff_one, if_neg hne]
  have hxu2zero : x * u2 = 0 := by
    have h := hsum
    rw [hxu1one] at h
    simpa using h
  have hu2zero : u2 = 0 := by
    calc u2 = u2 * (x * u1) := by rw [hxu1one, mul_one]
      _ = (x * u2) * u1 := by ring
      _ = 0 := by rw [hxu2zero, zero_mul]
  have hcoeffsplit : ∀ ν, u.coeff ν = u1.coeff ν + u2.coeff ν := by
    intro ν
    rw [hsplit]
    simp [Retest.CoefficientArray.coeff_add]
  intro ν hν
  by_contra hT
  apply Function.mem_support.1 hν
  rw [hcoeffsplit ν, hu1c, if_neg hT, hu2zero]
  simp

private theorem sba_pow_support_level {R : Type*} [CommRing R] {i : Fin m} {r : ℝ}
    {x : Retest.CoefficientArray m R}
    (hx : Function.support x.coeff ⊆ sbaLevel i r) (p : ℕ) :
    Function.support (x ^ p).coeff ⊆ sbaLevel i ((p : ℝ) * r) := by
  induction p with
  | zero =>
    rw [pow_zero]
    intro e he
    have hz : e = 0 := by
      by_contra h
      rw [Function.mem_support, Retest.CoefficientArray.coeff_one, if_neg h] at he
      exact he rfl
    subst hz
    have h0 : ((0 : ℕ) : ℝ) * r = 0 := by simp
    rw [h0]
    exact sba_level_zero_mem i
  | succ p ih =>
    rw [pow_succ]
    have hcast : ((p + 1 : ℕ) : ℝ) * r = (p : ℝ) * r + r := by push_cast; ring
    rw [hcast]
    exact sba_level_mul ih hx

private theorem sba_inverse_support_level {R : Type*} [CommRing R] {i : Fin m}
    {x : Retest.CoefficientArray m R}
    (hx : Function.support x.coeff ⊆ sbaLevel i 0) :
    Function.support (Ring.inverse x).coeff ⊆ sbaLevel i 0 := by
  by_cases hu : IsUnit x
  · exact sba_mul_eq_one_support (sba_level_zero_mem i)
      (fun a ha b hb => by simpa [sbaLevel] using sba_level_add i ha hb)
      (fun a ha b hab => sba_level_sub_mem i ha hab)
      hx (Ring.mul_inverse_cancel x hu)
  · rw [Ring.inverse_non_unit x hu]
    intro e he
    simp at he

private theorem sba_monomial_const_support {ν : Space m} (g : Space n → ℂ) :
    Function.support (flagMonomial (b := b) m ν * flagConstant (b := b) m g).coeff ⊆
      {exponentOfCoordinates m ν} := by
  intro e he
  obtain ⟨μ, hμ, η, hη, rfl⟩ := Retest.CoefficientArray.support_mul_subset _ _ he
  have hμ' : μ ∈ Function.support
      (Retest.CoefficientArray.single (exponentOfCoordinates m ν)
        (1 : ComplexOrdinaryGerm b)).coeff := hμ
  have hη' : η ∈ Function.support
      (Retest.CoefficientArray.single (0 : Retest.FlagExponent m)
        (ordinaryGermAt b g)).coeff := hη
  have h1 := Retest.CoefficientArray.support_single_subset _ _ hμ'
  have h2 := Retest.CoefficientArray.support_single_subset _ _ hη'
  rw [Set.mem_singleton_iff] at h1 h2 ⊢
  simp only [h1, h2, add_zero]

private theorem sba_monomial_level (i : Fin m) (ν : Space m) (g : Space n → ℂ) :
    Function.support (flagMonomial (b := b) m ν * flagConstant (b := b) m g).coeff ⊆ sbaLevel i (ν i) := by
  intro e he
  have h := sba_monomial_const_support (ν := ν) g he
  rw [Set.mem_singleton_iff] at h
  rw [h]
  show exponentCoordinates m (exponentOfCoordinates m ν) i = ν i
  rw [exponentCoordinates_ofCoordinates]

private theorem sba_constant_level (i : Fin m) (g : Space n → ℂ) :
    Function.support (flagConstant (b := b) m g).coeff ⊆ sbaLevel i 0 := by
  intro e he
  have h : e ∈ ({0} : Set (Retest.FlagExponent m)) := by
    have h1 : e ∈ Function.support
        (Retest.CoefficientArray.single (0 : Retest.FlagExponent m)
          (ordinaryGermAt b g)).coeff := he
    exact Retest.CoefficientArray.support_single_subset _ _ h1
  rw [Set.mem_singleton_iff] at h
  rw [h]
  exact sba_level_zero_mem i

private theorem sba_formalDecay_level {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} :
    Function.support (formalDecay D (A.clockExpression 0)).coeff ⊆
      sbaLevel (stableLeadNode A) (stableLeadCoeff A) := by
  rw [sba_formalDecay_eq (A := A)]
  exact sba_monomial_level (stableLeadNode A) (stablePrimary A).coefficient _

private theorem sba_formalClock_level {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} :
    Function.support (formalClock D (A.clockExpression 0)).coeff ⊆
      sbaLevel (stableLeadNode A) 0 := by
  rw [sba_formalClock_eq (A := A)]
  refine sba_add_support ?_ (sba_constant_level (stableLeadNode A) _)
  refine sba_sum_support Finset.univ _ fun j _ => ?_
  by_cases hc : (stablePrimary A).coefficient j = 0
  · simp only [hc, Complex.ofReal_zero, sba_flagConstant_zero, zero_mul]
    intro e he
    simp at he
  · have hj : stableLeadNode A ≤ j :=
      not_lt.1 fun h => hc ((stablePrimary A).positive_leading.choose_spec.2 j h)
    have hF : F.coefficient j (stableLeadNode A) = 0 :=
      F.triangular j (stableLeadNode A) hj
    have hscale : Function.support (formalScale D j).coeff ⊆
        sbaLevel (stableLeadNode A) 0 := by
      have hval : (-F.coefficient j) (stableLeadNode A) = 0 := by simp [hF]
      unfold formalScale
      simpa [hval] using
        (sba_monomial_level (stableLeadNode A) (-F.coefficient j)
          (fun t => (Real.exp (D.background t j) : ℂ)))
    simpa using sba_level_mul (sba_constant_level (stableLeadNode A) _) hscale

private theorem sba_formalInverseClock_level {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} :
    Function.support (Ring.inverse (formalClock D (A.clockExpression 0))).coeff ⊆
      sbaLevel (stableLeadNode A) 0 :=
  sba_inverse_support_level sba_formalClock_level

private theorem sba_formalClockDecay_level {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} :
    Function.support (formalClock D (A.clockExpression 0) *
        formalDecay D (A.clockExpression 0)).coeff ⊆
      sbaLevel (stableLeadNode A) (stableLeadCoeff A) := by
  simpa using sba_level_mul sba_formalClock_level sba_formalDecay_level

private theorem sba_stableChargeZero (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) (ν : Space m)
    (p q r : ℕ)
    (hν : (ν (stableLeadNode A) : ℝ) ≠ stableLeadCoeff A * ((p + q : ℕ) : ℝ)) :
    (formalDecay D (A.clockExpression 0) ^ p *
        (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ q *
          Ring.inverse (formalClock D (A.clockExpression 0)) ^ r).coeff
        (exponentOfCoordinates m ν) = 0 := by
  have hprod : Function.support
      (formalDecay D (A.clockExpression 0) ^ p *
        (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ q *
          Ring.inverse (formalClock D (A.clockExpression 0)) ^ r).coeff ⊆
      sbaLevel (stableLeadNode A)
        ((p : ℝ) * stableLeadCoeff A + (q : ℝ) * stableLeadCoeff A) := by
    have hdecay := sba_formalDecay_level (C := C) (A := A)
    have hclockDecay := sba_formalClockDecay_level (C := C) (A := A)
    have hinverse := sba_formalInverseClock_level (C := C) (A := A)
    have hp := sba_pow_support_level (i := stableLeadNode A) (r := stableLeadCoeff A)
      hdecay p
    have hq := sba_pow_support_level (i := stableLeadNode A) (r := stableLeadCoeff A)
      hclockDecay q
    have hr := sba_pow_support_level (i := stableLeadNode A) (r := (0 : ℝ)) hinverse r
    have hmul := sba_level_mul hp hq
    simpa [add_zero] using sba_level_mul hmul hr
  by_contra hneCoeff
  have hmem := Function.mem_support.2 hneCoeff
  have hcoord := hprod hmem
  have hνval : (ν (stableLeadNode A) : ℝ) =
      ((p + q : ℕ) : ℝ) * stableLeadCoeff A := by
    have hx : exponentCoordinates m (exponentOfCoordinates m ν) (stableLeadNode A) =
        (p : ℝ) * stableLeadCoeff A + (q : ℝ) * stableLeadCoeff A := by
      change exponentCoordinates m (exponentOfCoordinates m ν) (stableLeadNode A) =
        (p : ℝ) * stableLeadCoeff A + (q : ℝ) * stableLeadCoeff A at hcoord
      exact hcoord
    rw [exponentCoordinates_ofCoordinates] at hx
    calc
      (ν (stableLeadNode A) : ℝ) =
          (p : ℝ) * stableLeadCoeff A + (q : ℝ) * stableLeadCoeff A := hx
      _ = ((p + q : ℕ) : ℝ) * stableLeadCoeff A := by push_cast; ring
  apply hν
  rw [hνval]
  ring

private theorem sba_stable_flagEvaluation (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} :
    (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 0) =
        formalDecay D (A.clockExpression 0) ∧
      (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
          (stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta (stableChartData A) y)) =
        formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0) ∧
      (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
          y.1 2 * (1 + stableTheta (stableChartData A) y)⁻¹) =
        Ring.inverse (formalClock D (A.clockExpression 0)) ∧
      (∀ κ ℓ d, (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
          (fun y => stableTripleJetCoefficient C word X.coefficient κ ℓ d
            (stableBoundedPointAt (stableChartData A) y.2)) =
        flagConstant (b := b) m (fun t => stableTripleJetCoefficient C word X.coefficient κ ℓ d
          (stableBoundedArguments C (A.boundedArguments t)))) ∧
      ∀ (a₀ ℓ d : ℕ) (ν : Space m),
        (ν (stableLeadNode A) : ℝ) ≠ stableLeadCoeff A * ((a₀ + ℓ : ℕ) : ℝ) →
        (formalDecay D (A.clockExpression 0) ^ a₀ *
          (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ ℓ *
            Ring.inverse (formalClock D (A.clockExpression 0)) ^ d).coeff
          (exponentOfCoordinates m ν) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sba_stableSlotZero X C word (stableChartData A), sba_formalDecay_eq]
  · exact sba_stableClockDecay_eval X C hC word (A := A)
  · exact sba_stableInverseClock_eval X C hC word (A := A)
  · intro κ ℓ d
    exact sba_stableTripleJetCoefficient_eval X C hC word (A := A) κ ℓ d
  · intro a₀ ℓ d ν hν
    exact sba_stableChargeZero X C word A ν a₀ ℓ d hν

/-! Local coefficient assembly helpers. -/
private theorem sbb_expCoord_add {m : ℕ} (x y : Space m) :
    exponentOfCoordinates m (x + y) = exponentOfCoordinates m x + exponentOfCoordinates m y := by
  induction m with
  | zero =>
    change (PUnit.unit : PUnit) = PUnit.unit + PUnit.unit
    exact Subsingleton.elim _ _
  | succ m ih =>
    have htail : Fin.tail (x + y) = Fin.tail x + Fin.tail y := by
      funext i
      rfl
    change toLex (x 0 + y 0, exponentOfCoordinates m (Fin.tail (x + y))) =
      toLex (x 0, exponentOfCoordinates m (Fin.tail x)) +
        toLex (y 0, exponentOfCoordinates m (Fin.tail y))
    rw [← toLex_add]
    apply toLex.injective
    simp [htail, ih]

private theorem sbb_expCoord_sum {m : ℕ} {ι : Type*} (s : Finset ι) (x : ι → Space m) :
    exponentOfCoordinates m (∑ i ∈ s, x i) = ∑ i ∈ s, exponentOfCoordinates m (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exponentOfCoordinates_zero m
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sbb_expCoord_add, ih]

private theorem sbb_expCoord_nsmul {m : ℕ} (k : ℕ) (x : Space m) :
    exponentOfCoordinates m (k • x) = k • exponentOfCoordinates m x := by
  induction k with
  | zero => simpa using exponentOfCoordinates_zero m
  | succ k ih => rw [succ_nsmul, succ_nsmul, sbb_expCoord_add, ih]

/-- The product exponent of a multi-index lies in the additive closure of the exponents. -/
private theorem sbb_productExponent_mem {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (P : FlagPresentation E) (β : Fin P.count → ℕ) :
    P.productExponent β ∈
      AddSubmonoid.closure (Set.range fun t => exponentOfCoordinates m (P.exponent t)) := by
  unfold FlagPresentation.productExponent
  have h : ∑ t, (β t : ℝ) • P.exponent t = ∑ t, β t • P.exponent t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.cast_smul_eq_nsmul]
  rw [h, sbb_expCoord_sum]
  refine AddSubmonoid.sum_mem _ fun t _ => ?_
  rw [sbb_expCoord_nsmul]
  exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self t)) _

/-! ### Support of the flag evaluation and of the triple series -/

/-- The flag evaluation has nonzero coefficients only in the additive closure of its exponents. -/
private theorem sbb_flagEvaluation_support {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (P : FlagPresentation E) (f : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (ν : Retest.FlagExponent m)
    (hν : (P.flagEvaluation f).coeff ν ≠ 0) :
    ν ∈ AddSubmonoid.closure (Set.range fun t => exponentOfCoordinates m (P.exponent t)) := by
  classical
  by_contra hmem
  apply hν
  have hzero : (∑ᶠ β : Fin P.count → ℕ, if P.productExponent β = ν then
      P.smallCoeffGerm f β * ∏ t, P.factorGerm t ^ β t else 0) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro β
    split_ifs with h
    · exact absurd (h ▸ sbb_productExponent_mem P β) hmem
    · rfl
  unfold FlagPresentation.flagEvaluation arrayOfCoeff
  split_ifs <;> simp [hzero]

/-- Powers of an array with support in an additive submonoid keep that bound. -/
private theorem sbb_pow_support {R : Type*} [CommRing R] (X : Retest.CoefficientArray m R)
    (M : AddSubmonoid (Retest.FlagExponent m))
    (hX : Function.support X.coeff ⊆ (M : Set (Retest.FlagExponent m))) (j : ℕ) :
    Function.support (X ^ j).coeff ⊆ (M : Set (Retest.FlagExponent m)) := by
  induction j with
  | zero =>
    intro ν hν
    rw [pow_zero] at hν
    have h0 : ν = 0 := by
      by_contra h
      apply Function.mem_support.1 hν
      rw [Retest.CoefficientArray.coeff_one, if_neg h]
    rw [h0]
    exact M.zero_mem
  | succ j ih =>
    intro ν hν
    rw [pow_succ] at hν
    obtain ⟨x, hx, z, hz, rfl⟩ := Set.mem_add.1 (Retest.CoefficientArray.support_mul_subset _ _ hν)
    exact M.add_mem (ih hx) (hX hz)

private theorem sbb_arrayOfCoeff_coeff {R : Type*} [Ring R] (f : Retest.FlagExponent m → R)
    (hf : Retest.PrefixLeftFinite (Function.support f)) :
    (arrayOfCoeff f).coeff = f := by
  classical
  unfold arrayOfCoeff
  rw [dif_pos hf]

/-- The support of the triple substitution lies in a prefix-left finite additive submonoid when the
three arrays are supported there. -/
private theorem sbb_tripleSupport_prefixLeftFinite {R : Type*} [CommRing R] (c : ℕ → ℕ → ℕ → R)
    (ζ Q y : Retest.CoefficientArray m R) (M : AddSubmonoid (Retest.FlagExponent m))
    (hM : Retest.PrefixLeftFinite (M : Set (Retest.FlagExponent m)))
    (hζ : Function.support ζ.coeff ⊆ (M : Set (Retest.FlagExponent m)))
    (hQ : Function.support Q.coeff ⊆ (M : Set (Retest.FlagExponent m)))
    (hy : Function.support y.coeff ⊆ (M : Set (Retest.FlagExponent m))) :
    Retest.PrefixLeftFinite (Function.support fun ν : Retest.FlagExponent m =>
      ∑ᶠ p : ℕ × ℕ × ℕ, c p.1 p.2.1 p.2.2 * (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff ν) := by
  have hmul : ∀ X Y : Retest.CoefficientArray m R,
      Function.support X.coeff ⊆ (M : Set (Retest.FlagExponent m)) →
      Function.support Y.coeff ⊆ (M : Set (Retest.FlagExponent m)) →
      Function.support (X * Y).coeff ⊆ (M : Set (Retest.FlagExponent m)) := by
    intro X Y hX' hY' μ hμ
    obtain ⟨x, hx, z, hz, rfl⟩ := Set.mem_add.1 (Retest.CoefficientArray.support_mul_subset X Y hμ)
    exact M.add_mem (hX' hx) (hY' hz)
  refine Retest.PrefixLeftFinite.mono hM ?_
  intro ν hν
  have hne : (∑ᶠ p : ℕ × ℕ × ℕ, c p.1 p.2.1 p.2.2 *
      (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff ν) ≠ 0 := hν
  obtain ⟨p, hp⟩ : ∃ p : ℕ × ℕ × ℕ,
      c p.1 p.2.1 p.2.2 * (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff ν ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (finsum_eq_zero_of_forall_eq_zero h)
  have hX : (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff ν ≠ 0 := fun h => hp (by rw [h, mul_zero])
  have hfin := hmul _ _ (hmul _ _ (sbb_pow_support ζ M hζ p.1) (sbb_pow_support Q M hQ p.2.1))
    (sbb_pow_support y M hy p.2.2)
  exact hfin hX

/-! ### Band-`m` extraction and the matching bound -/

/-- Coordinates before the first nonzero one vanish. -/
private theorem sbb_firstIndex_zero_of_lt {ν : Space m} {l : ℕ} (hl : l < m)
    (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  rw [flagFirstIndex, dif_pos hex] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

/-- The first nonzero index of a positive exponent tuple is before `m`. -/
private theorem sbb_firstIndex_lt (ν : Space m) (h : 0 < exponentOfCoordinates m ν) :
    flagFirstIndex ν < m := by
  classical
  by_contra hcon
  have hzero : ν = 0 := by
    funext l
    apply sbb_firstIndex_zero_of_lt l.isLt
    exact lt_of_lt_of_le l.isLt (Nat.le_of_not_lt hcon)
  rw [hzero, exponentOfCoordinates_zero] at h
  exact lt_irrefl _ h

/-- Only finitely many multi-indices match a prefix, so their coordinate in one small argument is
bounded. -/
private theorem sbb_matches_bound {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (P : FlagPresentation E) (ν : Space m) (i : Fin P.count) :
    ∃ N : ℕ, ∀ β : Fin P.count → ℕ, P.Matches m le_rfl ν β → β i ≤ N := by
  obtain ⟨N, hN⟩ := ((P.matches_finite m le_rfl ν).image fun β => β i).bddAbove
  exact ⟨N, fun β hβ => hN (Set.mem_image_of_mem _ hβ)⟩

open Classical in
/-- Band-`m` extraction when every small argument is early: the matching sum of Taylor coefficients
of the presentation value at the ordinary point, times the ordinary factors. -/
private theorem sbb_extract_top {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (P : FlagPresentation E) (hE : ∀ t, P.Early m t) (ν : Space m) (w : ComplexSpace n) :
    P.extract m le_rfl ν (Fin.append w 0) =
      ∑ᶠ β : Fin P.count → ℕ, if P.Matches m le_rfl ν β then
        smallTaylorCoeff P.value (0, w) β * ∏ t, P.factor t w ^ β t else 0 := by
  classical
  unfold FlagPresentation.extract
  refine finsum_congr fun β => ?_
  have hcp : complexOrdinaryPart (Fin.append w 0 : ComplexSpace (n + k)) = w := by
    funext j
    simp [complexOrdinaryPart]
  have hpt : P.pointAt m (Fin.append w 0) = ((0 : Fin P.count → ℂ), w) := by
    unfold FlagPresentation.pointAt
    refine Prod.ext ?_ ?_
    · funext t
      simp [hE t]
    · exact hcp
  have hsh : ∀ t, P.shifted m t (Fin.append w 0) = P.factor t w := by
    intro t
    unfold FlagPresentation.shifted flagShiftFrom
    have h0 : ∀ l : Fin m, (if m ≤ l.val then ((P.exponent t l : ℝ) : ℂ) *
        flagScales E (Fin.append w 0 : ComplexSpace (n + k)) l else 0) = 0 :=
      fun l => if_neg (not_le.mpr l.isLt)
    simp [h0, hcp]
  simp only [hpt, hsh]

/-! ### Germs at the base point -/

/-- Germs of functions that agree near the base point coincide. -/
private theorem sbb_germ_congr {g₁ g₂ : Space n → ℂ} (h : g₁ =ᶠ[nhds b] g₂) :
    ordinaryGermAt b g₁ = ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  by_cases h₁ : AnalyticAt ℝ g₁ b
  · have h₂ : AnalyticAt ℝ g₂ b := h₁.congr h
    rw [dif_pos h₁, dif_pos h₂]
    exact (ComplexOrdinaryGerm.ofFun_eq_iff h₁ h₂).2 h
  · have h₂ : ¬AnalyticAt ℝ g₂ b := fun h₂ => h₁ (h₂.congr h.symm)
    rw [dif_neg h₁, dif_neg h₂]

private theorem sbb_germ_zero : ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
  unfold ordinaryGermAt
  rw [dif_pos analyticAt_const]
  rfl

private theorem sbb_germ_one : ordinaryGermAt b (fun _ => (1 : ℂ)) = 1 := by
  unfold ordinaryGermAt
  rw [dif_pos analyticAt_const]
  apply Subtype.ext
  rfl

/-- The germ of a sum of analytic functions is the sum of the germs. -/
private theorem sbb_germ_add {g₁ g₂ : Space n → ℂ} (h₁ : AnalyticAt ℝ g₁ b)
    (h₂ : AnalyticAt ℝ g₂ b) :
    ordinaryGermAt b (fun t => g₁ t + g₂ t) = ordinaryGermAt b g₁ + ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  have h₃ : AnalyticAt ℝ (fun t => g₁ t + g₂ t) b := h₁.add h₂
  rw [dif_pos h₁, dif_pos h₂, dif_pos h₃]
  rfl

/-- Finite sums of functions analytic at the base point are analytic. -/
private theorem sbb_analyticAt_sum {ι : Type*} (s : Finset ι) (g : ι → Space n → ℂ)
    (h : ∀ i ∈ s, AnalyticAt ℝ (g i) b) :
    AnalyticAt ℝ (fun t => ∑ i ∈ s, g i t) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : Space n => (0 : ℂ)) b)
  | insert i s hi ih =>
    have h1 : AnalyticAt ℝ (g i) b := h i (Finset.mem_insert_self _ _)
    have h2 : AnalyticAt ℝ (fun t => ∑ j ∈ s, g j t) b :=
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hsum : AnalyticAt ℝ (fun t => g i t + ∑ j ∈ s, g j t) b := h1.add h2
    simpa only [Finset.sum_insert hi] using hsum

/-- The germ of a finite sum of analytic functions is the sum of the germs. -/
private theorem sbb_germ_sum {ι : Type*} (s : Finset ι) :
    ∀ (g : ι → Space n → ℂ), (∀ i ∈ s, AnalyticAt ℝ (g i) b) →
      ordinaryGermAt b (fun t => ∑ i ∈ s, g i t) = ∑ i ∈ s, ordinaryGermAt b (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro g _
    simp only [Finset.sum_empty]
    exact sbb_germ_zero
  | insert i s hi ih =>
    intro g h
    have hi' : AnalyticAt ℝ (g i) b := h i (Finset.mem_insert_self _ _)
    have hs' : AnalyticAt ℝ (fun t => ∑ j ∈ s, g j t) b :=
      sbb_analyticAt_sum s g (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    rw [sbb_germ_add hi' hs', ih g (fun j hj => h j (Finset.mem_insert_of_mem hj))]

/-! ### The flag evaluation of analytic functions -/

/-- An analytic function on an open set around the base point of the presentation is small-analytic. -/
private theorem sbb_smallAnalytic_of_open {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (P : FlagPresentation E) {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    {S : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hS : IsOpen S)
    (h0 : ((0 : Fin P.count → ℂ), complexify b) ∈ S) (hf : AnalyticOnNhd ℂ f S) :
    P.SmallAnalytic f := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp (hS.mem_nhds h0)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hu
  have hcv : complexify b ∈ interior v := mem_interior_iff_mem_nhds.mpr hv
  refine ⟨ρ, interior v, hρ, isOpen_interior, hcv, ?_⟩
  refine (hf.mono ?_)
  exact (Set.prod_mono hball interior_subset).trans huv

/-- The flag evaluation of the constant function one is one. -/
private theorem sbb_flagEvaluation_one {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (P : FlagPresentation E) : P.flagEvaluation (fun _ => (1 : ℂ)) = 1 := by
  have h := P.flagEvaluation_ordinary (V := Set.univ) (h := fun _ : ComplexSpace n => (1 : ℂ))
    isOpen_univ (Set.mem_univ _) analyticOnNhd_const
  have hc : flagConstant (b := b) m (fun _ : Space n => (1 : ℂ)) = 1 := by
    unfold flagConstant
    rw [sbb_germ_one, map_one]
  simpa [hc] using h

/-- Powers of an analytic function: the flag evaluation of a power is the power of the flag
evaluation. -/
private theorem sbb_pow_eval {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (P : FlagPresentation E) (Ω : Set ((Fin P.count → ℂ) × ComplexSpace n)) (hΩ : IsOpen Ω)
    (h0 : ((0 : Fin P.count → ℂ), complexify b) ∈ Ω)
    (f : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (hf : AnalyticOnNhd ℂ f Ω) (j : ℕ) :
    P.flagEvaluation (fun y => f y ^ j) = P.flagEvaluation f ^ j := by
  have hSA : ∀ g : (Fin P.count → ℂ) × ComplexSpace n → ℂ, AnalyticOnNhd ℂ g Ω →
      P.SmallAnalytic g := fun g hg => sbb_smallAnalytic_of_open P hΩ h0 hg
  induction j with
  | zero =>
    simp only [pow_zero]
    exact sbb_flagEvaluation_one _
  | succ j ih =>
    have hfun : (fun y : (Fin P.count → ℂ) × ComplexSpace n => f y ^ (j + 1)) =
        fun y => f y ^ j * f y := funext fun y => pow_succ _ _
    have hm : P.flagEvaluation (fun y : (Fin P.count → ℂ) × ComplexSpace n => f y ^ j * f y) =
        P.flagEvaluation (fun y : (Fin P.count → ℂ) × ComplexSpace n => f y ^ j) *
          P.flagEvaluation f :=
      P.flagEvaluation_mul (hSA _ fun y hy => (hf y hy).pow j) (hSA _ hf)
    rw [hfun, hm, ih, pow_succ]

/-! ### Vanishing of Taylor coefficients below the degree of a coordinate power -/

/-- Counting the directions outside the kernel of `ℓ` when the last direction is peeled off. -/
private theorem sbb_card_filter_succ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ℓ : V →L[ℂ] ℂ) (k : ℕ) (v : Fin (k + 1) → V) :
    (Finset.univ.filter fun r : Fin (k + 1) => ℓ (v r) ≠ 0).card =
      (Finset.univ.filter fun r : Fin k => ℓ (v r.castSucc) ≠ 0).card +
        (if ℓ (v (Fin.last k)) ≠ 0 then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]

/-- Derivative of `ℓ ^ (e + 1) * G` in a direction `u`, where `ℓ` is linear. -/
private theorem sbb_fderivWithin_pow_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ℓ : V →L[ℂ] ℂ) {U : Set V} (hU : IsOpen U) {G : V → ℂ} (hG : ContDiffOn ℂ (⊤ : ℕ∞) G U)
    (e : ℕ) {y : V} (hy : y ∈ U) (u : V) :
    fderivWithin ℂ (fun z => ℓ z ^ (e + 1) * G z) U y u =
      ((e + 1 : ℕ) : ℂ) * (ℓ y ^ e * ℓ u) * G y + ℓ y ^ (e + 1) * fderivWithin ℂ G U y u := by
  have hGd : DifferentiableAt ℂ G y := (hG.differentiableOn (by simp)).differentiableAt
    (hU.mem_nhds hy)
  have hprod : HasFDerivAt (fun z => ℓ z ^ (e + 1) * G z)
      (ℓ y ^ (e + 1) • fderiv ℂ G y + G y • (((e + 1) • ℓ y ^ (e + 1 - 1)) • ℓ)) y :=
    ((ℓ.hasFDerivAt : HasFDerivAt ℓ ℓ y).pow (e + 1)).mul hGd.hasFDerivAt
  simp only [fderivWithin_of_isOpen hU hy]
  rw [hprod.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

/-- Iterated derivatives of `ℓ ^ e * G` vanish at a zero of the linear form `ℓ` when fewer than `e`
of the directions lie outside its kernel. The proof peels off the last direction. -/
private theorem sbb_iteratedFDerivWithin_pow_mul_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (ℓ : V →L[ℂ] ℂ) {U : Set V} (hU : IsOpen U) {x : V} (hx : x ∈ U)
    (hℓx : ℓ x = 0) (k : ℕ) :
    ∀ (e : ℕ) (G : V → ℂ), ContDiffOn ℂ (⊤ : ℕ∞) G U → ∀ v : Fin k → V,
      (Finset.univ.filter fun r => ℓ (v r) ≠ 0).card < e →
      iteratedFDerivWithin ℂ k (fun y => ℓ y ^ e * G y) U x v = 0 := by
  induction k with
  | zero =>
    intro e G _ v hcard
    have he : 0 < e := by simpa using hcard
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [iteratedFDerivWithin_zero_apply]
    simp [hℓx]
  | succ k ih =>
    intro e G hG v hcard
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := by
      have : 0 < e := lt_of_le_of_lt (Nat.zero_le _) hcard
      exact ⟨e - 1, by omega⟩
    have hdiff : UniqueDiffOn ℂ U := hU.uniqueDiffOn
    have hℓc : ContDiff ℂ (⊤ : ℕ∞) ℓ := ℓ.contDiff
    have hF : ContDiffOn ℂ (⊤ : ℕ∞) (fun z => ℓ z ^ (e' + 1) * G z) U :=
      (hℓc.pow (e' + 1)).contDiffOn.mul hG
    have hC : ContDiffOn ℂ (⊤ : ℕ∞) (fun y => fderivWithin ℂ (fun z => ℓ z ^ (e' + 1) * G z) U y) U :=
      hF.fderivWithin hdiff (by simp)
    have hpeel : iteratedFDerivWithin ℂ (k + 1) (fun y => ℓ y ^ (e' + 1) * G y) U x v =
        iteratedFDerivWithin ℂ k (fun y => fderivWithin ℂ (fun z => ℓ z ^ (e' + 1) * G z) U y
          (v (Fin.last k))) U x (Fin.init v) := by
      rw [iteratedFDerivWithin_succ_apply_right hdiff hx,
        iteratedFDerivWithin_clm_apply_const_apply hdiff hC (by simp) hx]
    have hGu : ContDiffOn ℂ (⊤ : ℕ∞) (fun y => fderivWithin ℂ G U y (v (Fin.last k))) U :=
      (hG.fderivWithin hdiff (by simp)).clm_apply contDiffOn_const
    have hA₀ : ContDiffOn ℂ (⊤ : ℕ∞)
        (fun y => ℓ y ^ e' * (((e' + 1 : ℕ) : ℂ) * ℓ (v (Fin.last k)) * G y)) U :=
      (hℓc.pow e').contDiffOn.mul (contDiffOn_const.mul hG)
    have hB₀ : ContDiffOn ℂ (⊤ : ℕ∞)
        (fun y => ℓ y ^ (e' + 1) * fderivWithin ℂ G U y (v (Fin.last k))) U :=
      (hℓc.pow (e' + 1)).contDiffOn.mul hGu
    have hEq : EqOn (fun y => fderivWithin ℂ (fun z => ℓ z ^ (e' + 1) * G z) U y (v (Fin.last k)))
        ((fun y => ℓ y ^ e' * (((e' + 1 : ℕ) : ℂ) * ℓ (v (Fin.last k)) * G y)) +
          (fun y => ℓ y ^ (e' + 1) * fderivWithin ℂ G U y (v (Fin.last k)))) U := by
      intro y hy
      simp only [Pi.add_apply]
      rw [sbb_fderivWithin_pow_mul ℓ hU hG e' hy]
      ring
    have hcardsplit := sbb_card_filter_succ ℓ k v
    have hAzero : (iteratedFDerivWithin ℂ k (fun y =>
        ℓ y ^ e' * (((e' + 1 : ℕ) : ℂ) * ℓ (v (Fin.last k)) * G y)) U x) (Fin.init v) = 0 := by
      by_cases hu0 : ℓ (v (Fin.last k)) = 0
      · have hfun : (fun y => ℓ y ^ e' * (((e' + 1 : ℕ) : ℂ) * ℓ (v (Fin.last k)) * G y)) =
            fun _ => 0 := by
          funext y
          simp [hu0]
        rw [hfun]
        simp
      · have hcard' : (Finset.univ.filter fun r : Fin k => ℓ (v r.castSucc) ≠ 0).card < e' := by
          have h1 : (if ℓ (v (Fin.last k)) ≠ 0 then 1 else 0) = 1 := if_pos hu0
          rw [hcardsplit, h1] at hcard
          omega
        exact ih e' (fun y => ((e' + 1 : ℕ) : ℂ) * ℓ (v (Fin.last k)) * G y)
          (contDiffOn_const.mul hG) (Fin.init v) hcard'
    have hBzero : (iteratedFDerivWithin ℂ k (fun y =>
        ℓ y ^ (e' + 1) * fderivWithin ℂ G U y (v (Fin.last k))) U x) (Fin.init v) = 0 := by
      have hcard' : (Finset.univ.filter fun r : Fin k => ℓ (v r.castSucc) ≠ 0).card < e' + 1 := by
        have h3 := Nat.le_add_right (Finset.univ.filter fun r : Fin k => ℓ (v r.castSucc) ≠ 0).card
          (if ℓ (v (Fin.last k)) ≠ 0 then 1 else 0)
        rw [hcardsplit] at hcard
        omega
      exact ih (e' + 1) (fun y => fderivWithin ℂ G U y (v (Fin.last k))) hGu (Fin.init v) hcard'
    rw [hpeel, iteratedFDerivWithin_congr hEq hx k,
      iteratedFDerivWithin_add_apply ((hA₀.of_le (by simp)).contDiffWithinAt hx)
        ((hB₀.of_le (by simp)).contDiffWithinAt hx) hdiff hx,
      ContinuousMultilinearMap.add_apply, hAzero, hBzero, add_zero]

/-- Counting the positions of a value in a list. -/
private theorem sbb_card_get_eq_count {α : Type*} [DecidableEq α] (L : List α) (c : α) :
    (Finset.univ.filter fun r : Fin L.length => L.get r = c).card = L.count c := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have h1 : (Finset.univ.filter fun r : Fin (x :: L).length => (x :: L).get r = c).card =
        (if x = c then 1 else 0) + (Finset.univ.filter fun r : Fin L.length => L.get r = c).card := by
      rw [Finset.card_filter, Finset.card_filter]
      erw [Fin.sum_univ_succ]
      simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
      rfl
    rw [h1, ih, List.count_cons]
    by_cases hx : x = c
    · simp [hx, add_comm]
    · simp [hx]

/-- The number of times a coordinate occurs in the multi-index list is its multiplicity. -/
private theorem sbb_count_multiIndexList {p : ℕ} (β : Fin p → ℕ) (c : Fin p) :
    (multiIndexList β).count c = β c := by
  classical
  unfold multiIndexList
  rw [List.count_flatMap]
  have h : ∀ t : Fin p, (List.replicate (β t) t).count c = if t = c then β t else 0 := by
    intro t
    rw [List.count_replicate]
    by_cases htc : t = c
    · subst htc
      simp
    · simp [htc, Ne.symm htc]
  simp only [Function.comp_def, h]
  rw [← Fin.sum_univ_def]
  simp

/-- The Taylor coefficient of a coordinate power times an analytic function vanishes below the
degree of the power. -/
private theorem sbb_smallTaylor_pow_zero {p : ℕ} (i : Fin p) (d : ℕ)
    (G : (Fin p → ℂ) × ComplexSpace n → ℂ) {w : ComplexSpace n}
    (hG : AnalyticAt ℂ G ((0 : Fin p → ℂ), w)) (β : Fin p → ℕ) (hβ : β i < d) :
    smallTaylorCoeff (fun y => (y.1 i) ^ d * G y) (0, w) β = 0 := by
  classical
  obtain ⟨U, hUsub, hUo, hxU⟩ := mem_nhds_iff.mp hG.eventually_analyticAt
  have hGU : ContDiffOn ℂ (⊤ : ℕ∞) G U := fun z hz => ((hUsub hz).contDiffAt).contDiffWithinAt
  let ℓ : ((Fin p → ℂ) × ComplexSpace n) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (Fin p → ℂ) (ComplexSpace n))
  have hℓ : ∀ y : (Fin p → ℂ) × ComplexSpace n, ℓ y = y.1 i := fun y => rfl
  have hℓx : ℓ ((0 : Fin p → ℂ), w) = 0 := by simp [hℓ]
  have hcard : (Finset.univ.filter fun r : Fin (multiIndexList β).length =>
      ℓ ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ComplexSpace n)) ≠ 0).card < d := by
    have hfilt : (Finset.univ.filter fun r : Fin (multiIndexList β).length =>
        ℓ ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ComplexSpace n)) ≠ 0) =
        Finset.univ.filter fun r : Fin (multiIndexList β).length => (multiIndexList β).get r = i := by
      apply Finset.filter_congr
      intro r _
      rw [hℓ]
      simp only [Pi.single_apply]
      by_cases h : (multiIndexList β).get r = i <;> simp [h, eq_comm]
    rw [hfilt, sbb_card_get_eq_count, sbb_count_multiIndexList]
    exact hβ
  have hiter := sbb_iteratedFDerivWithin_pow_mul_zero ℓ hUo hxU hℓx (multiIndexList β).length d G hGU
    (fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ComplexSpace n))) hcard
  have hiter' : iteratedFDerivWithin ℂ (multiIndexList β).length
      (fun y : (Fin p → ℂ) × ComplexSpace n => (y.1 i) ^ d * G y) U ((0 : Fin p → ℂ), w)
      (fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ComplexSpace n))) = 0 :=
    hiter
  unfold smallTaylorCoeff
  rw [← (iteratedFDerivWithin_of_isOpen (multiIndexList β).length hUo) hxU, hiter', zero_div]


/-! ### The three formal arrays of the stable substitution -/

private theorem sbb_clock_primary {C : StableCertificate K S} {A : PrimitiveFlagMap (.stable S C) D} :
    A.clockExpression 0 = .primary (stable_clock_primary A).choose :=
  (stable_clock_primary A).choose_spec

private theorem sbb_formalDecay_eq {C : StableCertificate K S} {A : PrimitiveFlagMap (.stable S C) D} :
    formalDecay D (A.clockExpression 0) =
      flagMonomial m (stablePrimary A).coefficient *
        flagConstant m (fun t => ((Real.exp (-(stablePrimary A).ordinary.value t) : ℝ) : ℂ)) := by
  rw [sbb_clock_primary]
  rfl

private theorem sbb_formalClock_eq {C : StableCertificate K S} {A : PrimitiveFlagMap (.stable S C) D} :
    formalClock D (A.clockExpression 0) =
      (∑ j, flagConstant m (fun _ => ((stablePrimary A).coefficient j : ℂ)) * formalScale D j) +
        flagConstant m (fun t => (((stablePrimary A).ordinary.value t : ℝ) : ℂ)) := by
  rw [sbb_clock_primary]
  rfl

/-- The endpoint damping is supported in the exponent monoid of the presentation. -/
private theorem sbb_decay_support (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) :
    Function.support (formalDecay D (A.clockExpression 0)).coeff ⊆ stableExponentMonoid A := by
  have h := sbb_flagEvaluation_support (stablePresentation X C word (stableChartData A) 0 0)
    (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 0)
  have hEval : (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 0) =
      formalDecay D (A.clockExpression 0) := by
    rw [sba_stableSlotZero X C word (stableChartData A), sba_formalDecay_eq]
  rw [← hEval]
  exact h

/-- The clock-weighted endpoint damping is supported in the exponent monoid. -/
private theorem sbb_clockDecay_support (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) :
    Function.support (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)).coeff ⊆
      stableExponentMonoid A := by
  have h := sbb_flagEvaluation_support (stablePresentation X C word (stableChartData A) 0 0)
    (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta (stableChartData A) y))
  rw [← sba_stableClockDecay_eval X C hC word (A := A)]
  exact h

/-- The inverse clock is supported in the exponent monoid. -/
private theorem sbb_inverseClock_support (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) :
    Function.support (Ring.inverse (formalClock D (A.clockExpression 0))).coeff ⊆
      stableExponentMonoid A := by
  have h := sbb_flagEvaluation_support (stablePresentation X C word (stableChartData A) 0 0)
    (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      y.1 2 * (1 + stableTheta (stableChartData A) y)⁻¹)
  rw [← sba_stableInverseClock_eval X C hC word (A := A)]
  exact h

/-- The coefficient function of the extracted stable array is that of the triple series. -/
private theorem sbb_triple_coeff (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) (sign : Bool)
    (ν : Retest.FlagExponent m) :
    ((stableExtractedArray X C A word) sign).coeff ν =
      ∑ᶠ p : ℕ × ℕ × ℕ,
        (if p.2.1 = 0 then
          ordinaryGermAt b (fun t => stableJetCoefficient C word X.coefficient p.1 p.2.2
            (stableBoundedArguments C (A.boundedArguments t))) else 0) *
          (formalDecay D (A.clockExpression 0) ^ p.1 *
            (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ p.2.1 *
              Ring.inverse (formalClock D (A.clockExpression 0)) ^ p.2.2).coeff ν := by
  have hPLF : Retest.PrefixLeftFinite (Function.support fun ν : Retest.FlagExponent m =>
      ∑ᶠ p : ℕ × ℕ × ℕ,
        (if p.2.1 = 0 then
          ordinaryGermAt b (fun t => stableJetCoefficient C word X.coefficient p.1 p.2.2
            (stableBoundedArguments C (A.boundedArguments t))) else 0) *
          (formalDecay D (A.clockExpression 0) ^ p.1 *
            (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ p.2.1 *
              Ring.inverse (formalClock D (A.clockExpression 0)) ^ p.2.2).coeff ν) :=
    sbb_tripleSupport_prefixLeftFinite
      (fun i l j => if l = 0 then
        ordinaryGermAt b (fun t => stableJetCoefficient C word X.coefficient i j
          (stableBoundedArguments C (A.boundedArguments t))) else 0)
      _ _ _
      (AddSubmonoid.closure (Set.range fun t : Fin (m + 3) => exponentOfCoordinates m (stableExponent A t)))
      (stableExponentMonoid_prefixLeftFinite A)
      (sbb_decay_support X C word A) (sbb_clockDecay_support X C hC word A)
      (sbb_inverseClock_support X C hC word A)
  show (arrayOfCoeff _).coeff ν = _
  rw [sbb_arrayOfCoeff_coeff _ hPLF]

/-! ### Analyticity on the wide room -/

/-- The ratio-and-clock function of a stable chart is analytic at points whose ordinary part lies in
the chart domain. -/
private theorem sbb_theta_analyticAt {C : StableCertificate K S} {A : PrimitiveFlagMap (.stable S C) D}
    {E : FlagChartExtension D} (Y : StableChartData A E)
    (y : (Fin (m + 3) → ℂ) × ComplexSpace n) (hy : y.2 ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (stableTheta Y) y := by
  have hclockDom : y.2 ∈ Y.clock.domain := by
    change y.2 ∈ (E.domain ∩ Y.clock.domain) ∩ ⋂ j, (Y.bounded j).domain at hy
    exact hy.1.2
  have hsmall : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1) y :=
    analyticAt_fst
  have hratio : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      ∑ l : Fin m, (stableRatioCoeff A l : ℂ) * z.1 (stableRatioIndex l)) y :=
    Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.mul ((analyticAt_pi_iff.mp hsmall) (stableRatioIndex l))
  have hclock : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value z.2) y :=
    (Y.clock.analytic _ hclockDom).comp analyticAt_snd
  have hcoord : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 2) y :=
    (analyticAt_pi_iff.mp hsmall) 2
  have hcorrection : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value z.2 * z.1 2) y :=
    hclock.mul hcoord
  change AnalyticAt ℂ (fun z =>
    (∑ l : Fin m, (stableRatioCoeff A l : ℂ) * z.1 (stableRatioIndex l)) +
      Y.clock.value z.2 * z.1 2) y
  exact hratio.add hcorrection

/-- The germ point lies in the room of a compatible certificate. -/
private theorem sbb_mem_room {C : StableCertificate K S} {A : PrimitiveFlagMap (.stable S C) D}
    (hC : B.Compatible C) :
    ((0 : Fin (m + 3) → ℂ), complexify b) ∈ stableRoom (B := B) (stableChartData A) := by
  have hbox := germ_mem_stableBoxRoom (B := B) (C := C) (A := A) hC (stableChartData A)
  have hmargin : 0 ≤ stableBoxMargin B A := by
    unfold stableBoxMargin
    exact le_max_left _ _
  refine ⟨hbox.1, ?_, ?_⟩
  · exact stableBoundedBox_mono (by linarith [B.input_positive, hmargin])
      (by linarith [B.parameter_positive, hmargin]) hbox.2
  · simp [stableTheta]

/-- The germ point lies in the wide room of a compatible certificate. -/
private theorem sbb_mem_wideRoom {C : StableCertificate K S} {A : PrimitiveFlagMap (.stable S C) D}
    (hC : B.Compatible C) :
    ((0 : Fin (m + 3) → ℂ), complexify b) ∈ stableWideRoom (B := B) (stableChartData A) := by
  have hbox := germ_mem_stableBoxRoom (B := B) (C := C) (A := A) hC (stableChartData A)
  have hmargin : 0 ≤ stableBoxMargin B A := by
    unfold stableBoxMargin
    exact le_max_left _ _
  refine ⟨hbox.1, ?_, ?_⟩
  · exact stableBoundedBox_mono (by linarith [B.input_positive, hmargin])
      (by linarith [B.parameter_positive, hmargin]) hbox.2
  · simp [stableTheta]

/-- On the wide room the clock correction is bounded away from `-1`. -/
private theorem sbb_unit_ne {C : StableCertificate K S} {A : PrimitiveFlagMap (.stable S C) D}
    {E : FlagChartExtension D} (Y : StableChartData A E)
    {y : (Fin (m + 3) → ℂ) × ComplexSpace n} (hy : y ∈ stableWideRoom (B := B) Y) :
    1 + stableTheta Y y ≠ 0 := by
  intro h
  have h1 : stableTheta Y y = -1 := by linear_combination h
  have h2 := hy.2.2
  rw [h1, norm_neg, norm_one] at h2
  norm_num at h2

/-- The monomial `ζ^p Q^q y^r` as a function of the small arguments and the ordinary inputs is
analytic on the wide room. -/
private theorem sbb_monomial_analytic {C : StableCertificate K S} {A : PrimitiveFlagMap (.stable S C) D}
    {E : FlagChartExtension D} (Y : StableChartData A E) (p q r : ℕ) :
    AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (y.1 0) ^ p * ((stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta Y y)) ^ q *
        (y.1 2 * (1 + stableTheta Y y)⁻¹) ^ r) (stableWideRoom (B := B) Y) := by
  intro y hy
  have htheta := sbb_theta_analyticAt Y y hy.1
  have hsmall : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1) y :=
    analyticAt_fst
  have hcoord : ∀ i : Fin (m + 3), AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 i) y :=
    fun i => (analyticAt_pi_iff.mp hsmall) i
  have hunit : AnalyticAt ℂ (fun z => 1 + stableTheta Y z) y := analyticAt_const.add htheta
  have hinv : AnalyticAt ℂ (fun z => (1 + stableTheta Y z)⁻¹) y :=
    hunit.inv (sbb_unit_ne Y hy)
  exact (((hcoord 0).pow p).mul
    (((analyticAt_const.mul (hcoord 1)).mul hunit).pow q)).mul (((hcoord 2).mul hinv).pow r)

/-- The remaining factor of the monomial after the inverse-clock power is split off is analytic. -/
private theorem sbb_lateFactor_analytic {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}
    (Y : StableChartData A E) (p q r : ℕ) :
    AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (y.1 0) ^ p * ((stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta Y y)) ^ q *
        ((1 + stableTheta Y y)⁻¹) ^ r) (stableWideRoom (B := B) Y) := by
  intro y hy
  have htheta := sbb_theta_analyticAt Y y hy.1
  have hsmall : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1) y :=
    analyticAt_fst
  have hcoord : ∀ i : Fin (m + 3), AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 i) y :=
    fun i => (analyticAt_pi_iff.mp hsmall) i
  have hunit : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      1 + stableTheta Y z) y := analyticAt_const.add htheta
  have hinv : AnalyticAt ℂ (fun z => (1 + stableTheta Y z)⁻¹) y :=
    hunit.inv (sbb_unit_ne Y hy)
  exact (((hcoord 0).pow p).mul
    (((analyticAt_const.mul (hcoord 1)).mul hunit).pow q)).mul (hinv.pow r)

open Classical in
/-- The coefficients of the flag evaluation of the stable presentation are the germs of the
terminal extraction, with the small arguments indexed by `Fin (m + 3)`. -/
private theorem sbb_eval_coeff {C : StableCertificate K S} (X : StableChargeDescription Φ)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D)
    {f : (Fin (m + 3) → ℂ) × ComplexSpace n → ℂ}
    (hf : (stablePresentation X C word (stableChartData A) 0 0).SmallAnalytic f)
    (hb : complexify b ∈ (stablePresentation X C word (stableChartData A) 0 0).ordinaryDomain)
    (ν : Space m) :
    ((stablePresentation X C word (stableChartData A) 0 0).flagEvaluation f).coeff
        (exponentOfCoordinates m ν) =
      ordinaryGermAt b (fun t => ∑ᶠ β : Fin (stablePresentation X C word (stableChartData A) 0 0).count → ℕ,
        if (stablePresentation X C word (stableChartData A) 0 0).Matches m le_rfl ν β then
          smallTaylorCoeff f (0, complexify t) β *
            ∏ s, (stablePresentation X C word (stableChartData A) 0 0).factor s (complexify t) ^ β s
        else 0) :=
  FlagPresentation.flagEvaluation_coeff _ hf hb ν

/-- Terms of charge different from the floor charge of the exponent have zero coefficient. -/
private theorem sbb_term_zero_of_charge (X : StableChargeDescription Φ) {C : StableCertificate K S}
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) (ν : Space m) (p q r : ℕ)
    (hne : p + q ≠ stableCharge A ν) :
    (formalDecay D (A.clockExpression 0) ^ p *
        (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ q *
          Ring.inverse (formalClock D (A.clockExpression 0)) ^ r).coeff (exponentOfCoordinates m ν) = 0 := by
  have hA : stableLeadCoeff A ≠ 0 := (stableLeadCoeff_pos A).ne'
  have hν : (ν (stableLeadNode A) : ℝ) ≠
      stableLeadCoeff A * ((p + q : ℕ) : ℝ) := by
    intro heq
    apply hne
    unfold stableCharge
    rw [dif_pos (stableLeadNode A).isLt]
    have hx : (ν (stableLeadNode A) : ℝ) / stableLeadCoeff A = (p + q : ℕ) := by
      rw [heq]
      push_cast
      field_simp [hA]
    rw [hx, Nat.floor_natCast]
  exact sba_stableChargeZero X C word A ν p q r hν

/-- Terms of inverse-clock degree above the matching bound have zero coefficient. -/
private theorem sbb_count_neZero {C : StableCertificate K S} (X : StableChargeDescription Φ)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) :
    NeZero (stablePresentation X C word (stableChartData A) 0 0).count :=
  ⟨by
    show (stablePresentation X C word (stableChartData A) 0 0).count ≠ 0
    rw [show (stablePresentation X C word (stableChartData A) 0 0).count = m + 3 from rfl]
    omega⟩

attribute [local instance] sbb_count_neZero

private theorem sbb_term_zero_of_degree (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D)
    (ν : Space m) (p q r Nb : ℕ)
    (hN : ∀ β : Fin (stablePresentation X C word (stableChartData A) 0 0).count → ℕ,
      (stablePresentation X C word (stableChartData A) 0 0).Matches m le_rfl ν β → β 2 ≤ Nb)
    (hr : Nb < r) :
    (formalDecay D (A.clockExpression 0) ^ p *
        (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ q *
          Ring.inverse (formalClock D (A.clockExpression 0)) ^ r).coeff (exponentOfCoordinates m ν) = 0 := by
  classical
  obtain ⟨h1, h2, h3, -, -⟩ := sba_stable_flagEvaluation X C hC word (A := A)
  have hcb : complexify b ∈ (stablePresentation X C word (stableChartData A) 0 0).ordinaryDomain :=
    germ_mem_stableChartData_ordinaryDomain (stableChartData A)
  have hmem := sbb_mem_wideRoom (B := B) (C := C) (A := A) hC
  have hSopen := isOpen_stableWideRoom (B := B) (A := A) (stableChartData A)
  have hSA : ∀ f : (Fin (m + 3) → ℂ) × ComplexSpace n → ℂ,
      AnalyticOnNhd ℂ f (stableWideRoom (B := B) (stableChartData A)) →
      (stablePresentation X C word (stableChartData A) 0 0).SmallAnalytic f :=
    fun f hf => sbb_smallAnalytic_of_open _ hSopen hmem hf
  have hcoord : ∀ i : Fin (m + 3),
      AnalyticOnNhd ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 i)
        (stableWideRoom (B := B) (stableChartData A)) := by
    intro i y _
    exact (analyticAt_pi_iff.mp analyticAt_fst) i
  have hunit : AnalyticOnNhd ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      1 + stableTheta (stableChartData A) z) (stableWideRoom (B := B) (stableChartData A)) := by
    intro y hy
    exact analyticAt_const.add (sbb_theta_analyticAt _ y hy.1)
  have hA0 := hcoord 0
  have hA1 : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta (stableChartData A) y))
      (stableWideRoom (B := B) (stableChartData A)) :=
    (analyticOnNhd_const.mul (hcoord 1)).mul hunit
  have hA2 : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      y.1 2 * (1 + stableTheta (stableChartData A) y)⁻¹)
      (stableWideRoom (B := B) (stableChartData A)) :=
    (hcoord 2).mul (hunit.inv fun y hy => sbb_unit_ne _ hy)
  have hG01 : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (y.1 0) ^ p * ((stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta (stableChartData A) y)) ^ q)
      (stableWideRoom (B := B) (stableChartData A)) :=
    (hA0.pow p).mul (hA1.pow q)
  have hGA : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (y.1 0) ^ p * ((stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta (stableChartData A) y)) ^ q *
        ((1 + stableTheta (stableChartData A) y)⁻¹) ^ r)
      (stableWideRoom (B := B) (stableChartData A)) :=
    hG01.mul ((hunit.inv fun y hy => sbb_unit_ne _ hy).pow r)
  have hFA3 : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (y.1 0) ^ p * ((stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta (stableChartData A) y)) ^ q *
        (y.1 2 * (1 + stableTheta (stableChartData A) y)⁻¹) ^ r)
      (stableWideRoom (B := B) (stableChartData A)) :=
    hG01.mul (hA2.pow r)
  have hF0 : (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 0 ^ p) =
      formalDecay D (A.clockExpression 0) ^ p := by
    have h := sbb_pow_eval (stablePresentation X C word (stableChartData A) 0 0)
      (stableWideRoom (B := B) (stableChartData A)) hSopen hmem
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 0) hA0 p
    rw [h1] at h
    exact h
  have hF1 : (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        ((stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta (stableChartData A) y)) ^ q) =
      (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ q := by
    have h := sbb_pow_eval (stablePresentation X C word (stableChartData A) 0 0)
      (stableWideRoom (B := B) (stableChartData A)) hSopen hmem
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        (stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta (stableChartData A) y)) hA1 q
    rw [h2] at h
    exact h
  have hF2 : (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        (y.1 2 * (1 + stableTheta (stableChartData A) y)⁻¹) ^ r) =
      Ring.inverse (formalClock D (A.clockExpression 0)) ^ r := by
    have h := sbb_pow_eval (stablePresentation X C word (stableChartData A) 0 0)
      (stableWideRoom (B := B) (stableChartData A)) hSopen hmem
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        y.1 2 * (1 + stableTheta (stableChartData A) y)⁻¹) hA2 r
    rw [h3] at h
    exact h
  have hm1 : (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        y.1 0 ^ p * ((stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta (stableChartData A) y)) ^ q) =
      formalDecay D (A.clockExpression 0) ^ p *
        (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ q := by
    have := (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation_mul
      (f := fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 0 ^ p)
      (g := fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        ((stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta (stableChartData A) y)) ^ q)
      (hSA _ (hA0.pow p)) (hSA _ (hA1.pow q))
    rw [hF0, hF1] at this
    exact this
  have hflag : (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        (y.1 0 ^ p * ((stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta (stableChartData A) y)) ^ q) *
          (y.1 2 * (1 + stableTheta (stableChartData A) y)⁻¹) ^ r) =
      formalDecay D (A.clockExpression 0) ^ p *
        (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ q *
          Ring.inverse (formalClock D (A.clockExpression 0)) ^ r := by
    have := (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation_mul
      (f := fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        y.1 0 ^ p * ((stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta (stableChartData A) y)) ^ q)
      (g := fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        (y.1 2 * (1 + stableTheta (stableChartData A) y)⁻¹) ^ r)
      (hSA _ hG01) (hSA _ (hA2.pow r))
    rw [hm1, hF2] at this
    exact this
  have hFeq : (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (y.1 0 ^ p * ((stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta (stableChartData A) y)) ^ q) *
        (y.1 2 * (1 + stableTheta (stableChartData A) y)⁻¹) ^ r) =
      fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => (y.1 2) ^ r *
        ((y.1 0 ^ p * ((stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta (stableChartData A) y)) ^ q) *
          ((1 + stableTheta (stableChartData A) y)⁻¹) ^ r) := by
    funext y
    rw [mul_pow]
    ring
  have hcont : Continuous (fun t : Space n => ((0 : Fin (m + 3) → ℂ), complexify t)) :=
    continuous_const.prodMk (continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j))
  have hev : ∀ᶠ t in nhds b, ((0 : Fin (m + 3) → ℂ), complexify t) ∈
      stableWideRoom (B := B) (stableChartData A) :=
    hcont.continuousAt.preimage_mem_nhds (hSopen.mem_nhds hmem)
  rw [← hflag, sbb_eval_coeff X word A (hSA _ hFA3) hcb ν]
  rw [← sbb_germ_zero]
  apply sbb_germ_congr
  filter_upwards [hev] with t ht
  apply finsum_eq_zero_of_forall_eq_zero
  intro β
  by_cases hβ : (stablePresentation X C word (stableChartData A) 0 0).Matches m le_rfl ν β
  · have hz : smallTaylorCoeff (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        (y.1 0 ^ p * ((stableLeadCoeff A : ℂ) * y.1 1 * (1 + stableTheta (stableChartData A) y)) ^ q) *
          (y.1 2 * (1 + stableTheta (stableChartData A) y)⁻¹) ^ r) (0, complexify t) β = 0 := by
      rw [hFeq]
      exact sbb_smallTaylor_pow_zero (2 : Fin (m + 3)) r _ (hGA _ ht) β
        (lt_of_le_of_lt (hN β hβ) hr)
    rw [if_pos hβ, hz, zero_mul]
  · rw [if_neg hβ]

/-! ### Analyticity of the derived coefficient functions -/

private theorem sbb_chargeDerivative_analyticOnNhd
    {c : ℕ → ℕ → StableBoundedPoint S → ℂ} {U : Set (StableBoundedPoint S)}
    (hU : IsOpen U) (hc : ∀ k j, AnalyticOnNhd ℂ (c k j) U)
    (v : StableArguments S.ordinaryDimension) (k j : ℕ) :
    AnalyticOnNhd ℂ (stableChargeDerivative v c k j) U := by
  let dir : StableBoundedPoint S := stableBoundedDirection v
  have hderiv : AnalyticOnNhd ℂ (fun w => fderiv ℂ (c k j) w dir) U :=
    (ContinuousLinearMap.apply ℂ ℂ dir).comp_analyticOnNhd ((hc k j).fderiv_of_isOpen hU)
  change AnalyticOnNhd ℂ (fun w => (v.1 : ℂ) * (-(k : ℂ) * c k j w +
      (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) w)) +
      fderiv ℂ (c k j) w dir) U
  refine (analyticOnNhd_const.mul ?_).add hderiv
  by_cases hj : j = 0
  · subst hj
    refine AnalyticOnNhd.congr hU
      (analyticOnNhd_const (v := -(k : ℂ)).mul (hc k 0)) ?_
    intro w _
    simp
  · simp only [ite_eq_right hj]
    exact (analyticOnNhd_const.mul (hc k j)).add
      (analyticOnNhd_const.mul (hc k (j - 1)))

private theorem sbb_jetCoefficient_analyticOnNhd {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (word : List (Fin a)) :
    ∀ i j, AnalyticOnNhd ℂ (stableJetCoefficient C word X.coefficient i j)
      (stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) := by
  let U := stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)
  have hU : IsOpen U := isOpen_stableBoundedBox S _ _
  induction word with
  | nil =>
      intro i j
      exact X.analytic i j
  | cons r rest ih =>
      intro i j
      exact sbb_chargeDerivative_analyticOnNhd hU ih (C.layout (Pi.single r 1)) i j

private theorem sbb_analyticAt_stableBoundedPointAt {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}
    (Y : StableChartData A E) (w : ComplexSpace n) (hw : w ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z => stableBoundedPointAt Y z) w := by
  change w ∈ (E.domain ∩ Y.clock.domain) ∩ ⋂ j, (Y.bounded j).domain at hw
  have hboundedValues : AnalyticAt ℂ
      (fun z : ComplexSpace n => fun j : Fin a => (Y.bounded j).value z) w := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hj : w ∈ (Y.bounded j).domain := Set.mem_iInter.mp hw.2 j
    exact (Y.bounded j).analytic _ hj
  let layoutCLM : ComplexSpace a →L[ℂ] ℂ × StableBoundedPoint S :=
    LinearMap.toContinuousLinearMap
      { toFun := stableComplexLayout C
        map_add' := by
          intro x z
          simp [stableComplexLayout, Finset.sum_add_distrib, add_smul]
        map_smul' := by
          intro c x
          simp [stableComplexLayout, Finset.smul_sum, smul_smul] }
  have hlayout : AnalyticAt ℂ
      (fun z : ComplexSpace n =>
        stableComplexLayout C (fun j => (Y.bounded j).value z)) w :=
    layoutCLM.analyticAt _ |>.comp hboundedValues
  have hpart : AnalyticAt ℂ
      (fun z : ComplexSpace n =>
        (stableComplexLayout C (fun j => (Y.bounded j).value z)).2) w :=
    analyticAt_snd.comp hlayout
  change AnalyticAt ℂ (fun z =>
    (stableComplexLayout C (fun j => (Y.bounded j).value z)).2) w
  exact hpart

/-- The derived coefficient of one triple index is analytic on the wide room. -/
private theorem sbb_coeff_analyticOnNhd {C : StableCertificate K S}
    (X : StableChargeDescription Φ) (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D}
    (κ ℓ d : ℕ) :
    AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      stableTripleJetCoefficient C word X.coefficient κ ℓ d
        (stableBoundedPointAt (stableChartData A) y.2))
      (stableWideRoom (B := B) (stableChartData A)) := by
  intro y hy
  by_cases hℓ : ℓ = 0
  · have hfun : (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        stableTripleJetCoefficient C word X.coefficient κ ℓ d
          (stableBoundedPointAt (stableChartData A) z.2)) =
        fun z => stableJetCoefficient C word X.coefficient κ d
          (stableBoundedPointAt (stableChartData A) z.2) := by
      funext z
      simp [stableTripleJetCoefficient, hℓ]
    rw [hfun]
    exact ((sbb_jetCoefficient_analyticOnNhd (B := B) X word κ d
        (stableBoundedPointAt (stableChartData A) y.2) hy.2.1).comp
      (sbb_analyticAt_stableBoundedPointAt (stableChartData A) y.2 hy.1)).comp analyticAt_snd
  · have hfun : (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        stableTripleJetCoefficient C word X.coefficient κ ℓ d
          (stableBoundedPointAt (stableChartData A) z.2)) = fun _ => 0 := by
      funext z
      simp [stableTripleJetCoefficient, hℓ]
    rw [hfun]
    exact analyticAt_const

/-- Multiplying a formal array by a constant array multiplies every coefficient by the germ. -/
private theorem sbb_coeff_const_mul (g : Space n → ℂ) (Z : FlagArray m n b) (ν : Retest.FlagExponent m) :
    (flagConstant (b := b) m g * Z).coeff ν = ordinaryGermAt b g * Z.coeff ν := by
  rw [flagConstant, ← Retest.CoefficientArray.single_zero_exponent
    (R := ComplexOrdinaryGerm b) (ordinaryGermAt b g)]
  rw [Retest.CoefficientArray.coeff_single_mul, sub_zero]

/-! ### Finite sums of flag evaluations -/

private theorem sbb_analyticOnNhd_sum {ι : Type*} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (s : Finset ι) (g : ι → V → ℂ) (Ω : Set V)
    (h : ∀ i ∈ s, AnalyticOnNhd ℂ (g i) Ω) :
    AnalyticOnNhd ℂ (fun y => ∑ i ∈ s, g i y) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : V => (0 : ℂ)) Ω)
  | insert a s ha ih =>
    have h1 : AnalyticOnNhd ℂ (g a) Ω := h a (Finset.mem_insert_self _ _)
    have h2 : AnalyticOnNhd ℂ (fun y => ∑ i ∈ s, g i y) Ω :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 : AnalyticOnNhd ℂ (fun y => g a y + ∑ i ∈ s, g i y) Ω := h1.add h2
    simpa only [Finset.sum_insert ha] using h3

private theorem sbb_flagEvaluation_zero {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (P : FlagPresentation E) : P.flagEvaluation (fun _ => (0 : ℂ)) = 0 := by
  have h := P.flagEvaluation_ordinary (V := Set.univ) (h := fun _ : ComplexSpace n => (0 : ℂ))
    isOpen_univ (Set.mem_univ _) analyticOnNhd_const
  have hc : flagConstant (b := b) m (fun _ : Space n => (0 : ℂ)) = 0 := by
    unfold flagConstant
    rw [sbb_germ_zero, map_zero]
  simpa [hc] using h

private theorem sbb_eval_sum {ι : Type*} {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (P : FlagPresentation E) (Ω : Set ((Fin P.count → ℂ) × ComplexSpace n)) (hΩ : IsOpen Ω)
    (h0 : ((0 : Fin P.count → ℂ), complexify b) ∈ Ω) (s : Finset ι)
    (g : ι → (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    (hg : ∀ i ∈ s, AnalyticOnNhd ℂ (g i) Ω) :
    P.flagEvaluation (fun y => ∑ i ∈ s, g i y) = ∑ i ∈ s, P.flagEvaluation (g i) := by
  classical
  have hSA : ∀ f : (Fin P.count → ℂ) × ComplexSpace n → ℂ, AnalyticOnNhd ℂ f Ω →
      P.SmallAnalytic f := fun f hf => sbb_smallAnalytic_of_open P hΩ h0 hf
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact sbb_flagEvaluation_zero P
  | insert a s ha ih =>
    have h1 : AnalyticOnNhd ℂ (g a) Ω := hg a (Finset.mem_insert_self _ _)
    have h2 : ∀ i ∈ s, AnalyticOnNhd ℂ (g i) Ω := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have h2' : AnalyticOnNhd ℂ (fun y => ∑ i ∈ s, g i y) Ω := sbb_analyticOnNhd_sum s g Ω h2
    have hsplit : (fun y => ∑ i ∈ insert a s, g i y) =
        fun y => g a y + ∑ i ∈ s, g i y := by
      funext y
      rw [Finset.sum_insert ha]
    rw [hsplit, P.flagEvaluation_add (hSA _ h1) (hSA _ h2'), ih h2, Finset.sum_insert ha]

/-! ### Reduction of the triple series to a finite double sum -/

/-- The triple series of the extracted array reduces to the finite sum over charge and
inverse-clock degree: the charge filter and the inverse-clock degree filter leave only
`p₁ + p₂ = κ` and `p₃ ≤ N`; reindexing `p = (κ - ℓ, ℓ, d)` gives a finite double sum. -/
private theorem sbb_finsum_reduce (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D)
    (ν : Space m) (Nb : ℕ)
    (hN : ∀ β : Fin (stablePresentation X C word (stableChartData A) 0 0).count → ℕ,
      (stablePresentation X C word (stableChartData A) 0 0).Matches m le_rfl ν β → β 2 ≤ Nb) :
    (∑ᶠ p : ℕ × ℕ × ℕ,
        (if p.2.1 = 0 then
          ordinaryGermAt b (fun t => stableJetCoefficient C word X.coefficient p.1 p.2.2
            (stableBoundedArguments C (A.boundedArguments t))) else 0) *
          (formalDecay D (A.clockExpression 0) ^ p.1 *
            (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ p.2.1 *
              Ring.inverse (formalClock D (A.clockExpression 0)) ^ p.2.2).coeff
            (exponentOfCoordinates m ν)) =
      ∑ ℓ ∈ Finset.range (stableCharge A ν + 1), ∑ dd ∈ Finset.range (Nb + 1),
        (if ℓ = 0 then
          ordinaryGermAt b (fun t => stableJetCoefficient C word X.coefficient
            (stableCharge A ν - ℓ) dd
            (stableBoundedArguments C (A.boundedArguments t))) else 0) *
          (formalDecay D (A.clockExpression 0) ^ (stableCharge A ν - ℓ) *
            (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ ℓ *
              Ring.inverse (formalClock D (A.clockExpression 0)) ^ dd).coeff
            (exponentOfCoordinates m ν) := by
  classical
  set κ := stableCharge A ν with hκ
  set T : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range (κ + 1) ×ˢ Finset.range (Nb + 1)).image
      (fun q : ℕ × ℕ => (κ - q.1, q.1, q.2)) with hT
  have hsupp : Function.support (fun p : ℕ × ℕ × ℕ =>
      (if p.2.1 = 0 then
        ordinaryGermAt b (fun t => stableJetCoefficient C word X.coefficient p.1 p.2.2
          (stableBoundedArguments C (A.boundedArguments t))) else 0) *
        (formalDecay D (A.clockExpression 0) ^ p.1 *
          (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ p.2.1 *
            Ring.inverse (formalClock D (A.clockExpression 0)) ^ p.2.2).coeff
          (exponentOfCoordinates m ν)) ⊆ (T : Set (ℕ × ℕ × ℕ)) := by
    intro p hp
    by_contra hmem
    apply hp
    simp only []
    -- p is not of the form (κ - ℓ, ℓ, d) with ℓ ≤ κ, d ≤ Nb
    have hout : ∀ (ℓ : ℕ), ℓ ≤ κ → ∀ dd : ℕ, dd ≤ Nb → (κ - ℓ, ℓ, dd) ≠ p := by
      intro ℓ hℓ dd hd hEq
      exact hmem (hT ▸ Finset.mem_image.mpr
        ⟨(ℓ, dd), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ),
          Finset.mem_range.mpr (Nat.lt_succ_of_le hd)⟩, hEq⟩)
    rcases p with ⟨p1, p2, p3⟩
    by_cases h1 : p2 ≤ κ
    · by_cases h2 : p3 ≤ Nb
      · have hne : p1 ≠ κ - p2 := by
          intro hEq
          exact hout p2 h1 p3 h2 (by rw [hEq])
        have hcharge : p1 + p2 ≠ κ := by omega
        rw [sbb_term_zero_of_charge X word A ν p1 p2 p3 (by simpa [hκ] using hcharge), mul_zero]
      · have hdeg : Nb < p3 := Nat.lt_of_not_le h2
        rw [sbb_term_zero_of_degree X C hC word A ν p1 p2 p3 Nb hN hdeg, mul_zero]
    · have hcharge : p1 + p2 ≠ κ := by omega
      rw [sbb_term_zero_of_charge X word A ν p1 p2 p3 (by simpa [hκ] using hcharge), mul_zero]
  rw [finsum_eq_finsetSum_of_support_subset _ hsupp]
  have hinj : ∀ a ∈ Finset.range (κ + 1) ×ˢ Finset.range (Nb + 1),
      ∀ b ∈ Finset.range (κ + 1) ×ˢ Finset.range (Nb + 1),
      (κ - a.1, a.1, a.2) = (κ - b.1, b.1, b.2) → a = b := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext hab.2.1 hab.2.2
  rw [hT, Finset.sum_image hinj, Finset.sum_product]

/-! ### The slice: one inverse-clock degree expands as its terminal extraction -/

open Classical in
/-- The formal coefficient of the charge-`κ`, inverse-degree-`d` part of the derived description at
one exponent tuple is the germ of the terminal extraction of that degree. -/
private theorem sbb_slice (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D)
    (ν : Space m) (κ d : ℕ) :
    (∑ ℓ ∈ Finset.range (κ + 1),
        ordinaryGermAt b (fun t => stableTripleJetCoefficient C word X.coefficient κ ℓ d
          (stableBoundedArguments C (A.boundedArguments t))) *
          (formalDecay D (A.clockExpression 0) ^ (κ - ℓ) *
            (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ ℓ *
              Ring.inverse (formalClock D (A.clockExpression 0)) ^ d).coeff
            (exponentOfCoordinates m ν)) =
      ordinaryGermAt b (fun t =>
        ∑ᶠ β : Fin (stablePresentation X C word (stableChartData A) 0 0).count → ℕ,
        if (stablePresentation X C word (stableChartData A) 0 0).Matches m le_rfl ν β then
          smallTaylorCoeff (stableValue X C word (stableChartData A) κ d) (0, complexify t) β *
            ∏ s, (stablePresentation X C word (stableChartData A) 0 0).factor s (complexify t) ^ β s
        else 0) := by
  classical
  letI : NeZero (stablePresentation X C word (stableChartData A) 0 0).count :=
    sbb_count_neZero X word A
  set Ω : Set ((Fin (m + 3) → ℂ) × ComplexSpace n) :=
    stableWideRoom (B := B) (stableChartData A) with hΩdef
  have hmem : ((0 : Fin (m + 3) → ℂ), complexify b) ∈ Ω := by
    simpa [Ω] using sbb_mem_wideRoom (B := B) (C := C) (A := A) hC
  have hSopen : IsOpen Ω := isOpen_stableWideRoom (B := B) (A := A) (stableChartData A)
  have hcb : complexify b ∈ (stablePresentation X C word (stableChartData A) 0 0).ordinaryDomain :=
    germ_mem_stableChartData_ordinaryDomain (stableChartData A)
  obtain ⟨hE1, hE2, hE3, hE4, -⟩ :=
    sba_stable_flagEvaluation X C hC word (A := A)
  have hE1' : (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
      (fun y => y.1 0) = formalDecay D (A.clockExpression 0) := hE1
  have hE3' : (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
      (fun y => y.1 2 * (1 + stableTheta (stableChartData A) y)⁻¹) =
      Ring.inverse (formalClock D (A.clockExpression 0)) := hE3
  have hE4' : ∀ (a₀ ℓ dd : ℕ),
      (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
        (fun y => stableTripleJetCoefficient C word X.coefficient a₀ ℓ dd
          (stableBoundedPointAt (stableChartData A) y.2)) =
      flagConstant (b := b) m (fun t => stableTripleJetCoefficient C word X.coefficient a₀ ℓ dd
          (stableBoundedArguments C (A.boundedArguments t))) :=
    fun a₀ ℓ dd => hE4 a₀ ℓ dd
  have hSA : ∀ f : (Fin (m + 3) → ℂ) × ComplexSpace n → ℂ, AnalyticOnNhd ℂ f Ω →
      (stablePresentation X C word (stableChartData A) 0 0).SmallAnalytic f :=
    fun f hf => sbb_smallAnalytic_of_open _ hSopen hmem hf
  have hcoord : ∀ i : Fin (m + 3), AnalyticOnNhd ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 i) Ω := by
    intro i y _
    exact (analyticAt_pi_iff.mp analyticAt_fst) i
  have hunit : AnalyticOnNhd ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      1 + stableTheta (stableChartData A) z) Ω := by
    intro y hy
    exact analyticAt_const.add (sbb_theta_analyticAt _ y hy.1)
  have hinv : AnalyticOnNhd ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (1 + stableTheta (stableChartData A) z)⁻¹) Ω :=
    hunit.inv fun y hy => sbb_unit_ne _ hy
  have hc0 : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      stableTripleJetCoefficient C word X.coefficient κ 0 d
        (stableBoundedPointAt (stableChartData A) y.2)) Ω :=
    sbb_coeff_analyticOnNhd X word κ 0 d
  have hy2 : AnalyticOnNhd ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      z.1 2 * (1 + stableTheta (stableChartData A) z)⁻¹) Ω := (hcoord 2).mul hinv
  have hc0' : AnalyticOnNhd ℂ (fun y => stableTripleJetCoefficient C word X.coefficient κ 0 d
      (stableBoundedPointAt (stableChartData A) y.2)) Ω := hc0
  have hcoord0' : AnalyticOnNhd ℂ (fun y => y.1 0) Ω := hcoord 0
  have hy2' : AnalyticOnNhd ℂ (fun y => y.1 2 * (1 + stableTheta (stableChartData A) y)⁻¹) Ω := hy2
  have hpowζ : (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
      (fun y => y.1 0 ^ κ) = formalDecay D (A.clockExpression 0) ^ κ := by
    have h := sbb_pow_eval (stablePresentation X C word (stableChartData A) 0 0) Ω hSopen hmem
      (fun y => y.1 0) hcoord0' κ
    rw [hE1'] at h
    exact h
  have hpowy : (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
      (fun y => (y.1 2 * (1 + stableTheta (stableChartData A) y)⁻¹) ^ d) =
      Ring.inverse (formalClock D (A.clockExpression 0)) ^ d := by
    have h := sbb_pow_eval (stablePresentation X C word (stableChartData A) 0 0) Ω hSopen hmem
      (fun y => y.1 2 * (1 + stableTheta (stableChartData A) y)⁻¹) hy2' d
    rw [hE3'] at h
    exact h
  have hmul1 : (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
      (fun y => stableTripleJetCoefficient C word X.coefficient κ 0 d
          (stableBoundedPointAt (stableChartData A) y.2) * y.1 0 ^ κ) =
      flagConstant (b := b) m (fun t => stableTripleJetCoefficient C word X.coefficient κ 0 d
          (stableBoundedArguments C (A.boundedArguments t))) * formalDecay D (A.clockExpression 0) ^ κ := by
    have h := (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation_mul
      (f := fun y => stableTripleJetCoefficient C word X.coefficient κ 0 d
          (stableBoundedPointAt (stableChartData A) y.2))
      (g := fun y => y.1 0 ^ κ)
      (hSA _ hc0') (hSA _ (hcoord0'.pow κ))
    rw [hE4' κ 0 d, hpowζ] at h
    exact h
  have hmul2 : (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
      (fun y => (stableTripleJetCoefficient C word X.coefficient κ 0 d
            (stableBoundedPointAt (stableChartData A) y.2) * y.1 0 ^ κ) *
          (y.1 2 * (1 + stableTheta (stableChartData A) y)⁻¹) ^ d) =
      flagConstant (b := b) m (fun t => stableTripleJetCoefficient C word X.coefficient κ 0 d
          (stableBoundedArguments C (A.boundedArguments t))) *
        (formalDecay D (A.clockExpression 0) ^ κ *
          Ring.inverse (formalClock D (A.clockExpression 0)) ^ d) := by
    have h := (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation_mul
      (f := fun y => stableTripleJetCoefficient C word X.coefficient κ 0 d
            (stableBoundedPointAt (stableChartData A) y.2) * y.1 0 ^ κ)
      (g := fun y => (y.1 2 * (1 + stableTheta (stableChartData A) y)⁻¹) ^ d)
      (hSA _ (hc0'.mul (hcoord0'.pow κ))) (hSA _ (hy2'.pow d))
    rw [hmul1, hpowy] at h
    rw [mul_assoc] at h
    exact h
  have hV : stableValue X C word (stableChartData A) κ d =
      fun y => (stableTripleJetCoefficient C word X.coefficient κ 0 d
            (stableBoundedPointAt (stableChartData A) y.2) * y.1 0 ^ κ) *
          (y.1 2 * (1 + stableTheta (stableChartData A) y)⁻¹) ^ d := by
    funext y
    unfold stableValue
    refine (Finset.sum_eq_single 0 ?_ ?_).trans ?_
    · intro ℓ _ hℓ
      simp [stableTripleJetCoefficient, hℓ]
    · intro h0
      simp at h0
    · simp
  have hfV : (stablePresentation X C word (stableChartData A) 0 0).SmallAnalytic
      (stableValue X C word (stableChartData A) κ d) :=
    hSA _ (analyticOnNhd_stableValue_wide X C word (stableChartData A) κ d)
  have hA := sbb_eval_coeff X word A hfV hcb ν
  have hcomp : (stablePresentation X C word (stableChartData A) 0 0).flagEvaluation
      (stableValue X C word (stableChartData A) κ d) =
      flagConstant (b := b) m (fun t => stableTripleJetCoefficient C word X.coefficient κ 0 d
          (stableBoundedArguments C (A.boundedArguments t))) *
        (formalDecay D (A.clockExpression 0) ^ κ *
          Ring.inverse (formalClock D (A.clockExpression 0)) ^ d) := by
    rw [hV]
    exact hmul2
  rw [Finset.sum_eq_single 0]
  · rw [show κ - 0 = κ from rfl, pow_zero, mul_one]
    rw [← sbb_coeff_const_mul]
    rw [← hcomp]
    exact hA
  · intro ℓ _ hℓ
    have hzero : (fun t => stableTripleJetCoefficient C word X.coefficient κ ℓ d
        (stableBoundedArguments C (A.boundedArguments t))) = fun _ => 0 := by
      funext t
      simp [stableTripleJetCoefficient, hℓ]
    rw [hzero, sbb_germ_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos κ)) h

/-! ### Vanishing of the terminal extractions above the degree bound -/

/-- The small Taylor coefficient of the collapsed charge value vanishes above the matching degree. -/
private theorem sbb_stableValue_taylor_zero (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D)
    (ν : Space m) (Nb : ℕ)
    (hN : ∀ β : Fin (stablePresentation X C word (stableChartData A) 0 0).count → ℕ,
      (stablePresentation X C word (stableChartData A) 0 0).Matches m le_rfl ν β → β 2 ≤ Nb)
    {dd : ℕ} (hd : Nb < dd) {w : ComplexSpace n}
    (hw : ((0 : Fin (m + 3) → ℂ), w) ∈ stableWideRoom (B := B) (stableChartData A))
    (β : Fin (stablePresentation X C word (stableChartData A) 0 0).count → ℕ)
    (hβ : (stablePresentation X C word (stableChartData A) 0 0).Matches m le_rfl ν β) :
    smallTaylorCoeff (stableValue X C word (stableChartData A) (stableCharge A ν) dd) (0, w) β = 0 := by
  classical
  have hth := sbb_theta_analyticAt (stableChartData A) ((0 : Fin (m + 3) → ℂ), w) hw.1
  have hcoord : ∀ i : Fin (m + 3), AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 i) ((0 : Fin (m + 3) → ℂ), w) := by
    intro i
    exact (analyticAt_pi_iff.mp analyticAt_fst) i
  have hunit : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      1 + stableTheta (stableChartData A) z) ((0 : Fin (m + 3) → ℂ), w) :=
    analyticAt_const.add hth
  have hne : 1 + stableTheta (stableChartData A) ((0 : Fin (m + 3) → ℂ), w) ≠ 0 :=
    sbb_unit_ne _ hw
  have hinv : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (1 + stableTheta (stableChartData A) z)⁻¹) ((0 : Fin (m + 3) → ℂ), w) :=
    hunit.inv hne
  have hcoeffAt : AnalyticAt ℂ
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        stableTripleJetCoefficient C word X.coefficient (stableCharge A ν) 0 dd
          (stableBoundedPointAt (stableChartData A) y.2)) ((0 : Fin (m + 3) → ℂ), w) :=
    sbb_coeff_analyticOnNhd X word (stableCharge A ν) 0 dd _ hw
  have hG : AnalyticAt ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (stableTripleJetCoefficient C word X.coefficient (stableCharge A ν) 0 dd
          (stableBoundedPointAt (stableChartData A) y.2) * y.1 0 ^ (stableCharge A ν)) *
        ((1 + stableTheta (stableChartData A) y)⁻¹) ^ dd) ((0 : Fin (m + 3) → ℂ), w) :=
    ((hcoeffAt.mul ((hcoord 0).pow (stableCharge A ν))).mul (hinv.pow dd))
  have hV : stableValue X C word (stableChartData A) (stableCharge A ν) dd =
      fun y => (stableTripleJetCoefficient C word X.coefficient (stableCharge A ν) 0 dd
            (stableBoundedPointAt (stableChartData A) y.2) * y.1 0 ^ (stableCharge A ν)) *
          (y.1 2 * (1 + stableTheta (stableChartData A) y)⁻¹) ^ dd := by
    funext y
    unfold stableValue
    refine (Finset.sum_eq_single 0 ?_ ?_).trans ?_
    · intro ℓ _ hℓ
      simp [stableTripleJetCoefficient, hℓ]
    · intro h0
      simp at h0
    · simp
  have hFeq : (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (stableTripleJetCoefficient C word X.coefficient (stableCharge A ν) 0 dd
            (stableBoundedPointAt (stableChartData A) y.2) * y.1 0 ^ (stableCharge A ν)) *
          (y.1 2 * (1 + stableTheta (stableChartData A) y)⁻¹) ^ dd) =
      fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => (y.1 2) ^ dd *
        ((stableTripleJetCoefficient C word X.coefficient (stableCharge A ν) 0 dd
            (stableBoundedPointAt (stableChartData A) y.2) * y.1 0 ^ (stableCharge A ν)) *
          ((1 + stableTheta (stableChartData A) y)⁻¹) ^ dd) := by
    funext y
    rw [mul_pow]
    ring
  rw [hV, hFeq]
  exact sbb_smallTaylor_pow_zero (2 : Fin (m + 3)) dd _ hG β (lt_of_le_of_lt (hN β hβ) hd)

/-- Above the matching degree every terminal extraction of the charge part vanishes. -/
private theorem sbb_extract_zero_late (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D)
    (ν : Space m) (Nb : ℕ)
    (hN : ∀ β : Fin (stablePresentation X C word (stableChartData A) 0 0).count → ℕ,
      (stablePresentation X C word (stableChartData A) 0 0).Matches m le_rfl ν β → β 2 ≤ Nb) :
    ∀ᶠ t in nhds b, ∀ dd : ℕ, Nb < dd →
      (stablePresentation X C word (stableChartData A) (stableCharge A ν) dd).extract m le_rfl ν
        (Fin.append (complexify t) 0) = 0 := by
  classical
  have hmem : ((0 : Fin (m + 3) → ℂ), complexify b) ∈ stableWideRoom (B := B) (stableChartData A) :=
    sbb_mem_wideRoom (B := B) (C := C) (A := A) hC
  have hSopen : IsOpen (stableWideRoom (B := B) (stableChartData A)) :=
    isOpen_stableWideRoom (B := B) (A := A) (stableChartData A)
  have hcont : Continuous (fun t : Space n => ((0 : Fin (m + 3) → ℂ), complexify t)) :=
    continuous_const.prodMk (continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j))
  have hev : ∀ᶠ t in nhds b, ((0 : Fin (m + 3) → ℂ), complexify t) ∈
      stableWideRoom (B := B) (stableChartData A) :=
    hcont.continuousAt.preimage_mem_nhds (hSopen.mem_nhds hmem)
  filter_upwards [hev] with t ht dd hd
  have hE : ∀ s : Fin (m + 3), (stablePresentation X C word (stableChartData A)
      (stableCharge A ν) dd).Early m s := fun s => sbb_firstIndex_lt _
        ((stablePresentation X C word (stableChartData A) (stableCharge A ν) dd).exponent_positive s)
  rw [sbb_extract_top _ hE ν (complexify t)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro β
  by_cases hβ : (stablePresentation X C word (stableChartData A) (stableCharge A ν) dd).Matches
      m le_rfl ν β
  · rw [if_pos hβ]
    have hz := sbb_stableValue_taylor_zero X C hC word A ν Nb hN hd ht β hβ
    change smallTaylorCoeff (stableValue X C word (stableChartData A) (stableCharge A ν) dd)
      (0, complexify t) β *
        ∏ s, (stablePresentation X C word (stableChartData A) (stableCharge A ν) dd).factor s
          (complexify t) ^ β s = 0
    rw [hz, zero_mul]
  · rw [if_neg hβ]

private noncomputable def sbb_complexifyCLM (n : ℕ) :
    Space n →L[ℝ] ComplexSpace n where
  toFun := complexify
  map_add' := by intro x y; ext j; simp [complexify]
  map_smul' := by intro c x; ext j; simp [complexify]
  cont := by
    rw [continuous_pi_iff]
    intro j
    exact Complex.continuous_ofReal.comp (continuous_apply j)

private noncomputable def sbb_appendZeroCLM (n k : ℕ) :
    ComplexSpace n →L[ℂ] ComplexSpace (n + k) :=
  ContinuousLinearMap.pi fun j =>
    Fin.addCases (fun i => ContinuousLinearMap.proj (R := ℂ) i) (fun _ => 0) j

private theorem sbb_appendZeroCLM_apply (n k : ℕ) (w : ComplexSpace n) :
    sbb_appendZeroCLM n k w = Fin.append w (0 : ComplexSpace k) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [sbb_appendZeroCLM, ContinuousLinearMap.pi_apply, Fin.append_left]
  · simp [sbb_appendZeroCLM, ContinuousLinearMap.pi_apply, Fin.append_right]

set_option maxHeartbeats 1000000 in
private theorem sbb_terminalExtraction_analyticAt (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (word : List (Fin a))
    (A : PrimitiveFlagMap (.stable S C) D) (ν : Space m) (dd : ℕ) :
    AnalyticAt ℝ
      (fun t => (stablePresentation X C word (stableChartData A)
        (stableCharge A ν) dd).extract m le_rfl ν (Fin.append (complexify t) 0)) b := by
  let Y := stableChartData A
  let P := stableWidePresentation X C word Y (stableCharge A ν) dd
  letI : NeZero P.count := sbb_count_neZero X word A
  let x₀ : ComplexSpace (n + k) := Fin.append (complexify b) 0
  have hOrd : complexOrdinaryPart x₀ ∈ P.ordinaryDomain := by
    have hb : complexify b ∈ Y.ordinaryDomain := germ_mem_stableChartData_ordinaryDomain Y
    have hcp : complexOrdinaryPart x₀ = complexify b := by
      funext j
      simp [x₀, complexOrdinaryPart]
    rw [hcp]
    exact hb
  have hEarly : ∀ s : Fin P.count, P.Early m s := by
    intro s
    exact sbb_firstIndex_lt _ (P.exponent_positive s)
  have hpoint : P.pointAt m x₀ = ((0 : Fin P.count → ℂ), complexify b) := by
    unfold FlagPresentation.pointAt
    refine Prod.ext ?_ ?_
    · funext s
      simp [hEarly s, x₀]
    · funext j
      simp [x₀, complexOrdinaryPart]
  have hroom0 : ((0 : Fin (m + 3) → ℂ), complexify b) ∈ stableWideRoom (B := B) Y :=
    sbb_mem_wideRoom (B := B) (C := C) (A := A) hC
  have hroom : P.pointAt m x₀ ∈ P.room := by
    rw [hpoint]
    change ((0 : Fin (m + 3) → ℂ), complexify b) ∈ stableWideRoom (B := B) Y
    exact hroom0
  have hx : x₀ ∈ P.extractDomain m := ⟨hOrd, hroom⟩
  have hExtract : AnalyticAt ℂ (P.extract m le_rfl ν) x₀ :=
    (P.analyticOnNhd_extract m le_rfl ν) x₀ hx
  have hAppend : AnalyticAt ℂ
      (fun z : ComplexSpace n => Fin.append z (0 : ComplexSpace k)) (complexify b) := by
    have h := (sbb_appendZeroCLM n k).analyticAt (complexify b)
    have hEq : (fun z : ComplexSpace n => sbb_appendZeroCLM n k z) =
        fun z => Fin.append z (0 : ComplexSpace k) := by
      funext z
      exact sbb_appendZeroCLM_apply n k z
    rw [← hEq]
    exact h
  have hComplexify : AnalyticAt ℝ (complexify : Space n → ComplexSpace n) b :=
    (sbb_complexifyCLM n).analyticAt b
  have hMap : AnalyticAt ℝ
      (fun t : Space n => Fin.append (complexify t) (0 : ComplexSpace k)) b :=
    hAppend.restrictScalars.comp hComplexify
  have hFinal : AnalyticAt ℝ
      (fun t : Space n => P.extract m le_rfl ν (Fin.append (complexify t) 0)) b := by
    exact AnalyticAt.comp
      (g := fun z : ComplexSpace (n + k) => P.extract m le_rfl ν z)
      (f := fun t : Space n => Fin.append (complexify t) (0 : ComplexSpace k))
      (x := b) hExtract.restrictScalars hMap
  have hExtractEq : P.extract m le_rfl ν =
      (stablePresentation X C word Y (stableCharge A ν) dd).extract m le_rfl ν := rfl
  simpa [hExtractEq] using hFinal


set_option maxHeartbeats 1000000
/-- The coefficient of the extracted stable array at an exponent tuple is the
germ at the base point of the terminal function on real ordinary points.
Formal side: `tripleSubstitution` of the derived coefficient germs in
`ζ = formalDecay`, `Q = formalClock · ζ`, `y = Ring.inverse formalClock`, where the
formal clock is `A₀ Z_i (1 + Θ)` with `Θ` the formal linear form in the ratio
monomials and `h₀`; analytic side: `stableValue κ d` is
`∑_ℓ c(κ,ℓ,d) ζ^{κ-ℓ} (A₀ (Z_iζ) (1+Θ))^ℓ (h₀ (1+Θ)⁻¹)^d`, whose Taylor coefficients in
the small arguments at zero are the coefficients of the same series with the
monomials `ζ, Z_iζ, h₀, Z_l/Z_i` treated as independent; extraction collects
them by flag exponent with the ordinary factors, exactly as the coefficient of
the formal product collects the factor germs (`formalDecay` carries `e^{-o}`,
`formalScale` the backgrounds).
Source: `07-regular.tex:433–509`. -/
theorem stableExtractedArray_coeff_eq (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) (sign : Bool) (ν : Space m) :
    ((stableExtractedArray X C A word) sign).coeff (exponentOfCoordinates m ν) =
      ordinaryGermAt b (fun t => stableLeafValue X C word A ν (complexify t)) := by
  classical
  obtain ⟨Nb, hN⟩ := sbb_matches_bound
    (stablePresentation X C word (stableChartData A) 0 0) ν
    (2 : Fin (stablePresentation X C word (stableChartData A) 0 0).count)
  let κ := stableCharge A ν
  have hcoeff (ℓ dd : ℕ) :
      (if ℓ = 0 then
        ordinaryGermAt b (fun t => stableJetCoefficient C word X.coefficient
          (stableCharge A ν - ℓ) dd (stableBoundedArguments C (A.boundedArguments t))) else 0) =
        ordinaryGermAt b (fun t => stableTripleJetCoefficient C word X.coefficient
          (stableCharge A ν) ℓ dd (stableBoundedArguments C (A.boundedArguments t))) := by
    by_cases hℓ : ℓ = 0
    · subst ℓ
      simp [stableTripleJetCoefficient]
    · simp [hℓ, stableTripleJetCoefficient, sbb_germ_zero]
  have hfinite :
      (∑ ℓ ∈ Finset.range (stableCharge A ν + 1),
        ∑ dd ∈ Finset.range (Nb + 1),
          (if ℓ = 0 then
            ordinaryGermAt b (fun t => stableJetCoefficient C word X.coefficient
              (stableCharge A ν - ℓ) dd (stableBoundedArguments C (A.boundedArguments t))) else 0) *
            (formalDecay D (A.clockExpression 0) ^ (stableCharge A ν - ℓ) *
              (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ ℓ *
                Ring.inverse (formalClock D (A.clockExpression 0)) ^ dd).coeff
              (exponentOfCoordinates m ν)) =
      ∑ dd ∈ Finset.range (Nb + 1),
        ordinaryGermAt b (fun t =>
          ∑ᶠ β : Fin (stablePresentation X C word (stableChartData A) 0 0).count → ℕ,
            if (stablePresentation X C word (stableChartData A) 0 0).Matches m le_rfl ν β then
              smallTaylorCoeff (stableValue X C word (stableChartData A)
                (stableCharge A ν) dd) (0, complexify t) β *
                ∏ s, (stablePresentation X C word (stableChartData A) 0 0).factor s
                  (complexify t) ^ β s
            else 0) := by
    calc
      (∑ ℓ ∈ Finset.range (stableCharge A ν + 1),
          ∑ dd ∈ Finset.range (Nb + 1),
            (if ℓ = 0 then
              ordinaryGermAt b (fun t => stableJetCoefficient C word X.coefficient
                (stableCharge A ν - ℓ) dd (stableBoundedArguments C (A.boundedArguments t))) else 0) *
              (formalDecay D (A.clockExpression 0) ^ (stableCharge A ν - ℓ) *
                (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ ℓ *
                  Ring.inverse (formalClock D (A.clockExpression 0)) ^ dd).coeff
                (exponentOfCoordinates m ν))
          = ∑ dd ∈ Finset.range (Nb + 1),
              ∑ ℓ ∈ Finset.range (stableCharge A ν + 1),
                (if ℓ = 0 then
                  ordinaryGermAt b (fun t => stableJetCoefficient C word X.coefficient
                    (stableCharge A ν - ℓ) dd (stableBoundedArguments C (A.boundedArguments t))) else 0) *
                  (formalDecay D (A.clockExpression 0) ^ (stableCharge A ν - ℓ) *
                    (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ ℓ *
                      Ring.inverse (formalClock D (A.clockExpression 0)) ^ dd).coeff
                    (exponentOfCoordinates m ν) := Finset.sum_comm
      _ = ∑ dd ∈ Finset.range (Nb + 1),
            ordinaryGermAt b (fun t =>
              ∑ᶠ β : Fin (stablePresentation X C word (stableChartData A) 0 0).count → ℕ,
                if (stablePresentation X C word (stableChartData A) 0 0).Matches m le_rfl ν β then
                  smallTaylorCoeff (stableValue X C word (stableChartData A)
                    (stableCharge A ν) dd) (0, complexify t) β *
                    ∏ s, (stablePresentation X C word (stableChartData A) 0 0).factor s
                      (complexify t) ^ β s
                else 0) := by
          apply Finset.sum_congr rfl
          intro dd hdd
          calc
            (∑ ℓ ∈ Finset.range (stableCharge A ν + 1),
                (if ℓ = 0 then
                  ordinaryGermAt b (fun t => stableJetCoefficient C word X.coefficient
                    (stableCharge A ν - ℓ) dd (stableBoundedArguments C (A.boundedArguments t))) else 0) *
                  (formalDecay D (A.clockExpression 0) ^ (stableCharge A ν - ℓ) *
                    (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ ℓ *
                      Ring.inverse (formalClock D (A.clockExpression 0)) ^ dd).coeff
                    (exponentOfCoordinates m ν))
                = ∑ ℓ ∈ Finset.range (stableCharge A ν + 1),
                    ordinaryGermAt b (fun t => stableTripleJetCoefficient C word X.coefficient
                      (stableCharge A ν) ℓ dd (stableBoundedArguments C (A.boundedArguments t))) *
                    (formalDecay D (A.clockExpression 0) ^ (stableCharge A ν - ℓ) *
                      (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ ℓ *
                        Ring.inverse (formalClock D (A.clockExpression 0)) ^ dd).coeff
                      (exponentOfCoordinates m ν) := by
                  apply Finset.sum_congr rfl
                  intro ℓ hℓ
                  rw [hcoeff ℓ dd]
            _ = ordinaryGermAt b (fun t =>
                  ∑ᶠ β : Fin (stablePresentation X C word (stableChartData A) 0 0).count → ℕ,
                    if (stablePresentation X C word (stableChartData A) 0 0).Matches m le_rfl ν β then
                      smallTaylorCoeff (stableValue X C word (stableChartData A)
                        (stableCharge A ν) dd) (0, complexify t) β *
                        ∏ s, (stablePresentation X C word (stableChartData A) 0 0).factor s
                          (complexify t) ^ β s
                    else 0) := sbb_slice X C hC word A ν (stableCharge A ν) dd
  let extractTerm := fun dd t =>
    (stablePresentation X C word (stableChartData A) (stableCharge A ν) dd).extract m le_rfl ν
      (Fin.append (complexify t) 0)
  have hterm (dd : ℕ) :
      (fun t : Space n =>
        ∑ᶠ β : Fin (stablePresentation X C word (stableChartData A) 0 0).count → ℕ,
          if (stablePresentation X C word (stableChartData A) 0 0).Matches m le_rfl ν β then
            smallTaylorCoeff (stableValue X C word (stableChartData A)
              (stableCharge A ν) dd) (0, complexify t) β *
              ∏ s, (stablePresentation X C word (stableChartData A) 0 0).factor s
                (complexify t) ^ β s
          else 0) = extractTerm dd := by
    funext t
    let P0 := stablePresentation X C word (stableChartData A) 0 0
    let Pdd := stablePresentation X C word (stableChartData A) (stableCharge A ν) dd
    have hEarly : ∀ s : Fin Pdd.count, Pdd.Early m s := by
      intro s
      exact sbb_firstIndex_lt _ (Pdd.exponent_positive s)
    have hMatches (β : Fin (m + 3) → ℕ) :
        Pdd.Matches m le_rfl ν β = P0.Matches m le_rfl ν β := by
      rfl
    change (∑ᶠ β : Fin (m + 3) → ℕ,
        if P0.Matches m le_rfl ν β then
          smallTaylorCoeff Pdd.value (0, complexify t) β *
            ∏ s, P0.factor s (complexify t) ^ β s else 0) =
      Pdd.extract m le_rfl ν (Fin.append (complexify t) 0)
    rw [sbb_extract_top Pdd hEarly ν (complexify t)]
    apply finsum_congr
    intro β
    simp [hMatches β, P0, Pdd, stablePresentation, FlagPresentation.Matches,
      FlagPresentation.Early]
    all_goals rfl
  have hLate := sbb_extract_zero_late X C hC word A ν Nb hN
  have hLeafEq : (fun t => stableLeafValue X C word A ν (complexify t)) =ᶠ[nhds b]
      (fun t => ∑ dd ∈ Finset.range (Nb + 1), extractTerm dd t) := by
    filter_upwards [hLate] with t ht
    unfold stableLeafValue
    have hsupport : Function.support (fun dd : ℕ => extractTerm dd t) ⊆
        (Finset.range (Nb + 1) : Set ℕ) := by
      intro dd hdd
      by_contra hnot
      have hlarge : Nb < dd := by simp only [Finset.mem_coe, Finset.mem_range] at hnot; omega
      have hzero := ht dd hlarge
      exact (Function.mem_support.1 hdd) (by simpa [extractTerm] using hzero)
    rw [finsum_eq_sum_of_support_subset _ hsupport]
  have hGermSum := sbb_germ_sum (Finset.range (Nb + 1)) extractTerm
    (fun dd hdd => sbb_terminalExtraction_analyticAt X C hC word A ν dd)
  have hGermExtract :
      (∑ dd ∈ Finset.range (Nb + 1),
        ordinaryGermAt b (fun t : Space n =>
          ∑ᶠ β : Fin (stablePresentation X C word (stableChartData A) 0 0).count → ℕ,
            if (stablePresentation X C word (stableChartData A) 0 0).Matches m le_rfl ν β then
              smallTaylorCoeff (stableValue X C word (stableChartData A)
                (stableCharge A ν) dd) (0, complexify t) β *
              ∏ s, (stablePresentation X C word (stableChartData A) 0 0).factor s
                (complexify t) ^ β s
            else 0)) =
        ∑ dd ∈ Finset.range (Nb + 1), ordinaryGermAt b (extractTerm dd) := by
    apply Finset.sum_congr rfl
    intro dd hdd
    exact congrArg (ordinaryGermAt b) (hterm dd)
  calc
    ((stableExtractedArray X C A word) sign).coeff (exponentOfCoordinates m ν) =
        ∑ᶠ p : ℕ × ℕ × ℕ,
          (if p.2.1 = 0 then
            ordinaryGermAt b (fun t => stableJetCoefficient C word X.coefficient p.1 p.2.2
              (stableBoundedArguments C (A.boundedArguments t))) else 0) *
            (formalDecay D (A.clockExpression 0) ^ p.1 *
              (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ p.2.1 *
                Ring.inverse (formalClock D (A.clockExpression 0)) ^ p.2.2).coeff
              (exponentOfCoordinates m ν) :=
      sbb_triple_coeff X C hC word A sign (exponentOfCoordinates m ν)
    _ = ∑ ℓ ∈ Finset.range (stableCharge A ν + 1),
          ∑ dd ∈ Finset.range (Nb + 1),
            (if ℓ = 0 then
              ordinaryGermAt b (fun t => stableJetCoefficient C word X.coefficient
                (stableCharge A ν - ℓ) dd (stableBoundedArguments C (A.boundedArguments t))) else 0) *
              (formalDecay D (A.clockExpression 0) ^ (stableCharge A ν - ℓ) *
                (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ ℓ *
                  Ring.inverse (formalClock D (A.clockExpression 0)) ^ dd).coeff
                (exponentOfCoordinates m ν) :=
      sbb_finsum_reduce X C hC word A ν Nb hN
    _ = ∑ dd ∈ Finset.range (Nb + 1),
          ordinaryGermAt b (fun t =>
            ∑ᶠ β : Fin (stablePresentation X C word (stableChartData A) 0 0).count → ℕ,
              if (stablePresentation X C word (stableChartData A) 0 0).Matches m le_rfl ν β then
                smallTaylorCoeff (stableValue X C word (stableChartData A)
                  (stableCharge A ν) dd) (0, complexify t) β *
                  ∏ s, (stablePresentation X C word (stableChartData A) 0 0).factor s
                    (complexify t) ^ β s
              else 0) := hfinite
    _ = ∑ dd ∈ Finset.range (Nb + 1), ordinaryGermAt b (extractTerm dd) := hGermExtract
    _ = ordinaryGermAt b (fun t => ∑ dd ∈ Finset.range (Nb + 1), extractTerm dd t) :=
      hGermSum.symm
    _ = ordinaryGermAt b (fun t => stableLeafValue X C word A ν (complexify t)) :=
      (sbb_germ_congr hLeafEq).symm

end Hilbert16.OneRateLayers
