import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedExactCosts
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.HomogeneousCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparableFlag
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.ComparableAdmissible
import Hilbert16.MixedLayers.Pending.ComparableFactorAnalytic
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.MixedChargeRoomsBound
import Hilbert16.MixedLayers.Pending.MixedPlanFacts
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Pending.TreeWeightScaleMixedTreeEventCountLeFastDegree
import Hilbert16.MixedLayers.Pending.TreeWeightScaleMixedTreeWeightScale
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedEstimate
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.FlagEvaluationAdd
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoeff
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoordinate
import Hilbert16.OneRateLayers.Pending.FlagEvaluationInverse
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.OneRateLayers.Pending.FlagEvaluationOrdinary
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.SeriesUniqueness
import Hilbert16.OneRateLayers.Pending.SmallTaylorCauchy
import Hilbert16.OneRateLayers.Pending.SmallTaylorExpansion
import Hilbert16.OneRateLayers.Pending.TsumAnalytic
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorAlgebra
import Hilbert16.Retest.TaylorGerm
/-!
# Terminal coefficients of a comparable mixed jet

The coefficient germ of the canonical terminal array at an exponent tuple is the germ of
the band-`m` extraction of the presentation of its charge: both are the flag expansion of
the same charge value, the formal monomial `e^{-ν₀L - ν₁W} L^a L^{-q}` of a term of charge
`ν = ν₀ + c₀ν₁` being the flag evaluation of `e^{-ν₁ H}` times its clock part.

Source: `08-mixed.tex:438–517,1366–1408`; `07-regular.tex:478–509`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- A nonzero coefficient index bounds the first nonzero coordinate by the length. -/
private theorem mlb_flagFirstIndex_le {p : ℕ} (ν : Space p) : flagFirstIndex ν ≤ p := by
  unfold flagFirstIndex
  split_ifs with h
  · exact le_of_lt (Nat.find_spec h).1
  · exact le_rfl

/-- A vector whose first nonzero coordinate is at the last index vanishes. -/
private theorem mlb_eq_zero_of_flagFirstIndex_eq {p : ℕ} {ν : Space p} (h : flagFirstIndex ν = p) :
    ν = 0 := by
  funext j
  by_contra hj
  have hex : ∃ l : ℕ, ∃ hl : l < p, ν ⟨l, hl⟩ ≠ 0 := ⟨j.val, j.isLt, by simpa using hj⟩
  have h1 : flagFirstIndex ν = Nat.find hex := by simp only [flagFirstIndex, dif_pos hex]
  have h2 : Nat.find hex < p := (Nat.find_spec hex).1
  omega

/-- At the last band every small argument of a flag presentation is early. -/
private theorem mlb_early_band {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) (t : Fin P.count) : P.Early m t := by
  have hle := mlb_flagFirstIndex_le (P.exponent t)
  by_contra h
  have heq : flagFirstIndex (P.exponent t) = m := le_antisymm hle (not_lt.mp h)
  have hzero : P.exponent t = 0 := mlb_eq_zero_of_flagFirstIndex_eq heq
  have hpos := P.exponent_positive t
  rw [hzero, exponentOfCoordinates_zero] at hpos
  exact lt_irrefl 0 hpos

open Classical in
/-- At the last band the extraction is the finite sum of the terms of the value's Taylor
expansion, every small argument being early (the model is `layerExtractedArray_coeff_eq`). -/
private theorem mlb_extract_top {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) (hE : ∀ t, P.Early m t) (ν : Space m) (w : ComplexSpace n) :
    P.extract m le_rfl ν (Fin.append w 0) =
      ∑ᶠ β : Fin P.count → ℕ, if P.Matches m le_rfl ν β then
        smallTaylorCoeff P.value (0, w) β * ∏ t, P.factor t w ^ β t else 0 := by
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

/-- A function analytic on an open set containing the base point at zero small arguments is small
analytic (a product neighbourhood of the base point lies in the set). -/
private theorem mlb_smallAnalytic_of_open {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    {U : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hU : IsOpen U)
    (h0 : ((0 : Fin P.count → ℂ), complexify b) ∈ U) (hf : AnalyticOnNhd ℂ f U) :
    P.SmallAnalytic f := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds h0)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hu
  have hcv : complexify b ∈ interior v := mem_interior_iff_mem_nhds.mpr hv
  refine ⟨ρ, interior v, hρ, isOpen_interior, hcv, ?_⟩
  refine (hf.mono ?_)
  exact (Set.prod_mono hball interior_subset).trans huv

/-- The germ of the zero function is zero. -/
private theorem mlb_germ_zero : ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
  unfold ordinaryGermAt
  rw [dif_pos analyticAt_const]
  rfl

/-- Coefficient boxes grow under the scaling of their radii by `5/4`. -/
private theorem mlb_box_scale {S : MixedSpec} {A I Pr : ℝ} {x : MixedCoefficientPoint S}
    (hx : x ∈ mixedCoefficientBox S A I Pr) :
    x ∈ mixedCoefficientBox S (5 / 4 * A) (5 / 4 * I) (5 / 4 * Pr) := by
  simp only [mixedCoefficientBox, Set.mem_setOf_eq] at hx ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hA : 0 ≤ A := ((norm_nonneg _).trans_lt h1).le
  have hI : 0 ≤ I := ((norm_nonneg _).trans_lt h3).le
  have hP : 0 ≤ Pr := ((norm_nonneg _).trans_lt h4).le
  exact ⟨lt_of_lt_of_le h1 (by linarith), lt_of_lt_of_le h2 (by linarith),
    lt_of_lt_of_le h3 (by linarith), lt_of_lt_of_le h4 (by linarith)⟩

/-- The base point at zero small arguments lies in the charge room of every charge: its
coefficient point and detuning lie in the box room (`mixedBoxRoom_open_mem`), and the theta
and clock-remainder conditions hold at zero small arguments. -/
private theorem mlb_zero_mem_room (X : MixedComparableChart G c₀ word A)
    (hC : (mixedTreeSize G).Compatible C) (P : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ((0 : Fin (P + m + 2) → ℂ), complexify b) ∈
      mixedRoom G X.data c₀ P ρ X.rooms.detuningBound := by
  obtain ⟨⟨hord, -⟩, hcoef, hdet⟩ := (mixedBoxRoom_open_mem X hC).2
  refine ⟨hord, mlb_box_scale hcoef, ?_, ?_, ?_⟩
  · simp [mixedTheta]
  · simpa using hρ
  · exact lt_of_lt_of_le hdet (by linarith [X.rooms.detuningBound_pos])

/-- The coefficients of the flag evaluation of a charge value are the germs of the band-`m`
extraction at the charge exponent (sketch (a)). -/
theorem mlb_presentation_coeff {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) (hS : P.SmallAnalytic P.value) (hb : complexify b ∈ P.ordinaryDomain)
    (e : Space m) :
    (P.flagEvaluation P.value).coeff (exponentOfCoordinates m e) =
      ordinaryGermAt b (fun t => P.extract m le_rfl e (Fin.append (complexify t) 0)) := by
  rw [FlagPresentation.flagEvaluation_coeff P hS hb e]
  congr 1
  funext t
  rw [mlb_extract_top P (fun t => mlb_early_band P t) e (complexify t)]

/-- The formal exponential of a clock at a real rate is its shift monomial (the rate times the
clock coefficients) times the constant `exp (-ρ o)` of its ordinary part. -/
private theorem mlb_formalDecayRate_eq {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) (ρ : ℝ) :
    (formalDecayRate D q ρ : FlagArray m n b) =
      flagMonomial m (ρ • clockCoefficients q) *
        flagConstant m (fun t => (Real.exp (-(ρ * clockOrdinaryPart q t)) : ℂ)) := by
  cases q with
  | primary i => simp only [formalDecayRate, clockCoefficients, clockOrdinaryPart]
  | ordinary v =>
    have h0 : (flagMonomial m (0 : Space m) : FlagArray m n b) = 1 := by
      unfold flagMonomial
      rw [exponentOfCoordinates_zero]
      rfl
    simp only [formalDecayRate, clockCoefficients, clockOrdinaryPart, smul_zero, h0, one_mul]

/-- The first clock's coefficient vector is the coefficient vector of its primary combination. -/
private theorem mlb_clockCoefficients_first (A : PrimitiveFlagMap (.mixed S C) D) :
    clockCoefficients (A.clockExpression 0) = (mixedPrimary A).coefficient := by
  rw [(mixed_first_clock_primary A).choose_spec]
  rfl

/-- Germs at the base point of functions that agree near it coincide. -/
private theorem mlb_germ_congr {g₁ g₂ : Space n → ℂ} (h : g₁ =ᶠ[nhds b] g₂) :
    ordinaryGermAt b g₁ = ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  by_cases h₁ : AnalyticAt ℝ g₁ b
  · have h₂ : AnalyticAt ℝ g₂ b := h₁.congr h
    rw [dif_pos h₁, dif_pos h₂]
    exact (ComplexOrdinaryGerm.ofFun_eq_iff h₁ h₂).2 h
  · have h₂ : ¬AnalyticAt ℝ g₂ b := fun h₂ => h₁ (h₂.congr h.symm)
    rw [dif_neg h₁, dif_neg h₂]

/-- Functions that agree near the base point have equal flag constants. -/
private theorem mlb_flagConstant_congr {g₁ g₂ : Space n → ℂ} (h : g₁ =ᶠ[nhds b] g₂) :
    (flagConstant m g₁ : FlagArray m n b) = flagConstant m g₂ := by
  unfold flagConstant
  rw [mlb_germ_congr h]

/-- Sketch (b), slot zero: at a positive charge the clock-zero slot `Q₀` of the charge presentation
is the formal exponential `exp (-ν q₀)` of the first clock at that charge (`mixedExponent`,
`mixedFactor`, and the chart's real agreement of the first clock). -/
private theorem mlb_slot_zero (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (hpos : ν ≠ 0) :
    (formalDecayRate D (A.clockExpression 0) ν : FlagArray m n b) =
      (X.rooms.presentation ν hν).flagEvaluation (fun y => y.1 ⟨0, Nat.succ_pos _⟩) := by
  rw [mlb_formalDecayRate_eq, FlagPresentation.flagEvaluation_coordinate, mlb_clockCoefficients_first]
  have hexp : (X.rooms.presentation ν hν).exponent ⟨0, Nat.succ_pos _⟩ =
      ν • (mixedPrimary A).coefficient := by
    simp [MixedChargeRooms.presentation, mixedChargePresentation, mixedExponent, hpos]
  have hagree : ∀ᶠ s in nhds b, (X.data.clock 0).value (complexify s) =
      (clockOrdinaryPart (A.clockExpression 0) s : ℂ) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds b X.extension.radius_positive)
      (fun s hs => (X.data.clock 0).real_agreement s hs)
  have hfac : (fun s : Space n => (X.rooms.presentation ν hν).factor ⟨0, Nat.succ_pos _⟩ (complexify s)) =ᶠ[nhds b]
      (fun s : Space n => (Real.exp (-(ν * clockOrdinaryPart (A.clockExpression 0) s)) : ℂ)) := by
    filter_upwards [hagree] with s hs
    simp only [MixedChargeRooms.presentation, mixedChargePresentation, mixedFactor, hpos, if_true,
      Nat.zero_le, if_pos, Nat.cast_zero, zero_mul, zero_sub]
    rw [hs]
    push_cast
    simp [Complex.exp_neg]
  rw [hexp, mlb_flagConstant_congr hfac]

/-- The ordinary part of a clock is analytic at the base point (the domain contains `b`). -/
private theorem mlb_analyticAt_clockOrdinaryPart {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) : AnalyticAt ℝ (clockOrdinaryPart q) b := by
  cases q with
  | primary i => exact (primary i).ordinary.analytic b D.ordinary_contains
  | ordinary v => exact v.analytic b D.ordinary_contains

/-- The ordinary exponential `exp (-ρ o)` of a clock, as a complex function, is analytic at the
base point. -/
private theorem mlb_analyticAt_expClock {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) (ρ : ℝ) :
    AnalyticAt ℝ (fun t => ((Real.exp (-(ρ * clockOrdinaryPart q t)) : ℝ) : ℂ)) b :=
  (Complex.ofRealCLM.analyticAt _).comp
    ((analyticAt_const.mul (mlb_analyticAt_clockOrdinaryPart q)).neg.rexp)

/-- The germ of a pointwise product of functions analytic at the base point is the product of
their germs. -/
private theorem mlb_germ_mul {g₁ g₂ : Space n → ℂ} (h₁ : AnalyticAt ℝ g₁ b)
    (h₂ : AnalyticAt ℝ g₂ b) :
    ordinaryGermAt b (fun t => g₁ t * g₂ t) = ordinaryGermAt b g₁ * ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  have h₃ : AnalyticAt ℝ (fun t => g₁ t * g₂ t) b := h₁.mul h₂
  rw [dif_pos h₁, dif_pos h₂, dif_pos h₃]
  rfl

/-- Flag constants of functions analytic at the base point multiply pointwise. -/
private theorem mlb_flagConstant_mul {g₁ g₂ : Space n → ℂ} (h₁ : AnalyticAt ℝ g₁ b)
    (h₂ : AnalyticAt ℝ g₂ b) :
    (flagConstant m g₁ : FlagArray m n b) * flagConstant m g₂ =
      flagConstant m (fun t => g₁ t * g₂ t) := by
  unfold flagConstant
  rw [← map_mul, mlb_germ_mul h₁ h₂]

/-- Exponent tuples of the flag coordinates are additive. -/
private theorem mlb_exponent_add {p : ℕ} (v w : Space p) :
    exponentOfCoordinates p (v + w) = exponentOfCoordinates p v + exponentOfCoordinates p w := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change toLex ((v + w) 0, exponentOfCoordinates p (Fin.tail (v + w))) =
      toLex (v 0, exponentOfCoordinates p (Fin.tail v)) +
        toLex (w 0, exponentOfCoordinates p (Fin.tail w))
    rw [show Fin.tail (v + w) = Fin.tail v + Fin.tail w by rfl, ih]
    simp only [Pi.add_apply]
    rfl

private theorem mlb_flagMonomial_mul (v w : Space m) :
    (flagMonomial m v : FlagArray m n b) * flagMonomial m w = flagMonomial m (v + w) := by
  unfold flagMonomial
  rw [mlb_exponent_add, Hilbert16.Retest.CoefficientArray.monomial_mul]

/-- Formal exponentials of one clock at two rates multiply to the exponential at the sum. -/
private theorem mlb_formalDecayRate_mul {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) (ρ ρ' : ℝ) :
    (formalDecayRate D q ρ : FlagArray m n b) * formalDecayRate D q ρ' =
      formalDecayRate D q (ρ + ρ') := by
  rw [mlb_formalDecayRate_eq, mlb_formalDecayRate_eq, mlb_formalDecayRate_eq]
  have hc : (flagConstant m (fun t => ((Real.exp (-(ρ * clockOrdinaryPart q t)) : ℝ) : ℂ)) :
      FlagArray m n b) * flagConstant m (fun t => ((Real.exp (-(ρ' * clockOrdinaryPart q t)) : ℝ) : ℂ)) =
      flagConstant m (fun t => ((Real.exp (-((ρ + ρ') * clockOrdinaryPart q t)) : ℝ) : ℂ)) := by
    rw [mlb_flagConstant_mul (mlb_analyticAt_expClock q ρ) (mlb_analyticAt_expClock q ρ')]
    congr 1
    funext t
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  have hm : (flagMonomial m (ρ • clockCoefficients q) : FlagArray m n b) *
      flagMonomial m (ρ' • clockCoefficients q) = flagMonomial m ((ρ + ρ') • clockCoefficients q) := by
    rw [mlb_flagMonomial_mul, add_smul]
  rw [mul_mul_mul_comm, hm, hc]

/-- The complex exponential `exp (-ρ g)` of a real function analytic at the base point is analytic
there. -/
private theorem mlb_analyticAt_expOf {g : Space n → ℝ} (hg : AnalyticAt ℝ g b) (ρ : ℝ) :
    AnalyticAt ℝ (fun t => ((Real.exp (-(ρ * g t)) : ℝ) : ℂ)) b :=
  (Complex.ofRealCLM.analyticAt _).comp ((analyticAt_const.mul hg).neg.rexp)

/-- The background coordinate `t ↦ B_j(t)` is analytic at the base point. -/
private theorem mlb_bg_analytic (j : Fin m) : AnalyticAt ℝ (fun t : Space n => D.background t j) b :=
  analyticAt_pi_iff.mp (D.background_analytic b D.ordinary_contains) j

/-- The complex exponential `exp (-ρ B_j)` of a background coordinate is analytic at the base point. -/
private theorem mlb_analyticAt_exp_bg (j : Fin m) :
    AnalyticAt ℝ (fun t => ((Real.exp (D.background t j) : ℝ) : ℂ)) b :=
  (Complex.ofRealCLM.analyticAt _).comp (mlb_bg_analytic j).rexp

/-- The complex exponential `exp (ρ g)` of a real function analytic at the base point is analytic there. -/
private theorem mlb_analyticAt_expMul {g : Space n → ℝ} (hg : AnalyticAt ℝ g b) (ρ : ℝ) :
    AnalyticAt ℝ (fun t => (((Real.exp (ρ * g t)) : ℝ) : ℂ)) b :=
  (Complex.ofRealCLM.analyticAt _).comp ((analyticAt_const.mul hg).rexp)

/-- The shift monomial of the zero exponent is one. -/
private theorem mlb_flagMonomial_zero : (flagMonomial m (0 : Space m) : FlagArray m n b) = 1 := by
  unfold flagMonomial
  rw [exponentOfCoordinates_zero]
  rfl

/-- The germ of the constant one is one. -/
private theorem mlb_germ_one : ordinaryGermAt b (fun _ => (1 : ℂ)) = 1 := by
  unfold ordinaryGermAt
  rw [dif_pos analyticAt_const]
  apply Subtype.ext
  rfl

/-- The flag constant of the constant one is one. -/
private theorem mlb_flagConstant_one : (flagConstant m (fun _ => (1 : ℂ)) : FlagArray m n b) = 1 := by
  unfold flagConstant
  rw [mlb_germ_one, map_one]

/-- Powers of the formal flag scale of node `i`: the shift monomial `-k F_i` times the constant
`exp (k B_i)`. -/
private theorem mlb_formalScale_pow (i : Fin m) (k : ℕ) :
    (formalScale D i : FlagArray m n b) ^ k =
      flagMonomial m (-((k : ℝ) • F.coefficient i)) *
        flagConstant m (fun t => ((Real.exp ((k : ℝ) * D.background t i) : ℝ) : ℂ)) := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_smul, neg_zero, zero_mul, Real.exp_zero,
      Complex.ofReal_one]
    rw [mlb_flagMonomial_zero, mlb_flagConstant_one, mul_one]
  | succ k ih =>
    rw [pow_succ, ih]
    unfold formalScale
    rw [mul_mul_mul_comm, mlb_flagMonomial_mul,
      mlb_flagConstant_mul (mlb_analyticAt_expMul (mlb_bg_analytic i) (k : ℝ)) (mlb_analyticAt_exp_bg i)]
    have hv : -((k : ℝ) • F.coefficient i) + -(F.coefficient i) =
        -((((k + 1 : ℕ)) : ℝ) • F.coefficient i) := by
      push_cast
      module
    rw [hv]
    congr 2
    funext t
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    push_cast
    ring

/-- Sketch (b), proportional clocks: the second clock's formal exponential at a rate is the first
clock's at `c₀` times that rate, times the constant `exp (-ρ H)` of the ordinary detuning
`H = o₁ - c₀ o₀` (`X.proportional`). -/
private theorem mlb_formalDecayRate_clock1 (c₀ : ℝ)
    (hprop : clockCoefficients (A.clockExpression 1) = c₀ • clockCoefficients (A.clockExpression 0))
    (ρ : ℝ) :
    (formalDecayRate D (A.clockExpression 1) ρ : FlagArray m n b) =
      formalDecayRate D (A.clockExpression 0) (c₀ * ρ) *
        flagConstant m (fun t => ((Real.exp (-(ρ * (clockOrdinaryPart (A.clockExpression 1) t -
          c₀ * clockOrdinaryPart (A.clockExpression 0) t))) : ℝ) : ℂ)) := by
  rw [mlb_formalDecayRate_eq, mlb_formalDecayRate_eq, hprop, smul_smul, mul_comm ρ c₀]
  have hdet : AnalyticAt ℝ (fun t => clockOrdinaryPart (A.clockExpression 1) t -
      c₀ * clockOrdinaryPart (A.clockExpression 0) t) b :=
    (mlb_analyticAt_clockOrdinaryPart (A.clockExpression 1)).sub
      (analyticAt_const.mul (mlb_analyticAt_clockOrdinaryPart (A.clockExpression 0)))
  have hsplit : (flagConstant m (fun t => ((Real.exp (-(ρ * clockOrdinaryPart (A.clockExpression 1) t)) : ℝ) : ℂ)) :
      FlagArray m n b) = flagConstant m (fun t => ((Real.exp (-(c₀ * ρ * clockOrdinaryPart (A.clockExpression 0) t)) : ℝ) : ℂ)) *
        flagConstant m (fun t => ((Real.exp (-(ρ * (clockOrdinaryPart (A.clockExpression 1) t -
          c₀ * clockOrdinaryPart (A.clockExpression 0) t))) : ℝ) : ℂ)) := by
    rw [mlb_flagConstant_mul (mlb_analyticAt_expClock (A.clockExpression 0) (c₀ * ρ))
      (mlb_analyticAt_expOf hdet ρ)]
    congr 1
    funext t
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  rw [hsplit]
  ring

/-- Sketch (b), the clock-zero slots: the slot `k ≤ P` of the charge-`ν` presentation is
`Q_k = Z_i^k e^{-ν L}`, whose flag is `dr₀(ν)` times the `k`-th power of the formal scale of the
leading node (exponent `ν c - k F_i`, factor `exp (-ν o_L) exp (k B_i)`). -/
private theorem mlb_slot_Q (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (hpos : ν ≠ 0) (k : ℕ) (hk : k ≤ X.rooms.size ν) (hlt : k < X.rooms.size ν + m + 2) :
    (X.rooms.presentation ν hν).flagEvaluation (fun y => y.1 ⟨k, hlt⟩) =
      formalDecayRate D (A.clockExpression 0) ν * (formalScale D (mixedLeadNode A)) ^ k := by
  have hexp : (X.rooms.presentation ν hν).exponent ⟨k, hlt⟩ =
      ν • (mixedPrimary A).coefficient + -((k : ℝ) • F.coefficient (mixedLeadNode A)) := by
    simp only [MixedChargeRooms.presentation, mixedChargePresentation, mixedExponent, hpos, if_false,
      Fin.val_mk, if_pos hk, if_pos (show k ≤ X.rooms.size ν from hk)]
    rw [sub_eq_add_neg]
  have hagree : ∀ᶠ s in nhds b, X.extension.background (complexify s) (mixedLeadNode A) =
      (D.background s (mixedLeadNode A) : ℂ) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds b X.extension.radius_positive)
      (fun s hs => X.extension.real_agreement s hs (mixedLeadNode A))
  have hagree2 : ∀ᶠ s in nhds b, (X.data.clock 0).value (complexify s) =
      (clockOrdinaryPart (A.clockExpression 0) s : ℂ) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds b X.extension.radius_positive)
      (fun s hs => (X.data.clock 0).real_agreement s hs)
  have hfac : (fun s : Space n => (X.rooms.presentation ν hν).factor ⟨k, hlt⟩ (complexify s)) =ᶠ[nhds b]
      (fun s : Space n => (((Real.exp (-(ν * clockOrdinaryPart (A.clockExpression 0) s))) : ℝ) : ℂ) *
        (((Real.exp ((k : ℝ) * D.background s (mixedLeadNode A))) : ℝ) : ℂ)) := by
    filter_upwards [hagree, hagree2] with s hs1 hs2
    simp only [MixedChargeRooms.presentation, mixedChargePresentation, mixedFactor, hpos, if_false,
      Fin.val_mk, if_pos hk, if_pos (show k ≤ X.rooms.size ν from hk), Fin.val_mk]
    rw [hs1, hs2]
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [FlagPresentation.flagEvaluation_coordinate, mlb_formalDecayRate_eq, mlb_clockCoefficients_first,
    mlb_formalScale_pow, hexp, mlb_flagConstant_congr hfac, mul_mul_mul_comm, mlb_flagMonomial_mul,
    mlb_flagConstant_mul (mlb_analyticAt_expClock (A.clockExpression 0) ν)
      (mlb_analyticAt_expMul (mlb_bg_analytic (mixedLeadNode A)) (k : ℝ))]

/-- Sketch (b), the slot `P + 1` (the leading inverse clock `h₀`): its flag is the shift monomial
`F_i` times the constant `exp(-B_i) / A_L`. -/
private theorem mlb_slot_h0 (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (hpos : ν ≠ 0) (hlt : X.rooms.size ν + 1 < X.rooms.size ν + m + 2) :
    (X.rooms.presentation ν hν).flagEvaluation (fun y => y.1 ⟨X.rooms.size ν + 1, hlt⟩) =
      flagMonomial m (F.coefficient (mixedLeadNode A)) *
        flagConstant m (fun t => (((Real.exp (-(D.background t (mixedLeadNode A)))) : ℝ) : ℂ) /
          (mixedLeadCoeff A : ℂ)) := by
  have hexp : (X.rooms.presentation ν hν).exponent ⟨X.rooms.size ν + 1, hlt⟩ =
      F.coefficient (mixedLeadNode A) := by
    simp only [MixedChargeRooms.presentation, mixedChargePresentation, mixedExponent, Nat.not_succ_le_self,
      if_false, Fin.val_mk, if_true]
  have hagree : ∀ᶠ s in nhds b, X.extension.background (complexify s) (mixedLeadNode A) =
      (D.background s (mixedLeadNode A) : ℂ) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds b X.extension.radius_positive)
      (fun s hs => X.extension.real_agreement s hs (mixedLeadNode A))
  have hfac : (fun s : Space n => (X.rooms.presentation ν hν).factor ⟨X.rooms.size ν + 1, hlt⟩ (complexify s)) =ᶠ[nhds b]
      (fun s : Space n => (((Real.exp (-(D.background s (mixedLeadNode A)))) : ℝ) : ℂ) /
          (mixedLeadCoeff A : ℂ)) := by
    filter_upwards [hagree] with s hs
    simp only [MixedChargeRooms.presentation, mixedChargePresentation, mixedFactor, Nat.not_succ_le_self,
      if_false, Fin.val_mk, if_true]
    rw [hs]
    push_cast
    rfl
  rw [FlagPresentation.flagEvaluation_coordinate, hexp, mlb_flagConstant_congr hfac]
/-- Constant functions of the small arguments are small analytic. -/
private theorem mlb_sa_const {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) (c : ℂ) : P.SmallAnalytic (fun _ => c) :=
  ⟨1, Set.univ, one_pos, isOpen_univ, Set.mem_univ _, fun _ _ => analyticAt_const⟩

/-- A small argument is small analytic. -/
private theorem mlb_sa_coord {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) (t : Fin P.count) : P.SmallAnalytic (fun y => y.1 t) :=
  ⟨1, Set.univ, one_pos, isOpen_univ, Set.mem_univ _, fun y _ => analyticAt_pi_iff.mp analyticAt_fst t⟩

/-- A function of the ordinary inputs, analytic on an open set containing the base point, is small analytic. -/
private theorem mlb_sa_ordinary {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) (h : ComplexSpace n → ℂ) {V : Set (ComplexSpace n)}
    (hV : IsOpen V) (hb : complexify b ∈ V) (hh : AnalyticOnNhd ℂ h V) :
    P.SmallAnalytic (fun y => h y.2) :=
  ⟨1, V, one_pos, hV, hb, fun y hy => (hh y.2 hy.2).comp analyticAt_snd⟩

/-- Small analyticity of sums and products of small-analytic functions (common neighbourhood). -/
private theorem mlb_sa_join {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) :
    ∃ (ρ : ℝ) (V : Set (ComplexSpace n)), 0 < ρ ∧ IsOpen V ∧ complexify b ∈ V ∧
      AnalyticOnNhd ℂ f (Metric.ball 0 ρ ×ˢ V) ∧ AnalyticOnNhd ℂ g (Metric.ball 0 ρ ×ˢ V) := by
  obtain ⟨ρ₁, V₁, hρ₁, hV₁, hb₁, hf'⟩ := hf
  obtain ⟨ρ₂, V₂, hρ₂, hV₂, hb₂, hg'⟩ := hg
  refine ⟨min ρ₁ ρ₂, V₁ ∩ V₂, lt_min hρ₁ hρ₂, hV₁.inter hV₂, ⟨hb₁, hb₂⟩, ?_, ?_⟩
  · exact hf'.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) Set.inter_subset_left)
  · exact hg'.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_right _ _)) Set.inter_subset_right)

/-- Sums of small-analytic functions are small analytic. -/
private theorem mlb_sa_add {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) : P.SmallAnalytic (fun y => f y + g y) := by
  obtain ⟨ρ, V, hρ, hV, hb, hf', hg'⟩ := mlb_sa_join P hf hg
  exact ⟨ρ, V, hρ, hV, hb, fun y hy => (hf' y hy).add (hg' y hy)⟩

/-- Products of small-analytic functions are small analytic. -/
private theorem mlb_sa_mul {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) : P.SmallAnalytic (fun y => f y * g y) := by
  obtain ⟨ρ, V, hρ, hV, hb, hf', hg'⟩ := mlb_sa_join P hf hg
  exact ⟨ρ, V, hρ, hV, hb, fun y hy => (hf' y hy).mul (hg' y hy)⟩

/-- Finite sums of small-analytic functions are small analytic. -/
private theorem mlb_sa_sum {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) {ι : Type*} (s : Finset ι)
    (f : ι → (Fin P.count → ℂ) × ComplexSpace n → ℂ) (hf : ∀ i ∈ s, P.SmallAnalytic (f i)) :
    P.SmallAnalytic (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mlb_sa_const P 0
  | insert a s ha ih =>
    have hsum : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      funext y
      rw [Finset.sum_insert ha]
    rw [hsum]
    exact mlb_sa_add P (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The flag evaluation of the zero function is zero. -/
private theorem mlb_flagEval_zero {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) : P.flagEvaluation (fun _ => (0 : ℂ)) = 0 := by
  have h := FlagPresentation.flagEvaluation_ordinary P (h := fun _ : ComplexSpace n => (0 : ℂ))
    (V := Set.univ) isOpen_univ (Set.mem_univ _) (fun _ _ => analyticAt_const)
  rw [show (fun y : (Fin P.count → ℂ) × ComplexSpace n => (fun _ : ComplexSpace n => (0 : ℂ)) y.2) =
      fun _ => (0 : ℂ) from rfl] at h
  rw [h]
  unfold flagConstant
  rw [mlb_germ_zero, map_zero]

/-- The flag evaluation of a finite sum is the sum of the flag evaluations. -/
private theorem mlb_eval_sum {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) {ι : Type*} (s : Finset ι)
    (f : ι → (Fin P.count → ℂ) × ComplexSpace n → ℂ) (hf : ∀ i ∈ s, P.SmallAnalytic (f i)) :
    P.flagEvaluation (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, P.flagEvaluation (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mlb_flagEval_zero P
  | insert a s ha ih =>
    have hsum : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      funext y
      rw [Finset.sum_insert ha]
    rw [hsum, P.flagEvaluation_add (hf a (Finset.mem_insert_self a s))
      (mlb_sa_sum P s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Sketch (b), a used ratio slot of node `l` (exponent `F_i - F_l`, factor `exp(B_l - B_i)`): its flag
is the shift `F_i - F_l` times the constant `exp(B_l - B_i)`. -/
private theorem mlb_slot_ratio (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (l : Fin m) (hused : MixedRatioUsed A l)
    (hlt : X.rooms.size ν + 2 + l.val < X.rooms.size ν + m + 2) :
    (X.rooms.presentation ν hν).flagEvaluation (fun y => y.1 ⟨X.rooms.size ν + 2 + l.val, hlt⟩) =
      flagMonomial m (F.coefficient (mixedLeadNode A) - F.coefficient l) *
        flagConstant m (fun t => (((Real.exp (D.background t l - D.background t (mixedLeadNode A))) : ℝ) : ℂ)) := by
  have h1 : ¬ (X.rooms.size ν + 2 + l.val ≤ X.rooms.size ν) := by omega
  have h2 : ¬ (X.rooms.size ν + 2 + l.val = X.rooms.size ν + 1) := by omega
  have h3 : X.rooms.size ν + 2 ≤ X.rooms.size ν + 2 + l.val := by omega
  have hidx : X.rooms.size ν + 2 + l.val - (X.rooms.size ν + 2) = l.val := by omega
  have hl : X.rooms.size ν + 2 + l.val - (X.rooms.size ν + 2) < m := by
    have := l.isLt
    omega
  have hfin : (⟨X.rooms.size ν + 2 + l.val - (X.rooms.size ν + 2), hl⟩ : Fin m) = l := Fin.ext hidx
  have hu : MixedRatioUsed A ⟨X.rooms.size ν + 2 + l.val - (X.rooms.size ν + 2), hl⟩ := by
    rw [hfin]
    exact hused
  have hexp : (X.rooms.presentation ν hν).exponent ⟨X.rooms.size ν + 2 + l.val, hlt⟩ =
      F.coefficient (mixedLeadNode A) - F.coefficient l := by
    simp only [MixedChargeRooms.presentation, mixedChargePresentation, mixedExponent, h1, h2, dif_pos h3,
      hidx, Fin.eta, if_pos hu, if_false, ↓reduceIte]
  have hagree : ∀ᶠ s in nhds b, X.extension.background (complexify s) l = (D.background s l : ℂ) ∧
      X.extension.background (complexify s) (mixedLeadNode A) = (D.background s (mixedLeadNode A) : ℂ) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds b X.extension.radius_positive)
      (fun s hs => ⟨X.extension.real_agreement s hs l, X.extension.real_agreement s hs (mixedLeadNode A)⟩)
  have hfac : (fun s : Space n => (X.rooms.presentation ν hν).factor ⟨X.rooms.size ν + 2 + l.val, hlt⟩
      (complexify s)) =ᶠ[nhds b]
      (fun s : Space n => (((Real.exp (D.background s l - D.background s (mixedLeadNode A))) : ℝ) : ℂ)) := by
    filter_upwards [hagree] with s hs
    obtain ⟨hs1, hs2⟩ := hs
    simp only [MixedChargeRooms.presentation, mixedChargePresentation, mixedFactor, h1, h2, dif_pos h3,
      hidx, Fin.eta, if_pos hu, if_false, ↓reduceIte]
    rw [hs1, hs2]
    push_cast
    rfl
  rw [FlagPresentation.flagEvaluation_coordinate, hexp, mlb_flagConstant_congr hfac]

/-- The flag constant of the zero constant is zero. -/
private theorem mlb_flagConstant_zero : (flagConstant m (fun _ => (0 : ℂ)) : FlagArray m n b) = 0 := by
  unfold flagConstant
  rw [mlb_germ_zero, map_zero]

/-- The flag evaluation of a constant function is the flag constant. -/
private theorem mlb_flagEval_const {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) (r : ℂ) :
    P.flagEvaluation (fun _ => r) = flagConstant m (fun _ => r) := by
  have h := FlagPresentation.flagEvaluation_ordinary P (h := fun _ : ComplexSpace n => r)
    (V := Set.univ) isOpen_univ (Set.mem_univ _) (fun _ _ => analyticAt_const)
  exact h

/-- A constant times a small-analytic function: its flag evaluation is the flag constant times the
flag evaluation of the function. -/
private theorem mlb_flagEval_scale {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) (r : ℂ) {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) :
    P.flagEvaluation (fun y => r * f y) = flagConstant m (fun _ => r) * P.flagEvaluation f := by
  rw [← mlb_flagEval_const P r]
  exact P.flagEvaluation_mul (mlb_sa_const P r) hf

/-- The formal clock of a clock expression: its coefficients against the formal scales, plus the
flag constant of its ordinary part. -/
private theorem mlb_formalClock_eq {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) :
    (formalClock D q : FlagArray m n b) =
      ∑ j, flagConstant m (fun _ => ((clockCoefficients q j : ℝ) : ℂ)) * formalScale D j +
        flagConstant m (fun t => ((clockOrdinaryPart q t : ℝ) : ℂ)) := by
  cases q with
  | primary i => simp only [formalClock, clockCoefficients, clockOrdinaryPart]
  | ordinary v =>
    simp only [formalClock, clockCoefficients, clockOrdinaryPart, Pi.zero_apply, Complex.ofReal_zero,
      mlb_flagConstant_zero, zero_mul, Finset.sum_const_zero, zero_add]

/-- The complex exponential of a real function analytic at the base point is analytic there. -/
private theorem mlb_analyticAt_exp_real {g : Space n → ℝ} (hg : AnalyticAt ℝ g b) :
    AnalyticAt ℝ (fun t => ((Real.exp (g t) : ℝ) : ℂ)) b :=
  (Complex.ofRealCLM.analyticAt _).comp hg.rexp

/-- Sketch (b), H1 ingredient: a formal scale times a used ratio slot is the formal scale of the
ratio's node. -/
private theorem mlb_formalScale_ratio (i l : Fin m) :
    (formalScale D i : FlagArray m n b) *
        (flagMonomial m (F.coefficient i - F.coefficient l) *
          flagConstant m (fun t => (((Real.exp (D.background t l - D.background t i)) : ℝ) : ℂ))) =
      formalScale D l := by
  have hdiff : AnalyticAt ℝ (fun t => D.background t l - D.background t i) b :=
    (mlb_bg_analytic l).sub (mlb_bg_analytic i)
  unfold formalScale
  rw [mul_mul_mul_comm, mlb_flagMonomial_mul,
    mlb_flagConstant_mul (mlb_analyticAt_exp_bg i) (mlb_analyticAt_exp_real hdiff)]
  congr 1
  · congr 1
    abel
  · congr 1
    funext t
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring

/-- The complex exponential of a background coordinate divided by a nonzero real is analytic at the
base point. -/
private theorem mlb_analyticAt_exp_div (j : Fin m) (a : ℝ) :
    AnalyticAt ℝ (fun t => (((Real.exp (-(D.background t j))) : ℝ) : ℂ) / (a : ℂ)) b :=
  ((Complex.ofRealCLM.analyticAt _).comp (mlb_bg_analytic j).neg.rexp).div_const (c := (a : ℂ))

/-- Sketch (b), H1 ingredient: the formal scale of the leading node times the slot `h₀` and the
leading coefficient is one (`exp B · exp(-B) / a · a = 1`). -/
private theorem mlb_formalScale_h0 (i : Fin m) (a : ℝ) (ha : a ≠ 0) :
    (formalScale D i : FlagArray m n b) *
        (flagMonomial m (F.coefficient i) *
          flagConstant m (fun t => (((Real.exp (-(D.background t i))) : ℝ) : ℂ) / (a : ℂ))) *
        flagConstant m (fun _ => (a : ℂ)) = 1 := by
  have h12 : AnalyticAt ℝ (fun t => (((Real.exp (D.background t i)) : ℝ) : ℂ) *
      ((((Real.exp (-(D.background t i))) : ℝ) : ℂ) / (a : ℂ))) b :=
    (mlb_analyticAt_exp_bg i).mul (mlb_analyticAt_exp_div i a)
  unfold formalScale
  rw [mul_mul_mul_comm, mlb_flagMonomial_mul, neg_add_cancel, mlb_flagMonomial_zero, one_mul,
    mlb_flagConstant_mul (mlb_analyticAt_exp_bg i) (mlb_analyticAt_exp_div i a),
    mlb_flagConstant_mul h12 analyticAt_const, ← mlb_flagConstant_one]
  congr 1
  funext t
  have hE : Real.exp (D.background t i) * Real.exp (-(D.background t i)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have key : Real.exp (D.background t i) * (Real.exp (-(D.background t i)) / a) * a = 1 := by
    rw [show Real.exp (D.background t i) * (Real.exp (-(D.background t i)) / a) * a =
      (Real.exp (D.background t i) * Real.exp (-(D.background t i))) * (a / a) by ring, hE,
      div_self ha, mul_one]
  exact_mod_cast key

/-- The leading correction `A_L (1 + Θ)` expands along the ratio slots and the slot `h₀`. -/
private theorem mlb_theta_expand {E : FlagChartExtension D} (Y : MixedChartData A E) (P : ℕ)
    (hlt : ∀ l : Fin m, P + 2 + l.val < P + m + 2) (hlt0 : P + 1 < P + m + 2)
    (y : (Fin (P + m + 2) → ℂ) × ComplexSpace n) :
    (mixedLeadCoeff A : ℂ) * (1 + mixedTheta Y P y) =
      ((mixedLeadCoeff A : ℂ) + ∑ l : Fin m,
          ((mixedLeadCoeff A : ℂ) * (mixedRatioCoeff A l : ℂ)) * y.1 ⟨P + 2 + l.val, hlt l⟩) +
        ((mixedLeadCoeff A : ℂ) * (Y.clock 0).value y.2) * y.1 ⟨P + 1, hlt0⟩ := by
  have hs : (mixedLeadCoeff A : ℂ) * ∑ l : Fin m, (mixedRatioCoeff A l : ℂ) *
      y.1 ⟨P + 2 + l.val, hlt l⟩ =
      ∑ l : Fin m, ((mixedLeadCoeff A : ℂ) * (mixedRatioCoeff A l : ℂ)) *
        y.1 ⟨P + 2 + l.val, hlt l⟩ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  unfold mixedTheta
  rw [mul_add, mul_add, mul_one, hs]
  ring

/-- Sketch (b), the correction `A_L (1 + Θ)` of the leading clock, as a flag evaluation: the constant
`A_L`, the used ratio slots with coefficients `A_L r_l`, and the ordinary clock part times the slot
`h₀`. -/
private theorem mlb_G_decomp (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (hb : complexify b ∈ (X.rooms.presentation ν hν).ordinaryDomain)
    (hlt : ∀ l : Fin m, X.rooms.size ν + 2 + l.val < X.rooms.size ν + m + 2)
    (hlt0 : X.rooms.size ν + 1 < X.rooms.size ν + m + 2) :
    (X.rooms.presentation ν hν).flagEvaluation
        (fun y => (mixedLeadCoeff A : ℂ) * (1 + mixedTheta X.data (X.rooms.size ν) y)) =
      flagConstant m (fun _ => (mixedLeadCoeff A : ℂ)) +
        ∑ l : Fin m, flagConstant m (fun _ => (mixedLeadCoeff A : ℂ) * (mixedRatioCoeff A l : ℂ)) *
          (X.rooms.presentation ν hν).flagEvaluation (fun y => y.1 ⟨X.rooms.size ν + 2 + l.val, hlt l⟩) +
        flagConstant m (fun t => (mixedLeadCoeff A : ℂ) * (X.data.clock 0).value (complexify t)) *
          (X.rooms.presentation ν hν).flagEvaluation (fun y => y.1 ⟨X.rooms.size ν + 1, hlt0⟩) := by
  have hfun : (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) × ComplexSpace n =>
      (mixedLeadCoeff A : ℂ) * (1 + mixedTheta X.data (X.rooms.size ν) y)) =
      fun y => (((mixedLeadCoeff A : ℂ)) + ∑ l : Fin m,
          ((mixedLeadCoeff A : ℂ) * (mixedRatioCoeff A l : ℂ)) * y.1 ⟨X.rooms.size ν + 2 + l.val, hlt l⟩) +
        ((mixedLeadCoeff A : ℂ) * (X.data.clock 0).value y.2) * y.1 ⟨X.rooms.size ν + 1, hlt0⟩ := by
    funext y
    exact mlb_theta_expand X.data (X.rooms.size ν) hlt hlt0 y
  have hopen : IsOpen X.data.ordinaryDomain := isOpen_mixedChartData_ordinaryDomain X.data
  have hanal : AnalyticOnNhd ℂ (fun w => (mixedLeadCoeff A : ℂ) * (X.data.clock 0).value w)
      X.data.ordinaryDomain := by
    intro w hw
    exact analyticAt_const.mul ((X.data.clock 0).analytic w hw.1.1.2)
  have hsaC : (X.rooms.presentation ν hν).SmallAnalytic (fun _ => (mixedLeadCoeff A : ℂ)) :=
    mlb_sa_const _ _
  have hsaSum : (X.rooms.presentation ν hν).SmallAnalytic (fun y =>
      ∑ l : Fin m, ((mixedLeadCoeff A : ℂ) * (mixedRatioCoeff A l : ℂ)) *
        y.1 ⟨X.rooms.size ν + 2 + l.val, hlt l⟩) :=
    mlb_sa_sum _ _ _ (fun l _ => mlb_sa_mul _ (mlb_sa_const _ _) (mlb_sa_coord _ _))
  have hF1 : (X.rooms.presentation ν hν).SmallAnalytic (fun y => (mixedLeadCoeff A : ℂ) +
      ∑ l : Fin m, ((mixedLeadCoeff A : ℂ) * (mixedRatioCoeff A l : ℂ)) *
        y.1 ⟨X.rooms.size ν + 2 + l.val, hlt l⟩) :=
    mlb_sa_add _ hsaC hsaSum
  have hF2 : (X.rooms.presentation ν hν).SmallAnalytic (fun y =>
      ((mixedLeadCoeff A : ℂ) * (X.data.clock 0).value y.2) * y.1 ⟨X.rooms.size ν + 1, hlt0⟩) :=
    mlb_sa_mul _ (mlb_sa_ordinary _ (fun w => (mixedLeadCoeff A : ℂ) * (X.data.clock 0).value w) hopen hb hanal)
      (mlb_sa_coord _ _)
  have hsum : (X.rooms.presentation ν hν).flagEvaluation (fun y =>
      ∑ l : Fin m, ((mixedLeadCoeff A : ℂ) * (mixedRatioCoeff A l : ℂ)) * y.1 ⟨X.rooms.size ν + 2 + l.val, hlt l⟩) =
      ∑ l : Fin m, flagConstant m (fun _ => (mixedLeadCoeff A : ℂ) * (mixedRatioCoeff A l : ℂ)) *
        (X.rooms.presentation ν hν).flagEvaluation (fun y => y.1 ⟨X.rooms.size ν + 2 + l.val, hlt l⟩) := by
    rw [mlb_eval_sum (X.rooms.presentation ν hν) Finset.univ (fun l y =>
        ((mixedLeadCoeff A : ℂ) * (mixedRatioCoeff A l : ℂ)) * y.1 ⟨X.rooms.size ν + 2 + l.val, hlt l⟩)
      (fun l _ => mlb_sa_mul _ (mlb_sa_const _ _) (mlb_sa_coord _ _))]
    exact Finset.sum_congr rfl (fun l _ => mlb_flagEval_scale _ _ (mlb_sa_coord _ _))
  have hterm2 : (X.rooms.presentation ν hν).flagEvaluation (fun y =>
      ((mixedLeadCoeff A : ℂ) * (X.data.clock 0).value y.2) * y.1 ⟨X.rooms.size ν + 1, hlt0⟩) =
      flagConstant m (fun t => (mixedLeadCoeff A : ℂ) * (X.data.clock 0).value (complexify t)) *
        (X.rooms.presentation ν hν).flagEvaluation (fun y => y.1 ⟨X.rooms.size ν + 1, hlt0⟩) := by
    rw [FlagPresentation.flagEvaluation_mul _ (mlb_sa_ordinary _ (fun w => (mixedLeadCoeff A : ℂ) *
      (X.data.clock 0).value w) hopen hb hanal) (mlb_sa_coord _ _),
      FlagPresentation.flagEvaluation_ordinary _ hopen hb hanal]
  rw [hfun, (X.rooms.presentation ν hν).flagEvaluation_add hF1 hF2,
    (X.rooms.presentation ν hν).flagEvaluation_add hsaC hsaSum, mlb_flagEval_const, hsum, hterm2]

/-- Sketch (b), H1: the formal scale of the leading node times the leading correction `A_L (1 + Θ)` is
the formal clock of the first clock (`formalClock0 = formalScale_i · G`). -/
private theorem mlb_formalClock_G (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (hpos : ν ≠ 0)
    (hlt : ∀ l : Fin m, X.rooms.size ν + 2 + l.val < X.rooms.size ν + m + 2)
    (hlt0 : X.rooms.size ν + 1 < X.rooms.size ν + m + 2)
    (hb : complexify b ∈ (X.rooms.presentation ν hν).ordinaryDomain) :
    formalScale D (mixedLeadNode A) * (X.rooms.presentation ν hν).flagEvaluation
        (fun y => (mixedLeadCoeff A : ℂ) * (1 + mixedTheta X.data (X.rooms.size ν) y)) =
      (formalClock D (A.clockExpression 0) : FlagArray m n b) := by
  have hA : (mixedLeadCoeff A : ℝ) ≠ 0 := (mixedLeadCoeff_pos A).ne'
  have hanalO : AnalyticAt ℝ (fun t => ((clockOrdinaryPart (A.clockExpression 0) t : ℝ) : ℂ)) b :=
    (Complex.ofRealCLM.analyticAt _).comp (mlb_analyticAt_clockOrdinaryPart (A.clockExpression 0))
  have hagreeO : ∀ᶠ t in nhds b, (X.data.clock 0).value (complexify t) =
      ((clockOrdinaryPart (A.clockExpression 0) t : ℝ) : ℂ) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds b X.extension.radius_positive)
      (fun t ht => (X.data.clock 0).real_agreement t ht)
  have hfunO : (fun t => (mixedLeadCoeff A : ℂ) * (X.data.clock 0).value (complexify t)) =ᶠ[nhds b]
      (fun t => (mixedLeadCoeff A : ℂ) * ((clockOrdinaryPart (A.clockExpression 0) t : ℝ) : ℂ)) := by
    filter_upwards [hagreeO] with t ht
    rw [ht]
  have hO : (flagConstant m (fun t => (mixedLeadCoeff A : ℂ) * (X.data.clock 0).value (complexify t)) :
      FlagArray m n b) = flagConstant m (fun _ => (mixedLeadCoeff A : ℂ)) *
        flagConstant m (fun t => ((clockOrdinaryPart (A.clockExpression 0) t : ℝ) : ℂ)) := by
    rw [mlb_flagConstant_congr hfunO,
      mlb_flagConstant_mul (analyticAt_const : AnalyticAt ℝ (fun _ : Space n => (mixedLeadCoeff A : ℂ)) b)
        hanalO]
  -- the per-slot identities of the ratio terms
  have hT : ∀ l : Fin m, formalScale D (mixedLeadNode A) *
      (flagConstant m (fun _ => (mixedLeadCoeff A : ℂ) * (mixedRatioCoeff A l : ℂ)) *
        (X.rooms.presentation ν hν).flagEvaluation (fun y => y.1 ⟨X.rooms.size ν + 2 + l.val, hlt l⟩)) =
      (if l = mixedLeadNode A then 0 else
        flagConstant m (fun _ => ((clockCoefficients (A.clockExpression 0) l : ℝ) : ℂ)) * formalScale D l) := by
    intro l
    by_cases hl : l = mixedLeadNode A
    · subst hl
      simp [mixedRatioCoeff, mlb_flagConstant_zero]
    · have hcl : (mixedLeadCoeff A : ℂ) * (mixedRatioCoeff A l : ℂ) =
          ((clockCoefficients (A.clockExpression 0) l : ℝ) : ℂ) := by
        rw [mlb_clockCoefficients_first, mixedRatioCoeff, if_neg hl]
        have hA' : (mixedLeadCoeff A : ℂ) ≠ 0 := by exact_mod_cast hA
        push_cast
        field_simp
      rw [show (fun _ : Space n => (mixedLeadCoeff A : ℂ) * (mixedRatioCoeff A l : ℂ)) =
          fun _ => ((clockCoefficients (A.clockExpression 0) l : ℝ) : ℂ) from funext fun _ => hcl]
      simp only [hl, if_false]
      by_cases hw : (mixedPrimary A).coefficient l = 0
      · have hc0 : clockCoefficients (A.clockExpression 0) l = 0 := by
          rw [mlb_clockCoefficients_first, hw]
        rw [hc0]
        simp [mlb_flagConstant_zero]
      · rw [mlb_slot_ratio X ν hν l ⟨hl, hw⟩ (hlt l), mul_left_comm, mlb_formalScale_ratio]
  have hci : (clockCoefficients (A.clockExpression 0) (mixedLeadNode A) : ℝ) = mixedLeadCoeff A := by
    rw [mlb_clockCoefficients_first]
    rfl
  have hZ : formalScale D (mixedLeadNode A) *
      ((flagConstant m (fun _ => (mixedLeadCoeff A : ℂ)) *
          flagConstant m (fun t => ((clockOrdinaryPart (A.clockExpression 0) t : ℝ) : ℂ))) *
        (flagMonomial m (F.coefficient (mixedLeadNode A)) *
          flagConstant m (fun t => (((Real.exp (-(D.background t (mixedLeadNode A))) : ℝ) : ℂ) /
            (mixedLeadCoeff A : ℂ)))) ) =
      flagConstant m (fun t => ((clockOrdinaryPart (A.clockExpression 0) t : ℝ) : ℂ)) := by
    have hh := mlb_formalScale_h0 (D := D) (mixedLeadNode A) (mixedLeadCoeff A) hA
    linear_combination (flagConstant m (fun t => ((clockOrdinaryPart (A.clockExpression 0) t : ℝ) : ℂ)) :
      FlagArray m n b) * hh
  have hsplit : ∀ f : Fin m → FlagArray m n b,
      ∑ l : Fin m, (if l = mixedLeadNode A then 0 else f l) = ∑ j, f j - f (mixedLeadNode A) := by
    intro f
    have h1 : ∀ l, (if l = mixedLeadNode A then 0 else f l) =
        f l - (if l = mixedLeadNode A then f l else 0) := fun l => by
      split_ifs <;> simp
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [mlb_G_decomp X ν hν hb hlt hlt0, mlb_slot_h0 X ν hν hpos hlt0, hO, mlb_formalClock_eq, mul_add,
    mul_add, Finset.mul_sum, Finset.sum_congr rfl (fun l _ => hT l), hZ, hsplit]
  have hfi : flagConstant m (fun _ => ((clockCoefficients (A.clockExpression 0) (mixedLeadNode A) : ℝ) : ℂ)) *
      formalScale D (mixedLeadNode A) = flagConstant m (fun _ => (mixedLeadCoeff A : ℂ)) *
        formalScale D (mixedLeadNode A) := by
    rw [hci]
  rw [hfi]
  ring

/-- A product neighbourhood of the base point inside an open set of small arguments and ordinary inputs. -/
private theorem mlb_prod_nhd {p : ℕ} {U : Set ((Fin p → ℂ) × ComplexSpace n)} (hU : IsOpen U)
    (h0 : ((0 : Fin p → ℂ), complexify b) ∈ U) :
    ∃ (ρ : ℝ) (V : Set (ComplexSpace n)), 0 < ρ ∧ IsOpen V ∧ complexify b ∈ V ∧
      Metric.ball (0 : Fin p → ℂ) ρ ×ˢ V ⊆ U := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds h0)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hu
  have hcv : complexify b ∈ interior v := mem_interior_iff_mem_nhds.mpr hv
  exact ⟨ρ, interior v, hρ, isOpen_interior, hcv,
    (Set.prod_mono hball interior_subset).trans huv⟩

/-- The correction `1 + Θ` of the charge room is analytic there. -/
private theorem mlb_theta_analyticOn {E : FlagChartExtension D} (Y : MixedChartData A E) (P : ℕ)
    (G : MixedTreeCoefficients S) (c₀ ρ Hb : ℝ) :
    AnalyticOnNhd ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n => 1 + mixedTheta Y P y)
      (mixedRoom G Y c₀ P ρ Hb) := by
  intro y hy
  have hdom : y.2 ∈ (Y.clock 0).domain := hy.1.1.1.2
  have hval : AnalyticAt ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n => (Y.clock 0).value y.2) y :=
    ((Y.clock 0).analytic y.2 hdom).comp analyticAt_snd
  have hcoord : ∀ t : Fin (P + m + 2), AnalyticAt ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n => y.1 t) y :=
    fun t => analyticAt_pi_iff.mp analyticAt_fst t
  have hsumfin : ∀ (s : Finset (Fin m)),
      AnalyticAt ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n =>
        ∑ l ∈ s, (mixedRatioCoeff A l : ℂ) * y.1 ⟨P + 2 + l.val, by omega⟩) y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using analyticAt_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (analyticAt_const.mul (hcoord _)).add ih
  have hθ : AnalyticAt ℂ (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n => mixedTheta Y P y) y := by
    unfold mixedTheta
    exact (hsumfin Finset.univ).add (hval.mul (hcoord _))
  exact analyticAt_const.add hθ

/-- On the charge room the correction `1 + Θ` does not vanish. -/
private theorem mlb_theta_ne_zero {E : FlagChartExtension D} (Y : MixedChartData A E) (P : ℕ)
    (G : MixedTreeCoefficients S) (c₀ ρ Hb : ℝ)
    (y : (Fin (P + m + 2) → ℂ) × ComplexSpace n) (hy : y ∈ mixedRoom G Y c₀ P ρ Hb) :
    (1 + mixedTheta Y P y) ≠ 0 := by
  intro h
  have h1 : mixedTheta Y P y = -1 := by linear_combination h
  have hn := hy.2.2.1
  rw [h1, norm_neg, norm_one] at hn
  norm_num at hn

/-- A coefficient germ of a function of the small arguments only sees the function near the zero slice. -/
private theorem mlb_smallCoeffGerm_congr {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) {F₁ F₂ : (Fin P.count → ℂ) × ComplexSpace n → ℂ} {ρ : ℝ}
    {V : Set (ComplexSpace n)} (hρ : 0 < ρ) (hV : IsOpen V) (hb : complexify b ∈ V)
    (hF : ∀ y ∈ Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V, F₁ y = F₂ y) (β : Fin P.count → ℕ) :
    P.smallCoeffGerm F₁ β = P.smallCoeffGerm F₂ β := by
  unfold FlagPresentation.smallCoeffGerm
  apply mlb_germ_congr
  have hcont : Continuous (complexify : Space n → ComplexSpace n) := by
    unfold complexify
    fun_prop
  have hev : ∀ᶠ t in nhds b, complexify t ∈ V :=
    hcont.continuousAt.eventually_mem (hV.mem_nhds hb)
  have hU : IsOpen (Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V) :=
    Metric.isOpen_ball.prod hV
  filter_upwards [hev] with t ht
  have hmem : ((0 : Fin P.count → ℂ), complexify t) ∈ Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V :=
    Set.mk_mem_prod (Metric.mem_ball_self hρ) ht
  have heq : F₁ =ᶠ[nhds ((0 : Fin P.count → ℂ), complexify t)] F₂ :=
    Filter.eventually_of_mem (hU.mem_nhds hmem) hF
  unfold smallTaylorCoeff
  rw [(heq.iteratedFDeriv ℂ (multiIndexList β).length).eq_of_nhds]

/-- The flag evaluation only sees the function on a neighbourhood of the zero slice. -/
private theorem mlb_flagEvaluation_congr {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) {F₁ F₂ : (Fin P.count → ℂ) × ComplexSpace n → ℂ} {ρ : ℝ}
    {V : Set (ComplexSpace n)} (hρ : 0 < ρ) (hV : IsOpen V) (hb : complexify b ∈ V)
    (hF : ∀ y ∈ Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V, F₁ y = F₂ y) :
    P.flagEvaluation F₁ = P.flagEvaluation F₂ := by
  unfold FlagPresentation.flagEvaluation
  congr 1
  funext ν
  refine finsum_congr fun β => ?_
  rw [mlb_smallCoeffGerm_congr P hρ hV hb hF β]

/-- Products of a small-analytic function and its local reciprocal have flag evaluations with product one. -/
private theorem mlb_flag_inv_mul {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g)
    (hfg : ∃ (ρ : ℝ) (V : Set (ComplexSpace n)), 0 < ρ ∧ IsOpen V ∧ complexify b ∈ V ∧
      ∀ y ∈ Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V, f y * g y = 1) :
    P.flagEvaluation f * P.flagEvaluation g = 1 := by
  obtain ⟨ρ, V, hρ, hV, hb, hfg'⟩ := hfg
  rw [← P.flagEvaluation_mul hf hg,
    mlb_flagEvaluation_congr (F₁ := fun y => f y * g y) (F₂ := fun _ => (1 : ℂ)) P hρ hV hb hfg',
    mlb_flagEval_const P 1, mlb_flagConstant_one]

/-- The correction `1 + Θ` of the charge room is small analytic, and so is its reciprocal. -/
private theorem mlb_theta_SA (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (hC : (mixedTreeSize G).Compatible C) :
    (X.rooms.presentation ν hν).SmallAnalytic (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
      ComplexSpace n => 1 + mixedTheta X.data (X.rooms.size ν) y) :=
  mlb_smallAnalytic_of_open _ (X.rooms.room_open ν)
    (mlb_zero_mem_room X hC _ _ (X.rooms.radius_pos ν))
    (mlb_theta_analyticOn X.data (X.rooms.size ν) G c₀ _ _)

/-- The reciprocal of `1 + Θ` is small analytic on the charge room. -/
private theorem mlb_theta_inv_SA (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (hC : (mixedTreeSize G).Compatible C) :
    (X.rooms.presentation ν hν).SmallAnalytic (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
      ComplexSpace n => (1 + mixedTheta X.data (X.rooms.size ν) y)⁻¹) :=
  mlb_smallAnalytic_of_open _ (X.rooms.room_open ν)
    (mlb_zero_mem_room X hC _ _ (X.rooms.radius_pos ν))
    (fun y hy => (mlb_theta_analyticOn X.data (X.rooms.size ν) G c₀ _ _ y hy).inv
      (mlb_theta_ne_zero X.data (X.rooms.size ν) G c₀ _ _ y hy))

/-- Sketch (b), H2: the flag evaluations of `1 + Θ` and of its reciprocal multiply to one. -/
private theorem mlb_theta_pair (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (hC : (mixedTreeSize G).Compatible C) :
    (X.rooms.presentation ν hν).flagEvaluation (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
        ComplexSpace n => 1 + mixedTheta X.data (X.rooms.size ν) y) *
      (X.rooms.presentation ν hν).flagEvaluation (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
        ComplexSpace n => (1 + mixedTheta X.data (X.rooms.size ν) y)⁻¹) = 1 := by
  have h0 := mlb_zero_mem_room X hC (X.rooms.size ν) (X.rooms.radius ν) (X.rooms.radius_pos ν)
  obtain ⟨ρ, V, hρ, hV, hb, hsub⟩ := mlb_prod_nhd (X.rooms.room_open ν) h0
  refine mlb_flag_inv_mul _ (mlb_theta_SA X ν hν hC) (mlb_theta_inv_SA X ν hν hC)
    ⟨ρ, V, hρ, hV, hb, fun y hy => ?_⟩
  exact mul_inv_cancel₀ (mlb_theta_ne_zero X.data (X.rooms.size ν) G c₀ _ _ y (hsub hy))

/-- Sketch (b), H2: the leading formal clock times the flag evaluation of `h₀ (1+Θ)⁻¹` is one. -/
private theorem mlb_clock_mul_inv (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (hpos : ν ≠ 0) (hC : (mixedTreeSize G).Compatible C)
    (hlt : ∀ l : Fin m, X.rooms.size ν + 2 + l.val < X.rooms.size ν + m + 2)
    (hlt0 : X.rooms.size ν + 1 < X.rooms.size ν + m + 2)
    (hb : complexify b ∈ (X.rooms.presentation ν hν).ordinaryDomain) :
    (formalClock D (A.clockExpression 0) : FlagArray m n b) *
      (X.rooms.presentation ν hν).flagEvaluation (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
        ComplexSpace n => y.1 ⟨X.rooms.size ν + 1, hlt0⟩ * (1 + mixedTheta X.data (X.rooms.size ν) y)⁻¹) = 1 := by
  have hA : (mixedLeadCoeff A : ℝ) ≠ 0 := (mixedLeadCoeff_pos A).ne'
  have hθ := mlb_theta_pair X ν hν hC
  have hunit := IsUnit.of_mul_eq_one _ hθ
  have hH1 := mlb_formalClock_G X ν hν hpos hlt hlt0 hb
  have hG := mlb_flagEval_scale (X.rooms.presentation ν hν) (mixedLeadCoeff A : ℂ)
    (mlb_theta_SA X ν hν hC)
  have hw := (X.rooms.presentation ν hν).flagEvaluation_mul
    (mlb_sa_coord (X.rooms.presentation ν hν) ⟨X.rooms.size ν + 1, hlt0⟩) (mlb_theta_inv_SA X ν hν hC)
  have h0 := mlb_slot_h0 X ν hν hpos hlt0
  have hS0 := mlb_formalScale_h0 (D := D) (mixedLeadNode A) (mixedLeadCoeff A) hA
  rw [← hH1, hG, hw, h0]
  linear_combination (((X.rooms.presentation ν hν).flagEvaluation (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
      ComplexSpace n => 1 + mixedTheta X.data (X.rooms.size ν) y)) *
    ((X.rooms.presentation ν hν).flagEvaluation (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
      ComplexSpace n => (1 + mixedTheta X.data (X.rooms.size ν) y)⁻¹))) * hS0 + hθ

/-- Sketch (b), H2: the ring inverse of the leading formal clock is the flag evaluation of `h₀ (1+Θ)⁻¹`. -/
private theorem mlb_inv_clock0 (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (hpos : ν ≠ 0) (hC : (mixedTreeSize G).Compatible C)
    (hlt : ∀ l : Fin m, X.rooms.size ν + 2 + l.val < X.rooms.size ν + m + 2)
    (hlt0 : X.rooms.size ν + 1 < X.rooms.size ν + m + 2)
    (hb : complexify b ∈ (X.rooms.presentation ν hν).ordinaryDomain) :
    Ring.inverse (formalClock D (A.clockExpression 0) : FlagArray m n b) =
      (X.rooms.presentation ν hν).flagEvaluation (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
        ComplexSpace n => y.1 ⟨X.rooms.size ν + 1, hlt0⟩ * (1 + mixedTheta X.data (X.rooms.size ν) y)⁻¹) := by
  have hA : (mixedLeadCoeff A : ℝ) ≠ 0 := (mixedLeadCoeff_pos A).ne'
  have hθ := mlb_theta_pair X ν hν hC
  have hunit := IsUnit.of_mul_eq_one _ hθ
  have hH1 := mlb_formalClock_G X ν hν hpos hlt hlt0 hb
  have hG := mlb_flagEval_scale (X.rooms.presentation ν hν) (mixedLeadCoeff A : ℂ)
    (mlb_theta_SA X ν hν hC)
  have hw := (X.rooms.presentation ν hν).flagEvaluation_mul
    (mlb_sa_coord (X.rooms.presentation ν hν) ⟨X.rooms.size ν + 1, hlt0⟩) (mlb_theta_inv_SA X ν hν hC)
  have h0 := mlb_slot_h0 X ν hν hpos hlt0
  have hS0 := mlb_formalScale_h0 (D := D) (mixedLeadNode A) (mixedLeadCoeff A) hA
  have hcw := mlb_clock_mul_inv X ν hν hpos hC hlt hlt0 hb
  have hunitc := IsUnit.of_mul_eq_one _ hcw
  calc Ring.inverse (formalClock D (A.clockExpression 0) : FlagArray m n b)
      = Ring.inverse (formalClock D (A.clockExpression 0) : FlagArray m n b) *
          ((formalClock D (A.clockExpression 0) : FlagArray m n b) * _) := by rw [hcw, mul_one]
    _ = _ := by
      rw [← mul_assoc, Ring.inverse_mul_cancel _ hunitc, one_mul]

/-- Sketch (b), H3a: the formal array of a mixed monomial with no second-clock, detuning powers, at
the charge `ν` of its first clock and rate: the exponential of the first clock at `ν` times the
constant `exp(-ρ₁ H)` of the ordinary detuning, times the clock-zero powers. -/
private theorem mlb_monomial_formal (μ : MixedMonomial) (ν : ℝ) (c₀ : ℝ)
    (hν : μ.rate 0 + c₀ * μ.rate 1 = ν) (hcl1 : μ.clockPower 1 = 0) (hin1 : μ.inversePower 1 = 0)
    (hdet : μ.detuningPower = 0) (hdet' : μ.inverseDetuningPower = 0)
    (hprop : clockCoefficients (A.clockExpression 1) = c₀ • clockCoefficients (A.clockExpression 0)) :
    (mixedMonomialArray A μ : FlagArray m n b) =
      formalDecayRate D (A.clockExpression 0) ν *
        flagConstant m (fun t => ((Real.exp (-(μ.rate 1 * (clockOrdinaryPart (A.clockExpression 1) t -
          c₀ * clockOrdinaryPart (A.clockExpression 0) t))) : ℝ) : ℂ)) *
        (formalClock D (A.clockExpression 0) ^ μ.clockPower 0 *
          Ring.inverse (formalClock D (A.clockExpression 0)) ^ μ.inversePower 0) := by
  have hmul := mlb_formalDecayRate_mul (A.clockExpression 0) (μ.rate 0) (c₀ * μ.rate 1)
  have hkey : (formalDecayRate D (A.clockExpression 0) (μ.rate 0) : FlagArray m n b) *
      formalDecayRate D (A.clockExpression 0) (c₀ * μ.rate 1) = formalDecayRate D (A.clockExpression 0) ν := by
    rw [hmul, hν]
  unfold mixedMonomialArray
  rw [hcl1, hin1, hdet, hdet', pow_zero, pow_zero, pow_zero, pow_zero, mul_one, mul_one, mul_one, mul_one,
    mlb_formalDecayRate_clock1 c₀ hprop (μ.rate 1)]
  linear_combination (flagConstant m (fun t => ((Real.exp (-(μ.rate 1 * (clockOrdinaryPart (A.clockExpression 1) t -
          c₀ * clockOrdinaryPart (A.clockExpression 0) t))) : ℝ) : ℂ)) *
        (formalClock D (A.clockExpression 0) ^ μ.clockPower 0 *
          Ring.inverse (formalClock D (A.clockExpression 0)) ^ μ.inversePower 0)) * hkey

/-- Powers of small-analytic functions are small analytic. -/
private theorem mlb_sa_pow {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hf : P.SmallAnalytic f)
    (k : ℕ) : P.SmallAnalytic (fun y => f y ^ k) := by
  induction k with
  | zero => simpa using mlb_sa_const P 1
  | succ k ih =>
    have h := mlb_sa_mul P ih hf
    simpa only [pow_succ] using h

/-- The flag evaluation of a power is the power of the flag evaluation. -/
private theorem mlb_flagEval_pow {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hf : P.SmallAnalytic f)
    (k : ℕ) : P.flagEvaluation (fun y => f y ^ k) = (P.flagEvaluation f) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    rw [mlb_flagEval_const P 1, mlb_flagConstant_one]
  | succ k ih =>
    simp only [pow_succ]
    rw [P.flagEvaluation_mul (mlb_sa_pow P hf k) hf, ih]

/-- Sketch (b), H3b ingredient: the flag evaluation of the exponential of the complex detuning is the
flag constant of the real exponential of the ordinary detuning `o₁ - c₀ o₀`. -/
private theorem mlb_detuning_flag (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) (r : ℝ)
    (hb : complexify b ∈ X.data.ordinaryDomain) :
    (X.rooms.presentation ν hν).flagEvaluation
        (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) × ComplexSpace n =>
          Complex.exp (-((r : ℂ)) * mixedDetuning X.data c₀ y.2)) =
      flagConstant m (fun t => ((Real.exp (-(r * (clockOrdinaryPart (A.clockExpression 1) t - c₀ * clockOrdinaryPart (A.clockExpression 0) t))) : ℝ) : ℂ)) := by
  have hanal : AnalyticOnNhd ℂ (fun w => Complex.exp (-((r : ℂ)) * mixedDetuning X.data c₀ w))
      X.data.ordinaryDomain := by
    intro w hw
    have h1 : AnalyticAt ℂ (fun w => (X.data.clock 1).value w) w :=
      (X.data.clock 1).analytic w hw.1.2
    have h0 : AnalyticAt ℂ (fun w => (X.data.clock 0).value w) w :=
      (X.data.clock 0).analytic w hw.1.1.2
    have hd : AnalyticAt ℂ (fun w => mixedDetuning X.data c₀ w) w := by
      unfold mixedDetuning
      exact h1.sub (analyticAt_const.mul h0)
    exact (analyticAt_const.mul hd).cexp
  rw [FlagPresentation.flagEvaluation_ordinary _ (isOpen_mixedChartData_ordinaryDomain X.data) hb hanal]
  have hagree : ∀ᶠ t in nhds b, Complex.exp (-((r : ℂ)) * mixedDetuning X.data c₀ (complexify t)) =
      ((Real.exp (-(r * (clockOrdinaryPart (A.clockExpression 1) t - c₀ * clockOrdinaryPart (A.clockExpression 0) t))) : ℝ) : ℂ) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds b X.extension.radius_positive) (fun t ht => by
      unfold mixedDetuning
      rw [(X.data.clock 1).real_agreement t ht, (X.data.clock 0).real_agreement t ht,
        Complex.ofReal_exp]
      congr 1
      push_cast
      ring)
  exact mlb_flagConstant_congr hagree

/-- Powers of a clock and of its reciprocal: `c^p w^q = c^(p-q)` when `c w = 1` and `q ≤ p`. -/
private theorem mlb_pow_mul_inv (c w : FlagArray m n b) (h : c * w = 1) (p q : ℕ) (hqp : q ≤ p) :
    c ^ p * w ^ q = c ^ (p - q) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + q := ⟨p - q, by omega⟩
  rw [Nat.add_sub_cancel, pow_add, mul_assoc, ← mul_pow, h, one_pow, mul_one]

/-- Powers of a clock and of its reciprocal: `c^p w^q = w^(q-p)` when `c w = 1` and `p ≤ q`. -/
private theorem mlb_pow_mul_inv_B (c w : FlagArray m n b) (h : c * w = 1) (p q : ℕ) (hpq : p ≤ q) :
    c ^ p * w ^ q = w ^ (q - p) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = p + k := ⟨q - p, by omega⟩
  rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow, h, one_pow, one_mul]

/-- Sketch (b), H3b, case `q ≤ p`: a monomial with clock power `p` and inverse-clock power `q` (its
clock difference `k = p - q ≤ P`) has the flag of `exp(-ρ₁ H) (A_L(1+Θ))^k Q_k`. -/
private theorem mlb_term_flag_A (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (hpos : ν ≠ 0) (hC : (mixedTreeSize G).Compatible C) (μ : MixedMonomial)
    (hrate : μ.rate 0 + c₀ * μ.rate 1 = ν) (hcl1 : μ.clockPower 1 = 0) (hin1 : μ.inversePower 1 = 0)
    (hdet : μ.detuningPower = 0) (hdet' : μ.inverseDetuningPower = 0)
    (hprop : clockCoefficients (A.clockExpression 1) = c₀ • clockCoefficients (A.clockExpression 0))
    (hqp : μ.inversePower 0 ≤ μ.clockPower 0)
    (hk : μ.clockPower 0 - μ.inversePower 0 ≤ X.rooms.size ν)
    (hlt : ∀ l : Fin m, X.rooms.size ν + 2 + l.val < X.rooms.size ν + m + 2)
    (hlt0 : X.rooms.size ν + 1 < X.rooms.size ν + m + 2)
    (hb : complexify b ∈ (X.rooms.presentation ν hν).ordinaryDomain)
    (hbX : complexify b ∈ X.data.ordinaryDomain) :
    (mixedMonomialArray A μ : FlagArray m n b) =
      (X.rooms.presentation ν hν).flagEvaluation (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
        ComplexSpace n => Complex.exp (-((μ.rate 1 : ℂ)) * mixedDetuning X.data c₀ y.2) *
          mixedClockPart X.data ν (X.rooms.size ν) μ y) := by
  have hkl : μ.clockPower 0 - μ.inversePower 0 < X.rooms.size ν + m + 2 := by omega
  have hclkpart : ∀ y : (Fin (X.rooms.presentation ν hν).count → ℂ) × ComplexSpace n,
      mixedClockPart X.data ν (X.rooms.size ν) μ y =
        ((mixedLeadCoeff A : ℂ) * (1 + mixedTheta X.data (X.rooms.size ν) y)) ^
          (μ.clockPower 0 - μ.inversePower 0) * y.1 ⟨μ.clockPower 0 - μ.inversePower 0, hkl⟩ := by
    intro y
    unfold mixedClockPart
    rw [if_neg hpos, if_pos hqp, dif_pos hk]
    rfl
  have hanal : AnalyticOnNhd ℂ (fun w => Complex.exp (-((μ.rate 1 : ℂ)) * mixedDetuning X.data c₀ w))
      X.data.ordinaryDomain := by
    intro w hw
    have h1 : AnalyticAt ℂ (fun w => (X.data.clock 1).value w) w :=
      (X.data.clock 1).analytic w hw.1.2
    have h0 : AnalyticAt ℂ (fun w => (X.data.clock 0).value w) w :=
      (X.data.clock 0).analytic w hw.1.1.2
    have hd : AnalyticAt ℂ (fun w => mixedDetuning X.data c₀ w) w := by
      unfold mixedDetuning
      exact h1.sub (analyticAt_const.mul h0)
    exact (analyticAt_const.mul hd).cexp
  have hESA := mlb_sa_ordinary (X.rooms.presentation ν hν)
    (fun w => Complex.exp (-((μ.rate 1 : ℂ)) * mixedDetuning X.data c₀ w))
    (isOpen_mixedChartData_ordinaryDomain X.data) hbX hanal
  have hθSA := mlb_theta_SA X ν hν hC
  have hPSA := mlb_sa_pow (X.rooms.presentation ν hν)
    (mlb_sa_mul _ (mlb_sa_const _ (mixedLeadCoeff A : ℂ)) hθSA) (μ.clockPower 0 - μ.inversePower 0)
  have hCSA := mlb_sa_coord (X.rooms.presentation ν hν) ⟨μ.clockPower 0 - μ.inversePower 0, hkl⟩
  have hCfun : (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) × ComplexSpace n =>
      mixedClockPart X.data ν (X.rooms.size ν) μ y) =
      fun y => ((mixedLeadCoeff A : ℂ) * (1 + mixedTheta X.data (X.rooms.size ν) y)) ^
          (μ.clockPower 0 - μ.inversePower 0) * y.1 ⟨μ.clockPower 0 - μ.inversePower 0, hkl⟩ :=
    funext hclkpart
  have hfA : (X.rooms.presentation ν hν).SmallAnalytic (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
      ComplexSpace n => (mixedLeadCoeff A : ℂ) * (1 + mixedTheta X.data (X.rooms.size ν) y)) :=
    mlb_sa_mul _ (mlb_sa_const _ (mixedLeadCoeff A : ℂ)) hθSA
  have hPSA' : (X.rooms.presentation ν hν).SmallAnalytic (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
      ComplexSpace n => ((mixedLeadCoeff A : ℂ) * (1 + mixedTheta X.data (X.rooms.size ν) y)) ^
          (μ.clockPower 0 - μ.inversePower 0)) :=
    mlb_sa_pow _ hfA _
  have hCSA' : (X.rooms.presentation ν hν).SmallAnalytic (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
      ComplexSpace n => mixedClockPart X.data ν (X.rooms.size ν) μ y) := by
    rw [hCfun]
    exact mlb_sa_mul _ hPSA' hCSA
  have hpowflag : (X.rooms.presentation ν hν).flagEvaluation (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
      ComplexSpace n => ((mixedLeadCoeff A : ℂ) * (1 + mixedTheta X.data (X.rooms.size ν) y)) ^
        (μ.clockPower 0 - μ.inversePower 0)) =
      ((X.rooms.presentation ν hν).flagEvaluation (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
        ComplexSpace n => (mixedLeadCoeff A : ℂ) * (1 + mixedTheta X.data (X.rooms.size ν) y))) ^
          (μ.clockPower 0 - μ.inversePower 0) :=
    mlb_flagEval_pow _ hfA _
  rw [mlb_monomial_formal μ ν c₀ hrate hcl1 hin1 hdet hdet' hprop,
    FlagPresentation.flagEvaluation_mul _ hESA hCSA', mlb_detuning_flag X ν hν (μ.rate 1) hbX, hCfun]
  erw [FlagPresentation.flagEvaluation_mul _ hPSA' hCSA]
  rw [hpowflag, mlb_slot_Q X ν hν hpos _ hk hkl,
    mlb_inv_clock0 X ν hν hpos hC hlt hlt0 hb,
    mlb_pow_mul_inv _ _ (mlb_clock_mul_inv X ν hν hpos hC hlt hlt0 hb) _ _ hqp,
    ← mlb_formalClock_G X ν hν hpos hlt hlt0 hb, mul_pow]
  ring

/-- Sketch (b), H3b, case `p < q`: a monomial with clock power `p < q` and inverse-clock power `q` has
the flag of `exp(-ρ₁ H) Q₀ (h₀ (1+Θ)⁻¹)^(q-p)`. -/
private theorem mlb_term_flag_B (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (hpos : ν ≠ 0) (hC : (mixedTreeSize G).Compatible C) (μ : MixedMonomial)
    (hrate : μ.rate 0 + c₀ * μ.rate 1 = ν) (hcl1 : μ.clockPower 1 = 0) (hin1 : μ.inversePower 1 = 0)
    (hdet : μ.detuningPower = 0) (hdet' : μ.inverseDetuningPower = 0)
    (hprop : clockCoefficients (A.clockExpression 1) = c₀ • clockCoefficients (A.clockExpression 0))
    (hpq : μ.clockPower 0 < μ.inversePower 0)
    (hlt : ∀ l : Fin m, X.rooms.size ν + 2 + l.val < X.rooms.size ν + m + 2)
    (hlt0 : X.rooms.size ν + 1 < X.rooms.size ν + m + 2)
    (hb : complexify b ∈ (X.rooms.presentation ν hν).ordinaryDomain)
    (hbX : complexify b ∈ X.data.ordinaryDomain) :
    (mixedMonomialArray A μ : FlagArray m n b) =
      (X.rooms.presentation ν hν).flagEvaluation (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
        ComplexSpace n => Complex.exp (-((μ.rate 1 : ℂ)) * mixedDetuning X.data c₀ y.2) *
          mixedClockPart X.data ν (X.rooms.size ν) μ y) := by
  have h00 : 0 < X.rooms.size ν + m + 2 := by omega
  have hclkpart : ∀ y : (Fin (X.rooms.presentation ν hν).count → ℂ) × ComplexSpace n,
      mixedClockPart X.data ν (X.rooms.size ν) μ y =
        y.1 ⟨0, h00⟩ * (y.1 ⟨X.rooms.size ν + 1, hlt0⟩ * (1 + mixedTheta X.data (X.rooms.size ν) y)⁻¹) ^
          (μ.inversePower 0 - μ.clockPower 0) := by
    intro y
    unfold mixedClockPart
    rw [if_neg hpos, if_neg (not_le.mpr hpq)]
    rfl
  have hanal : AnalyticOnNhd ℂ (fun w => Complex.exp (-((μ.rate 1 : ℂ)) * mixedDetuning X.data c₀ w))
      X.data.ordinaryDomain := by
    intro w hw
    have h1 : AnalyticAt ℂ (fun w => (X.data.clock 1).value w) w :=
      (X.data.clock 1).analytic w hw.1.2
    have h0 : AnalyticAt ℂ (fun w => (X.data.clock 0).value w) w :=
      (X.data.clock 0).analytic w hw.1.1.2
    have hd : AnalyticAt ℂ (fun w => mixedDetuning X.data c₀ w) w := by
      unfold mixedDetuning
      exact h1.sub (analyticAt_const.mul h0)
    exact (analyticAt_const.mul hd).cexp
  have hESA := mlb_sa_ordinary (X.rooms.presentation ν hν)
    (fun w => Complex.exp (-((μ.rate 1 : ℂ)) * mixedDetuning X.data c₀ w))
    (isOpen_mixedChartData_ordinaryDomain X.data) hbX hanal
  have hθinv := mlb_theta_inv_SA X ν hν hC
  have hfB : (X.rooms.presentation ν hν).SmallAnalytic (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
      ComplexSpace n => y.1 ⟨X.rooms.size ν + 1, hlt0⟩ * (1 + mixedTheta X.data (X.rooms.size ν) y)⁻¹) :=
    mlb_sa_mul _ (mlb_sa_coord _ _) hθinv
  have hPB : (X.rooms.presentation ν hν).SmallAnalytic (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
      ComplexSpace n => (y.1 ⟨X.rooms.size ν + 1, hlt0⟩ * (1 + mixedTheta X.data (X.rooms.size ν) y)⁻¹) ^
        (μ.inversePower 0 - μ.clockPower 0)) :=
    mlb_sa_pow _ hfB _
  have hCSA : (X.rooms.presentation ν hν).SmallAnalytic (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
      ComplexSpace n => mixedClockPart X.data ν (X.rooms.size ν) μ y) := by
    have hfun : (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) × ComplexSpace n =>
        mixedClockPart X.data ν (X.rooms.size ν) μ y) =
        fun y => y.1 ⟨0, h00⟩ * (y.1 ⟨X.rooms.size ν + 1, hlt0⟩ *
          (1 + mixedTheta X.data (X.rooms.size ν) y)⁻¹) ^ (μ.inversePower 0 - μ.clockPower 0) :=
      funext hclkpart
    rw [hfun]
    exact mlb_sa_mul _ (mlb_sa_coord _ _) hPB
  have hpowflag : (X.rooms.presentation ν hν).flagEvaluation (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
      ComplexSpace n => (y.1 ⟨X.rooms.size ν + 1, hlt0⟩ * (1 + mixedTheta X.data (X.rooms.size ν) y)⁻¹) ^
        (μ.inversePower 0 - μ.clockPower 0)) =
      ((X.rooms.presentation ν hν).flagEvaluation (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
        ComplexSpace n => y.1 ⟨X.rooms.size ν + 1, hlt0⟩ * (1 + mixedTheta X.data (X.rooms.size ν) y)⁻¹)) ^
          (μ.inversePower 0 - μ.clockPower 0) :=
    mlb_flagEval_pow _ hfB _
  have hfun2 : (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) × ComplexSpace n =>
      mixedClockPart X.data ν (X.rooms.size ν) μ y) =
      fun y => y.1 ⟨0, h00⟩ * (y.1 ⟨X.rooms.size ν + 1, hlt0⟩ *
        (1 + mixedTheta X.data (X.rooms.size ν) y)⁻¹) ^ (μ.inversePower 0 - μ.clockPower 0) :=
    funext hclkpart
  have hzeroSA := mlb_sa_coord (X.rooms.presentation ν hν) ⟨0, h00⟩
  rw [mlb_monomial_formal μ ν c₀ hrate hcl1 hin1 hdet hdet' hprop,
    FlagPresentation.flagEvaluation_mul _ hESA hCSA, mlb_detuning_flag X ν hν (μ.rate 1) hbX, hfun2]
  erw [FlagPresentation.flagEvaluation_mul _ hzeroSA hPB]
  rw [mlb_slot_Q X ν hν hpos 0 (Nat.zero_le _) (by omega), hpowflag, mlb_inv_clock0 X ν hν hpos hC hlt hlt0 hb,
    mlb_pow_mul_inv_B _ _ (mlb_clock_mul_inv X ν hν hpos hC hlt hlt0 hb) _ _ hpq.le]
  ring

/-! ### Copied analyticity chain of the comparable coefficients (complex holomorphy on the box) -/

private lemma cmpBox_open (S : MixedSpec) (rE rv rp : ℝ) :
    IsOpen (mixedCoefficientBox S rE rv rp) := by
  unfold mixedCoefficientBox
  have h1 : IsOpen {x : MixedCoefficientPoint S | ‖x.1‖ < rE} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have h2 : IsOpen {x : MixedCoefficientPoint S | ‖x.2.1‖ < rE} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
  have h3 : IsOpen {x : MixedCoefficientPoint S | ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < rv} :=
    isOpen_lt (continuous_norm.comp
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_const : Continuous fun _ : MixedCoefficientPoint S => (S.stateCenter : ℂ))))
      continuous_const
  have h4 : IsOpen {x : MixedCoefficientPoint S |
      ‖x.2.2.2 - complexify S.parameterCenter‖ < rp} :=
    isOpen_lt (continuous_norm.comp
      ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_const : Continuous fun _ : MixedCoefficientPoint S =>
          complexify S.parameterCenter)))
      continuous_const
  convert ((h1.inter h2).inter h3).inter h4 using 1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  tauto

private lemma cmpBox_mono {S : MixedSpec} {A I P A' I' P' : ℝ}
    (hA : A ≤ A') (hI : I ≤ I') (hP : P ≤ P') :
    mixedCoefficientBox S A I P ⊆ mixedCoefficientBox S A' I' P' := by
  intro x hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  exact ⟨lt_of_lt_of_le h1 hA, lt_of_lt_of_le h2 hA, lt_of_lt_of_le h3 hI, lt_of_lt_of_le h4 hP⟩

/-- The coefficient box of four input-room fractions of the tree room: the box on which the
tree weights pay their contour base once per event. -/
private def cmpBox4 {S : MixedSpec} (G : MixedTreeCoefficients S) : Set (MixedCoefficientPoint S) :=
  mixedCoefficientBox S (4 * (mixedTreeSize G).amplitude) (4 * (mixedTreeSize G).inputRadius)
    (4 * (mixedTreeSize G).parameterRadius)

/-- The four-fraction box lies in the majorant box of four tree radii. -/
private lemma cmpBox4_subset {S : MixedSpec} (G : MixedTreeCoefficients S) :
    cmpBox4 G ⊆ mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius)
      (4 * G.parameterRadius) := by
  intro x hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hfr := mixedRoomFraction_le (mixedRoomData S)
  have ha := G.amplitude_positive
  have hi := G.input_positive
  have hp := G.parameter_positive
  have ea : (mixedTreeSize G).amplitude = mixedRoomFraction (mixedRoomData S) * G.amplitude := rfl
  have ei : (mixedTreeSize G).inputRadius = mixedRoomFraction (mixedRoomData S) * G.inputRadius := rfl
  have ep : (mixedTreeSize G).parameterRadius =
      mixedRoomFraction (mixedRoomData S) * G.parameterRadius := rfl
  have h4a : 4 * (mixedRoomFraction (mixedRoomData S) * G.amplitude) ≤ 4 * G.amplitude := by
    have h : mixedRoomFraction (mixedRoomData S) * G.amplitude ≤ (1 / 32) * G.amplitude :=
      mul_le_mul_of_nonneg_right hfr ha.le
    linarith
  have h4i : 4 * (mixedRoomFraction (mixedRoomData S) * G.inputRadius) ≤ 4 * G.inputRadius := by
    have h : mixedRoomFraction (mixedRoomData S) * G.inputRadius ≤ (1 / 32) * G.inputRadius :=
      mul_le_mul_of_nonneg_right hfr hi.le
    linarith
  have h4p : 4 * (mixedRoomFraction (mixedRoomData S) * G.parameterRadius) ≤
      4 * G.parameterRadius := by
    have h : mixedRoomFraction (mixedRoomData S) * G.parameterRadius ≤ (1 / 32) * G.parameterRadius :=
      mul_le_mul_of_nonneg_right hfr hp.le
    linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem cmp_norm_complexify {q : ℕ} (v : Space q) : ‖complexify v‖ = ‖v‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm v j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify v))).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm (complexify v) j

/-! ## The weight bound on the four-fraction box -/

/-- On the box of four input-room fractions the tree weight is at most its majorant divided by
`(64 K)` to the event count, with `K` the contour base of the room data: rescaling the fast
coordinates by `64 K` lands in the majorant box and the fast degree is at least the event count. -/
private theorem cmp_weight_bound {S : MixedSpec} (G : MixedTreeCoefficients S)
    (T : OrderedMixedTree S) (x : MixedCoefficientPoint S) (hx : x ∈ cmpBox4 G) :
    ‖T.weight x‖ ≤ G.majorant T / (64 * mixedContourBase (mixedRoomData S)) ^ T.eventCount := by
  have hK1 : 1 ≤ mixedContourBase (mixedRoomData S) := one_le_mixedContourBase _
  have hfr : mixedRoomFraction (mixedRoomData S) * (64 * mixedContourBase (mixedRoomData S)) = 1 := by
    unfold mixedRoomFraction
    have : (0 : ℝ) < mixedContourBase (mixedRoomData S) := by linarith
    field_simp
  set lam : ℝ := 64 * mixedContourBase (mixedRoomData S) with hlam
  have hlampos : 0 < lam := by rw [hlam]; linarith
  set y : MixedCoefficientPoint S := ((lam : ℂ) • x.1, (lam : ℂ) • x.2.1, x.2.2.1, x.2.2.2) with hy
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hybox : y ∈ mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius)
      (4 * G.parameterRadius) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ‖(lam : ℂ) • x.1‖ < 4 * G.amplitude
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlampos]
      have hA : lam * (4 * (mixedTreeSize G).amplitude) = 4 * G.amplitude := by
        show lam * (4 * (mixedRoomFraction (mixedRoomData S) * G.amplitude)) = 4 * G.amplitude
        linear_combination (4 * G.amplitude) * hfr
      have := mul_lt_mul_of_pos_left h1 hlampos
      linarith
    · show ‖(lam : ℂ) • x.2.1‖ < 4 * G.amplitude
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlampos]
      have hA : lam * (4 * (mixedTreeSize G).amplitude) = 4 * G.amplitude := by
        show lam * (4 * (mixedRoomFraction (mixedRoomData S) * G.amplitude)) = 4 * G.amplitude
        linear_combination (4 * G.amplitude) * hfr
      have := mul_lt_mul_of_pos_left h2 hlampos
      linarith
    · show ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < 4 * G.inputRadius
      have : (mixedTreeSize G).inputRadius = mixedRoomFraction (mixedRoomData S) * G.inputRadius := rfl
      have := G.input_positive
      nlinarith
    · show ‖x.2.2.2 - complexify S.parameterCenter‖ < 4 * G.parameterRadius
      have : (mixedTreeSize G).parameterRadius =
          mixedRoomFraction (mixedRoomData S) * G.parameterRadius := rfl
      have := G.parameter_positive
      nlinarith
  have hws : T.weight y = (lam : ℂ) ^ (∑ p, additiveFastDegree (T.index p)) * T.weight x :=
    mixedTree_weight_scale T (lam : ℂ) x
  have hrd : T.eventCount ≤ ∑ p, additiveFastDegree (T.index p) :=
    mixedTree_eventCount_le_fastDegree T
  have hmaj := G.majorizes T y hybox
  have hfac1 : 1 ≤ (1 + 4 / S.fastLower) ^ T.eventCount := one_le_pow₀ (by
    have := S.fastLower_positive
    have : 0 ≤ 4 / S.fastLower := by positivity
    linarith)
  have hwy : ‖T.weight y‖ ≤ G.majorant T := by
    have := mul_le_mul_of_nonneg_left hfac1 (norm_nonneg (T.weight y))
    linarith
  have hpow : lam ^ T.eventCount ≤ lam ^ (∑ p, additiveFastDegree (T.index p)) :=
    pow_le_pow_right₀ (by linarith) hrd
  have hxy : ‖T.weight y‖ = lam ^ (∑ p, additiveFastDegree (T.index p)) * ‖T.weight x‖ := by
    rw [hws, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlampos]
  rw [le_div_iff₀ (by positivity)]
  have := norm_nonneg (T.weight x)
  calc ‖T.weight x‖ * lam ^ T.eventCount
      ≤ ‖T.weight x‖ * lam ^ (∑ p, additiveFastDegree (T.index p)) :=
        mul_le_mul_of_nonneg_left hpow this
    _ = ‖T.weight y‖ := by rw [hxy]; ring
    _ ≤ G.majorant T := hwy

/-! ## Normally convergent series of holomorphic functions -/

/-- A series of holomorphic functions over a countable index, with a summable bound on an open set
of a finite-dimensional complex space, has a holomorphic sum. -/
private theorem cmp_tsum_analytic {ι E : Type*} [Countable ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U)
    {f : ι → E → ℂ} (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) {b : ι → ℝ} (hbs : Summable b)
    (hb : ∀ i, ∀ z ∈ U, ‖f i z‖ ≤ b i) : AnalyticOnNhd ℂ (fun z => ∑' i, f i z) U := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let F : ℕ → E → ℂ := fun n z => if h : ∃ i, e i = n then f h.choose z else 0
  let u : ℕ → ℝ := fun n => if h : ∃ i, e i = n then b h.choose else 0
  have hF : ∀ i, F (e i) = f i := by
    intro i
    funext z
    have h : ∃ j, e j = e i := ⟨i, rfl⟩
    simp only [F, dif_pos h]
    rw [he h.choose_spec]
  have hu : ∀ i, u (e i) = b i := by
    intro i
    have h : ∃ j, e j = e i := ⟨i, rfl⟩
    simp only [u, dif_pos h]
    rw [he h.choose_spec]
  have hz : ∀ n, n ∉ Set.range e → u n = 0 := by
    intro n hn
    have h : ¬ ∃ i, e i = n := fun ⟨i, hi⟩ => hn ⟨i, hi⟩
    simp only [u, dif_neg h]
  have hsum : Summable u := by
    refine (he.summable_iff fun n hn => hz n hn).1 ?_
    simpa [Function.comp_def, hu] using hbs
  have hFan : ∀ n, AnalyticOnNhd ℂ (F n) U := by
    intro n
    by_cases h : ∃ i, e i = n
    · simp only [F, dif_pos h]
      exact hf _
    · simp only [F, dif_neg h]
      exact analyticOnNhd_const
  have hbnd : ∀ n, ∀ z ∈ U, ‖F n z‖ ≤ u n := by
    intro n z hzU
    by_cases h : ∃ i, e i = n
    · obtain ⟨i, rfl⟩ := h
      rw [hF i, hu i]
      exact hb i z hzU
    · simp [F, u, h]
  have han := analyticOnNhd_tsum_of_bound hU hFan hsum hbnd
  have heq : (fun z => ∑' n, F n z) = fun z => ∑' i, f i z := by
    funext z
    have hsupp : Function.support (fun n => F n z) ⊆ Set.range e := by
      intro n hn
      by_contra hcon
      apply hn
      have hnot : ¬ ∃ i, e i = n := fun ⟨i, hi⟩ => hcon ⟨i, hi⟩
      simp only [F, dif_neg hnot]
    have key := he.tsum_eq hsupp
    simp only [hF] at key
    exact key.symm
  rw [← heq]
  exact han

/-! ## The tree sums of the cluster coefficients -/

/-- The weight-times-cluster product of one tree is bounded by the tree majorant divided by the
event factorial, times a fixed factor. -/
private theorem cmp_clusterProduct {S : MixedSpec} (G : MixedTreeCoefficients S)
    (T : OrderedMixedTree S) {c₀ ν : ℝ} (q : ℕ) {K₁ ρ₀ : ℝ} (hK₁ : 0 ≤ K₁) (hρ₀ : 0 < ρ₀)
    (x : MixedCoefficientPoint S) (hx : x ∈ cmpBox4 G) (H : ℂ)
    (hH : ‖mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
      K₁ * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
        (T.eventCount.factorial : ℝ)) / ρ₀ ^ q) :
    ‖T.weight x * mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
      K₁ * mixedContourBase (mixedRoomData S) / ρ₀ ^ q *
        (G.majorant T / (T.eventCount.factorial : ℝ)) := by
  have hw := cmp_weight_bound G T x hx
  have hK1 : 1 ≤ mixedContourBase (mixedRoomData S) := one_le_mixedContourBase _
  have hfac : (0 : ℝ) < T.eventCount.factorial := by exact_mod_cast Nat.factorial_pos _
  have hmaj := G.majorant_nonnegative T
  rw [norm_mul]
  set K := mixedContourBase (mixedRoomData S) with hK
  calc ‖T.weight x‖ * ‖mixedClusterCoefficient T.cost c₀ ν q H‖
      ≤ (G.majorant T / (64 * K) ^ T.eventCount) *
          (K₁ * (K ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) / ρ₀ ^ q) :=
        mul_le_mul hw hH (norm_nonneg _) (by positivity)
    _ = K₁ * K / ρ₀ ^ q * (G.majorant T / (T.eventCount.factorial : ℝ)) *
          (K / (64 * K)) ^ T.eventCount := by
        rw [div_pow]
        field_simp
        ring
    _ ≤ K₁ * K / ρ₀ ^ q * (G.majorant T / (T.eventCount.factorial : ℝ)) := by
        have hle : (K / (64 * K)) ^ T.eventCount ≤ 1 :=
          pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; linarith)
        have hnn : 0 ≤ K₁ * K / ρ₀ ^ q * (G.majorant T / (T.eventCount.factorial : ℝ)) := by
          positivity
        nlinarith

/-- Analyticity of the tree sum defining a comparable cluster coefficient, on the four-fraction
coefficient box and in every value of the complex detuning: for each point of the box the contour
base gives a detuning ball around zero containing that value, and the tree majorant sums there. -/
private theorem cmp_cluster_analytic {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (G : MixedTreeCoefficients S) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (ν : ℝ) (hν : 0 ≤ ν) (a q : ℕ) :
    AnalyticOnNhd ℂ (fun z : MixedCoefficientPoint S × ℂ =>
      mixedTreeClusterSum c₀ ν a q z.1 z.2) (cmpBox4 G ×ˢ univ) := by
  classical
  intro z₀ hz₀
  obtain ⟨hz₀box, -⟩ := hz₀
  set Hb : ℝ := ‖z₀.2‖ + 1 with hHb
  have hHbpos : 0 < Hb := by rw [hHb]; positivity
  have hz₀ball : z₀.2 ∈ Metric.ball (0 : ℂ) Hb := by
    rw [mem_ball_zero_iff, hHb]; linarith
  obtain ⟨-, hcl, -⟩ := mixedContourBase_spec (mixedRoomData S) S rfl c₀ hc₀ hrates hfast
  obtain ⟨ρ, K₁, hρ, hK₁, hT⟩ := hcl ν hν Hb hHbpos
  set K := mixedContourBase (mixedRoomData S) with hK
  have hK0 : (0 : ℝ) ≤ K := by rw [hK]; linarith [one_le_mixedContourBase (mixedRoomData S)]
  set U : Set (MixedCoefficientPoint S × ℂ) := cmpBox4 G ×ˢ Metric.ball (0 : ℂ) Hb with hUdef
  have hU : IsOpen U := (cmpBox_open S _ _ _).prod Metric.isOpen_ball
  have hz₀U : z₀ ∈ U := ⟨hz₀box, hz₀ball⟩
  have hmain : AnalyticOnNhd ℂ (fun z : MixedCoefficientPoint S × ℂ =>
      ∑' T : OrderedMixedTree S,
        (if ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1 then
          T.weight z.1 * mixedClusterCoefficient T.cost c₀ ν q z.2 else 0)) U := by
    refine cmp_tsum_analytic (b := fun T : OrderedMixedTree S =>
      K₁ * K / ρ ^ q * (G.majorant T / (T.eventCount.factorial : ℝ))) hU ?_ ?_ ?_
    · intro T
      by_cases hc : ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1
      · simp only [if_pos hc]
        have hw : AnalyticOnNhd ℂ (fun z : MixedCoefficientPoint S × ℂ => T.weight z.1) U :=
          (G.analytic T).comp analyticOnNhd_fst (fun z hz => cmpBox4_subset G hz.1)
        have hcf : AnalyticOnNhd ℂ
            (fun z : MixedCoefficientPoint S × ℂ => mixedClusterCoefficient T.cost c₀ ν q z.2) U :=
          (hT T hc.1 q).1.comp analyticOnNhd_snd (fun z hz => hz.2)
        exact hw.mul hcf
      · simp only [if_neg hc]
        exact analyticOnNhd_const
    · exact G.summable.mul_left _
    · intro T z hz
      by_cases hc : ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1
      · simp only [if_pos hc]
        exact cmp_clusterProduct G T q hK₁ hρ z.1 hz.1 z.2 ((hT T hc.1 q).2 z.2 hz.2)
      · simp only [if_neg hc, norm_zero]
        exact mul_nonneg (div_nonneg (mul_nonneg hK₁ hK0) (pow_nonneg hρ.le q))
          (div_nonneg (G.majorant_nonnegative T) (by exact_mod_cast (Nat.factorial_pos _).le))
  have hfun : (fun z : MixedCoefficientPoint S × ℂ =>
      ∑' T : OrderedMixedTree S,
        (if ν ∈ mixedMainCharges T.cost c₀ ∧ (mixedCollisionCluster T.cost c₀ ν).card = a + 1 then
          T.weight z.1 * mixedClusterCoefficient T.cost c₀ ν q z.2 else 0)) =
      fun z : MixedCoefficientPoint S × ℂ => mixedTreeClusterSum c₀ ν a q z.1 z.2 := by
    funext z
    simp only [mixedTreeClusterSum]
  rw [hfun] at hmain
  exact hmain z₀ hz₀U

/-! ## The joint coefficient function of a recipe -/

/-- The state coordinate of a coefficient point. -/
private def cmpStateProj (S : MixedSpec) : MixedCoefficientPoint S →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
    ((ContinuousLinearMap.snd ℂ (ComplexSpace S.right.count)
        (ℂ × ComplexSpace S.ordinaryDimension)).comp
      (ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count)
        (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension))))

private lemma cmpStateProj_apply (S : MixedSpec) (x : MixedCoefficientPoint S) :
    cmpStateProj S x = x.2.2.1 := by
  rcases x with ⟨_e, _d, _z, _η⟩
  simp [cmpStateProj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']

/-- The state coordinate of a coefficient point and the two clock remainders. -/
private def cmpStateCLM (S : MixedSpec) : MixedCoefficientPoint S × ℂ × ℂ →L[ℂ] ℂ :=
  (cmpStateProj S).comp (ContinuousLinearMap.fst ℂ (MixedCoefficientPoint S) (ℂ × ℂ))

private lemma cmpStateCLM_apply (S : MixedSpec) (z : MixedCoefficientPoint S × ℂ × ℂ) :
    cmpStateCLM S z = z.1.2.2.1 := by
  rcases z with ⟨x, _oL, _oW⟩
  simp [cmpStateCLM, cmpStateProj_apply, ContinuousLinearMap.comp_apply]

/-- Complexification of a real coordinate space. -/
private def cmpComplexify (d : ℕ) : Space d →L[ℝ] ComplexSpace d :=
  ContinuousLinearMap.pi fun i =>
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj i)

/-- The coefficient point of a mixed layout argument, as a real-linear map. -/
private def cmpKernelPointMap (S : MixedSpec) :
    MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ]
      MixedCoefficientPoint S := by
  let E := Space S.left.count
  let H := Space S.right.count
  let P := Space S.ordinaryDimension
  let Tail := E × H × ℝ × P
  let TailH := H × ℝ × P
  let TailP := ℝ × P
  let tailClock : MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ]
      (ℝ × Tail) := ContinuousLinearMap.snd ℝ ℝ (ℝ × Tail)
  let tail : MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] Tail :=
    (ContinuousLinearMap.snd ℝ ℝ Tail).comp tailClock
  let left : _ →L[ℝ] E := (ContinuousLinearMap.fst ℝ E (H × ℝ × P)).comp tail
  let tailH : _ →L[ℝ] TailH := (ContinuousLinearMap.snd ℝ E TailH).comp tail
  let right : _ →L[ℝ] H := (ContinuousLinearMap.fst ℝ H TailP).comp tailH
  let tailP : _ →L[ℝ] TailP := (ContinuousLinearMap.snd ℝ H TailP).comp tailH
  let state : _ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ P).comp tailP
  let parameters : _ →L[ℝ] P := (ContinuousLinearMap.snd ℝ ℝ P).comp tailP
  exact ContinuousLinearMap.prod (cmpComplexify S.left.count |>.comp left)
    (ContinuousLinearMap.prod (cmpComplexify S.right.count |>.comp right)
      (ContinuousLinearMap.prod (Complex.ofRealCLM.comp state)
        (cmpComplexify S.ordinaryDimension |>.comp parameters)))

private theorem cmpKernelPointMap_apply {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) :
    cmpKernelPointMap S (C.layout x) = mixedKernelPoint C x := by
  rcases h : C.layout x with ⟨L, W, e, d, z, η⟩
  simp [cmpKernelPointMap, cmpComplexify, mixedKernelPoint,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, h]
  exact ⟨rfl, ⟨rfl, rfl⟩⟩

private def cmpKernelPointCLM {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) : Space a →L[ℝ] MixedCoefficientPoint S :=
  (cmpKernelPointMap S).comp C.layout.toContinuousLinearMap

private theorem cmpKernelPointCLM_apply {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) :
    cmpKernelPointCLM C x = mixedKernelPoint C x := by
  simp [cmpKernelPointCLM, cmpKernelPointMap_apply]

/-- The detuning `o_W - c₀ o_L` of a coefficient point and the two clock remainders. -/
private def cmpDetuneCLM (S : MixedSpec) (c₀ : ℝ) :
    MixedCoefficientPoint S × ℂ × ℂ →L[ℂ] MixedCoefficientPoint S × ℂ :=
  (ContinuousLinearMap.fst ℂ (MixedCoefficientPoint S) (ℂ × ℂ)).prod
    (((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
        (ContinuousLinearMap.snd ℂ (MixedCoefficientPoint S) (ℂ × ℂ))) -
      (c₀ : ℂ) • ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
        (ContinuousLinearMap.snd ℂ (MixedCoefficientPoint S) (ℂ × ℂ))))

private lemma cmpDetuneCLM_apply (S : MixedSpec) (c₀ : ℝ)
    (z : MixedCoefficientPoint S × ℂ × ℂ) :
    cmpDetuneCLM S c₀ z = (z.1, z.2.2 - (c₀ : ℂ) * z.2.1) := by
  rcases z with ⟨_x, _oL, _oW⟩
  simp [cmpDetuneCLM, ContinuousLinearMap.prod_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]

/-- The kernel point, the two clock remainders, as a real-linear map. -/
private def cmpJointPointCLM {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) : Space a × ℝ × ℝ →L[ℝ] MixedCoefficientPoint S × ℂ × ℂ :=
  ((cmpKernelPointCLM C).comp (ContinuousLinearMap.fst ℝ (Space a) (ℝ × ℝ))).prod
    ((Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ (Space a) (ℝ × ℝ)))).prod
      (Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ (Space a) (ℝ × ℝ)))))

private lemma cmpJointPointCLM_apply {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a × ℝ × ℝ) :
    cmpJointPointCLM C x = (mixedKernelPoint C x.1, (x.2.1 : ℂ), (x.2.2 : ℂ)) := by
  rcases x with ⟨xb, oL, oW⟩
  simp [cmpJointPointCLM, cmpKernelPointCLM_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply]

/-! ## Derivative slices of a holomorphic function of three variables -/

/-- The derivative of a holomorphic function in a fixed direction of the coefficient point is
holomorphic. -/
private theorem cmp_fderiv_dir_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {F : E → ℂ} (hF : AnalyticOnNhd ℂ F U) (d : E) :
    AnalyticOnNhd ℂ (fun u => fderiv ℂ F u d) U := by
  have hap : AnalyticOnNhd ℂ (ContinuousLinearMap.apply ℂ ℂ d) Set.univ :=
    (ContinuousLinearMap.apply ℂ ℂ d).analyticOnNhd _
  exact hap.comp hF.fderiv (fun _ _ => Set.mem_univ _)

/-- The coefficient-point derivative of the slice at fixed values of the two clock remainders. -/
private lemma cmp_fderiv_slice_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ × ℂ → ℂ} {z : E × ℂ × ℂ} (hF : DifferentiableAt ℂ F z) (e : E) :
    fderiv ℂ (fun y : E => F (y, z.2.1, z.2.2)) z.1 e = fderiv ℂ F z (e, 0, 0) := by
  have hι : HasFDerivAt (fun y : E => (y, z.2.1, z.2.2))
      (ContinuousLinearMap.inl ℂ E (ℂ × ℂ)) z.1 :=
    hasFDerivAt_prodMk_left z.1 (z.2.1, z.2.2)
  have hd : fderiv ℂ (fun y : E => F (y, z.2.1, z.2.2)) z.1 =
      (fderiv ℂ F z).comp (ContinuousLinearMap.inl ℂ E (ℂ × ℂ)) := by
    simpa only [Function.comp_def, hι.fderiv] using
      fderiv_comp (f := fun y : E => (y, z.2.1, z.2.2)) (x := z.1) (g := F)
        hF hι.differentiableAt
  rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  rfl

/-- The clock derivative of the slice at fixed coefficient point and second clock remainder. -/
private lemma cmp_deriv_slice_snd_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ × ℂ → ℂ} {z : E × ℂ × ℂ} (hF : DifferentiableAt ℂ F z) :
    deriv (fun s : ℂ => F (z.1, s, z.2.2)) z.2.1 = fderiv ℂ F z (0, 1, 0) := by
  have hι : HasFDerivAt (fun s : ℂ => ((z.1, (s, z.2.2)) : E × ℂ × ℂ))
      ((ContinuousLinearMap.inr ℂ E (ℂ × ℂ)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ)) z.2.1 :=
    (hasFDerivAt_prodMk_right z.1 (z.2.1, z.2.2)).comp
      (f := fun s : ℂ => ((s, z.2.2) : ℂ × ℂ)) (x := z.2.1)
      (hasFDerivAt_prodMk_left z.2.1 z.2.2)
  have hd : fderiv ℂ (fun s : ℂ => F (z.1, s, z.2.2)) z.2.1 =
      (fderiv ℂ F z).comp
        ((ContinuousLinearMap.inr ℂ E (ℂ × ℂ)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ)) := by
    simpa only [Function.comp_def, hι.fderiv] using
      fderiv_comp (f := fun s : ℂ => ((z.1, (s, z.2.2)) : E × ℂ × ℂ)) (x := z.2.1) (g := F)
        hF hι.differentiableAt
  rw [← fderiv_apply_one_eq_deriv, hd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]

/-- The second clock derivative of the slice at fixed coefficient point and first clock remainder. -/
private lemma cmp_deriv_slice_snd_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ × ℂ → ℂ} {z : E × ℂ × ℂ} (hF : DifferentiableAt ℂ F z) :
    deriv (fun s : ℂ => F (z.1, z.2.1, s)) z.2.2 = fderiv ℂ F z (0, 0, 1) := by
  have hι : HasFDerivAt (fun s : ℂ => ((z.1, (z.2.1, s)) : E × ℂ × ℂ))
      ((ContinuousLinearMap.inr ℂ E (ℂ × ℂ)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ)) z.2.2 :=
    (hasFDerivAt_prodMk_right z.1 (z.2.1, z.2.2)).comp
      (f := fun s : ℂ => ((z.2.1, s) : ℂ × ℂ)) (x := z.2.2)
      (hasFDerivAt_prodMk_right z.2.1 z.2.2)
  have hd : fderiv ℂ (fun s : ℂ => F (z.1, z.2.1, s)) z.2.2 =
      (fderiv ℂ F z).comp
        ((ContinuousLinearMap.inr ℂ E (ℂ × ℂ)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ)) := by
    simpa only [Function.comp_def, hι.fderiv] using
      fderiv_comp (f := fun s : ℂ => ((z.1, (z.2.1, s)) : E × ℂ × ℂ)) (x := z.2.2) (g := F)
        hF hι.differentiableAt
  rw [← fderiv_apply_one_eq_deriv, hd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.inr_apply]

/-- One derivative step of a jet, written on the joint coefficient function. -/
private lemma cmp_deriv_coeff {S : MixedSpec} (d : (ℂ × ℂ) × MixedCoefficientPoint S)
    (vL vW : ℝ) (R : MixedComplexRecipe S) (p : ℕ) (x : MixedCoefficientPoint S) (oL oW : ℂ) :
    (MixedComplexRecipe.derivative d vL vW R).coefficient p x oL oW =
      if p % 11 = 0 then
        fderiv ℂ (fun y => R.coefficient (p / 11) y oL oW) x d.2 +
          d.1.1 * deriv (fun s => R.coefficient (p / 11) x s oW) oL +
          d.1.2 * deriv (fun s => R.coefficient (p / 11) x oL s) oW
      else
        mixedMonomialFactor (R.monomial (p / 11)) vL vW (p % 11) *
          R.coefficient (p / 11) x oL oW :=
  rfl

/-! ## Analyticity of the jet coefficients -/

/-- The coefficient functions of a complex recipe are analytic in the coefficient point and in both
clock remainders on the four-fraction box. -/
private theorem cmp_base_coefficient_analytic {S : MixedSpec} [Countable (OrderedMixedTree S)]
    (G : MixedTreeCoefficients S) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) :
    ∀ p, AnalyticOnNhd ℂ
      (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
        (mixedComparableComplexRecipe S c₀).coefficient p z.1 z.2.1 z.2.2)
      (cmpBox4 G ×ˢ univ) := by
  classical
  intro p
  by_cases h : ∃ i, mixedComparableNumbering S c₀ i = p
  · match hidx : h.choose with
    | none =>
      have hfun : (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
          (mixedComparableComplexRecipe S c₀).coefficient p z.1 z.2.1 z.2.2) =
          fun z => z.1.2.2.1 := by
        funext z
        simp [mixedComparableComplexRecipe, dif_pos h, hidx]
      rw [hfun]
      have : AnalyticOnNhd ℂ (fun z : MixedCoefficientPoint S × ℂ × ℂ => z.1.2.2.1)
          (cmpBox4 G ×ˢ univ) := by
        refine (cmpStateCLM S).analyticOnNhd _ |>.congr (cmpBox_open S _ _ _ |>.prod isOpen_univ) ?_
        intro z _
        rw [cmpStateCLM_apply]
      exact this
    | some ⟨ν, a, q⟩ =>
      have hfun : (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
          (mixedComparableComplexRecipe S c₀).coefficient p z.1 z.2.1 z.2.2) =
          fun z => mixedTreeClusterSum c₀ (ν : ℝ) a q z.1 (z.2.2 - (c₀ : ℂ) * z.2.1) := by
        funext z
        simp [mixedComparableComplexRecipe, dif_pos h, hidx]
      rw [hfun]
      have hν0 : 0 ≤ (ν : ℝ) := by
        obtain ⟨T, hT⟩ := ν.property
        exact mixedMainCharge_nonneg hrates hc₀.le T hT
      have hcl := cmp_cluster_analytic G c₀ hc₀ hrates hfast (ν : ℝ) hν0 a q
      have hdet : AnalyticOnNhd ℂ
          (fun z : MixedCoefficientPoint S × ℂ × ℂ => (z.1, z.2.2 - (c₀ : ℂ) * z.2.1))
          (cmpBox4 G ×ˢ univ) := by
        refine (cmpDetuneCLM S c₀).analyticOnNhd _ |>.congr
          (cmpBox_open S _ _ _ |>.prod isOpen_univ) ?_
        intro z _
        rw [cmpDetuneCLM_apply]
      have hcomp := hcl.comp hdet (fun z hz => ⟨hz.1, Set.mem_univ _⟩)
      simpa only [Function.comp_def] using hcomp
  · have hfun : (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
        (mixedComparableComplexRecipe S c₀).coefficient p z.1 z.2.1 z.2.2) = fun _ => 0 := by
      funext z
      simp [mixedComparableComplexRecipe, h]
    rw [hfun]
    exact analyticOnNhd_const

/-- One derivative step preserves analyticity of the coefficient functions on the four-fraction
box: the three partial derivatives of a holomorphic function of the coefficient point and the two
clock remainders are holomorphic. -/
private theorem cmp_derivative_analytic {S : MixedSpec} (G : MixedTreeCoefficients S)
    (d : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ) (R : MixedComplexRecipe S)
    (hR : ∀ p, AnalyticOnNhd ℂ
      (fun z : MixedCoefficientPoint S × ℂ × ℂ => R.coefficient p z.1 z.2.1 z.2.2)
      (cmpBox4 G ×ˢ univ)) :
    ∀ p, AnalyticOnNhd ℂ
      (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
        (MixedComplexRecipe.derivative d vL vW R).coefficient p z.1 z.2.1 z.2.2)
      (cmpBox4 G ×ˢ univ) := by
  intro p
  set U : Set (MixedCoefficientPoint S × ℂ × ℂ) := cmpBox4 G ×ˢ univ with hUdef
  have hU : IsOpen U := (cmpBox_open S _ _ _).prod isOpen_univ
  by_cases hp : p % 11 = 0
  · have hcoef : AnalyticOnNhd ℂ
        (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
          fderiv ℂ (fun y => R.coefficient (p / 11) y z.2.1 z.2.2) z.1 d.2 +
            d.1.1 * deriv (fun s => R.coefficient (p / 11) z.1 s z.2.2) z.2.1 +
            d.1.2 * deriv (fun s => R.coefficient (p / 11) z.1 z.2.1 s) z.2.2) U := by
      have h1 : AnalyticOnNhd ℂ
          (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
            fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
              R.coefficient (p / 11) w.1 w.2.1 w.2.2) z (d.2, 0, 0)) U :=
        cmp_fderiv_dir_analytic (hR (p / 11)) (d.2, 0, 0)
      have h2 : AnalyticOnNhd ℂ
          (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
            fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
              R.coefficient (p / 11) w.1 w.2.1 w.2.2) z (0, 1, 0)) U :=
        cmp_fderiv_dir_analytic (hR (p / 11)) (0, 1, 0)
      have h3 : AnalyticOnNhd ℂ
          (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
            fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
              R.coefficient (p / 11) w.1 w.2.1 w.2.2) z (0, 0, 1)) U :=
        cmp_fderiv_dir_analytic (hR (p / 11)) (0, 0, 1)
      have hsum : AnalyticOnNhd ℂ
          (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
            fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
                R.coefficient (p / 11) w.1 w.2.1 w.2.2) z (d.2, 0, 0) +
              d.1.1 * fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
                R.coefficient (p / 11) w.1 w.2.1 w.2.2) z (0, 1, 0) +
              d.1.2 * fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
                R.coefficient (p / 11) w.1 w.2.1 w.2.2) z (0, 0, 1)) U :=
        (h1.add ((analyticOnNhd_const (v := d.1.1)).mul h2)).add
          ((analyticOnNhd_const (v := d.1.2)).mul h3)
      refine hsum.congr hU ?_
      intro z hz
      have hzG : DifferentiableAt ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
          R.coefficient (p / 11) w.1 w.2.1 w.2.2) z := (hR (p / 11) z hz).differentiableAt
      have e1 : fderiv ℂ (fun y : MixedCoefficientPoint S =>
            R.coefficient (p / 11) y z.2.1 z.2.2) z.1 d.2 =
          fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
            R.coefficient (p / 11) w.1 w.2.1 w.2.2) z (d.2, 0, 0) :=
        cmp_fderiv_slice_fst hzG d.2
      have e2 : deriv (fun s : ℂ => R.coefficient (p / 11) z.1 s z.2.2) z.2.1 =
          fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
            R.coefficient (p / 11) w.1 w.2.1 w.2.2) z (0, 1, 0) :=
        cmp_deriv_slice_snd_fst hzG
      have e3 : deriv (fun s : ℂ => R.coefficient (p / 11) z.1 z.2.1 s) z.2.2 =
          fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
            R.coefficient (p / 11) w.1 w.2.1 w.2.2) z (0, 0, 1) :=
        cmp_deriv_slice_snd_snd hzG
      simp only []
      rw [e1, e2, e3]
    refine hcoef.congr hU ?_
    intro z _
    simp only []
    rw [cmp_deriv_coeff, if_pos hp]
  · have hcoef : AnalyticOnNhd ℂ
        (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
          mixedMonomialFactor (R.monomial (p / 11)) vL vW (p % 11) *
            R.coefficient (p / 11) z.1 z.2.1 z.2.2) U :=
      (analyticOnNhd_const (v := mixedMonomialFactor (R.monomial (p / 11)) vL vW (p % 11))).mul
        (hR (p / 11))
    refine hcoef.congr hU ?_
    intro z _
    simp only []
    rw [cmp_deriv_coeff, if_neg hp]

/-- The coefficients of the comparable jet are analytic in the coefficient point and in both clock
remainders on the four-fraction box. -/
private theorem cmp_jet_coefficient_analytic {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (G : MixedTreeCoefficients S) (C : MixedCertificate K S) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (word : List (Fin a)) :
    ∀ p, AnalyticOnNhd ℂ
      (fun z : MixedCoefficientPoint S × ℂ × ℂ =>
        (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient
          p z.1 z.2.1 z.2.2)
      (cmpBox4 G ×ˢ univ) := by
  induction word with
  | nil => exact cmp_base_coefficient_analytic G c₀ hc₀ hrates hfast
  | cons j rest ih =>
      exact cmp_derivative_analytic G _ _ _ _ ih

/-! ### The complex layout of a real argument is the kernel point (K2 agreement) -/

private theorem mlb_complexify_add {d : ℕ} (x y : Space d) : complexify (x + y) = complexify x + complexify y := by
  funext j
  simp [complexify]

private theorem mlb_complexify_smul {d : ℕ} (r : ℝ) (x : Space d) :
    complexify (r • x) = (r : ℂ) • complexify x := by
  funext j
  simp [complexify]

private theorem mlb_complexify_zero {d : ℕ} : complexify (0 : Space d) = 0 := by
  funext j
  simp [complexify]

private theorem mlb_dir_add {S : MixedSpec} (v w : MixedArguments S.left.count S.right.count S.ordinaryDimension) :
    mixedDirection (v + w) = mixedDirection v + mixedDirection w := by
  obtain ⟨L, W, e, d, z, η⟩ := v
  obtain ⟨L', W', e', d', z', η'⟩ := w
  simp [mixedDirection, mlb_complexify_add, Prod.mk_add_mk]

private theorem mlb_dir_smul {S : MixedSpec} (r : ℝ) (v : MixedArguments S.left.count S.right.count S.ordinaryDimension) :
    mixedDirection (r • v) = (r : ℂ) • mixedDirection v := by
  obtain ⟨L, W, e, d, z, η⟩ := v
  simp [mixedDirection, mlb_complexify_smul, Prod.smul_mk, smul_eq_mul]

private theorem mlb_dir_zero {S : MixedSpec} :
    mixedDirection (0 : MixedArguments S.left.count S.right.count S.ordinaryDimension) = 0 := by
  simp [mixedDirection, mlb_complexify_zero]

private theorem mlb_dir_sum {S : MixedSpec} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (v : ι → MixedArguments S.left.count S.right.count S.ordinaryDimension) :
    mixedDirection (∑ i ∈ s, c i • v i) = ∑ i ∈ s, (c i : ℂ) • mixedDirection (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mlb_dir_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mlb_dir_add, mlb_dir_smul, ih]

/-- The complex layout of a real argument is the complexified direction of its layout. -/
private theorem mlb_complexLayout_real (C : MixedCertificate K S) (x : Space a) :
    mixedComplexLayout C (fun j => ((x j : ℝ) : ℂ)) = mixedDirection (C.layout x) := by
  have hx : x = ∑ j, x j • (Pi.single j 1 : Space a) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hL : C.layout x = ∑ j, x j • C.layout (Pi.single j 1) := by
    conv_lhs => rw [hx]
    rw [map_sum]
    simp only [map_smul]
  rw [hL, mlb_dir_sum]
  rfl

/-- The complex coefficient point of a real argument is the kernel point of the mixed kernel. -/
private theorem mlb_kernel_point_real (C : MixedCertificate K S) (x : Space a) :
    (mixedComplexLayout C (fun j => ((x j : ℝ) : ℂ))).2 = mixedKernelPoint C x := by
  rw [mlb_complexLayout_real]
  rfl

/-! ### Coefficient matching (K2) -/

private theorem mlb_clockOrdinary_eq {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) : clockOrdinary q = clockOrdinaryPart q := by
  cases q <;> rfl

private theorem mlb_analyticAt_fsum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*}
    (s : Finset ι) (f : ι → ComplexSpace n → E) (w : ComplexSpace n)
    (h : ∀ i ∈ s, AnalyticAt ℂ (f i) w) : AnalyticAt ℂ (fun y => ∑ i ∈ s, f i y) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The complex coefficient point of the bounded arguments is analytic on the ordinary domain. -/
private theorem mlb_layout_analytic {S : MixedSpec} (X : MixedComparableChart G c₀ word A)
    (C : MixedCertificate K S) (w : ComplexSpace n) (hw : w ∈ X.data.ordinaryDomain) :
    AnalyticAt ℂ (fun w => (mixedComplexLayout C (fun j => (X.data.bounded j).value w)).2) w := by
  have hsum := mlb_analyticAt_fsum (Finset.univ) (fun (j : Fin a) (y : ComplexSpace n) =>
      (X.data.bounded j).value y • mixedDirection (C.layout (Pi.single j 1))) w
    (fun j _ => ((X.data.bounded j).analytic w (Set.mem_iInter.mp hw.2 j)).smul analyticAt_const)
  exact analyticAt_snd.comp hsum

/-- A complex coefficient point in the four-fraction box contains the input box. -/
private theorem mlb_box_le_cmpBox4 {S : MixedSpec} (G : MixedTreeCoefficients S)
    {x : MixedCoefficientPoint S}
    (hx : x ∈ mixedCoefficientBox S (mixedTreeSize G).amplitude (mixedTreeSize G).inputRadius
      (mixedTreeSize G).parameterRadius) : x ∈ cmpBox4 G := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hA : 0 ≤ (mixedTreeSize G).amplitude := ((norm_nonneg _).trans_lt h1).le
  have hI : 0 ≤ (mixedTreeSize G).inputRadius := ((norm_nonneg _).trans_lt h3).le
  have hP : 0 ≤ (mixedTreeSize G).parameterRadius := ((norm_nonneg _).trans_lt h4).le
  exact cmpBox_mono (by linarith) (by linarith) (by linarith) ⟨h1, h2, h3, h4⟩

/-- Sketch (b), K2: the flag constant of a term of the restricted comparable recipe is the flag
evaluation of its complex coefficient function (holomorphic on the box, `cmp_jet_coefficient_analytic`),
since the complex and real coefficient points agree near the base point (`mlb_kernel_point_real`). -/
private theorem mlb_coef_flag (X : MixedComparableChart G c₀ word A) (hC : (mixedTreeSize G).Compatible C)
    (sign : Bool) (p : ℕ) (ν : ℝ) (hν : 0 ≤ ν) :
    (flagConstant m (mixedTermFunction ((MixedComplexRecipe.jet C word
        (mixedComparableComplexRecipe S c₀)).restrict C) A sign p) : FlagArray m n b) =
      (X.rooms.presentation ν hν).flagEvaluation (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
        ComplexSpace n => (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p
          (mixedComplexLayout C (fun j => (X.data.bounded j).value y.2)).2
          ((X.data.clock 0).value y.2) ((X.data.clock 1).value y.2)) := by
  have hA := cmp_jet_coefficient_analytic G C c₀ X.ratio_pos X.rates_pos X.fast_rates word p
  have hbX : complexify b ∈ X.data.ordinaryDomain := (mixedBoxRoom_open_mem X hC).2.1.1
  have hcoefb := ((mixedBoxRoom_open_mem X hC).2).2.1
  have hbox4 : (mixedComplexLayout C (fun j => (X.data.bounded j).value (complexify b))).2 ∈ cmpBox4 G :=
    mlb_box_le_cmpBox4 G hcoefb
  have hopen4 : IsOpen (cmpBox4 G) := cmpBox_open _ _ _ _
  set V : Set (ComplexSpace n) := X.data.ordinaryDomain ∩
    (fun w => (mixedComplexLayout C (fun j => (X.data.bounded j).value w)).2) ⁻¹' cmpBox4 G with hVdef
  have hVopen : IsOpen V := by
    have hcont : ContinuousOn (fun w => (mixedComplexLayout C (fun j => (X.data.bounded j).value w)).2)
        X.data.ordinaryDomain := fun w hw => (mlb_layout_analytic X C w hw).continuousAt.continuousWithinAt
    exact hcont.isOpen_inter_preimage (isOpen_mixedChartData_ordinaryDomain X.data) hopen4
  have hbV : complexify b ∈ V := ⟨hbX, hbox4⟩
  have hh : AnalyticOnNhd ℂ (fun w => (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p
      (mixedComplexLayout C (fun j => (X.data.bounded j).value w)).2
      ((X.data.clock 0).value w) ((X.data.clock 1).value w)) V := by
    intro w hw
    have hc0 : AnalyticAt ℂ (fun w => (X.data.clock 0).value w) w := (X.data.clock 0).analytic w hw.1.1.1.2
    have hc1 : AnalyticAt ℂ (fun w => (X.data.clock 1).value w) w := (X.data.clock 1).analytic w hw.1.1.2
    have hL : AnalyticAt ℂ (fun w => (mixedComplexLayout C (fun j => (X.data.bounded j).value w)).2) w :=
      mlb_layout_analytic X C w hw.1
    have hz : AnalyticAt ℂ (fun x : ComplexSpace n => ((mixedComplexLayout C (fun j => (X.data.bounded j).value x)).2,
        ((X.data.clock 0).value x, (X.data.clock 1).value x))) w := hL.prod (hc0.prod hc1)
    have hpt : ((mixedComplexLayout C (fun j => (X.data.bounded j).value w)).2,
        ((X.data.clock 0).value w, (X.data.clock 1).value w)) ∈ cmpBox4 G ×ˢ (Set.univ : Set (ℂ × ℂ)) :=
      ⟨hw.2, Set.mem_univ _⟩
    exact AnalyticAt.comp (f := fun x : ComplexSpace n => ((mixedComplexLayout C (fun j => (X.data.bounded j).value x)).2,
        ((X.data.clock 0).value x, (X.data.clock 1).value x))) (x := w)
      (hA _ hpt) hz
  have hfun : (fun t => mixedTermFunction ((MixedComplexRecipe.jet C word
        (mixedComparableComplexRecipe S c₀)).restrict C) A sign p t) =ᶠ[nhds b]
      (fun t => (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p
        (mixedComplexLayout C (fun j => (X.data.bounded j).value (complexify t))).2
        ((X.data.clock 0).value (complexify t)) ((X.data.clock 1).value (complexify t))) := by
    filter_upwards [Metric.ball_mem_nhds b X.extension.radius_positive] with t ht
    have hval : (fun j => (X.data.bounded j).value (complexify t)) =
        fun j => ((A.boundedArguments t j : ℝ) : ℂ) :=
      funext fun j => (X.data.bounded j).real_agreement t ht
    have hc0 : (X.data.clock 0).value (complexify t) =
        ((clockOrdinary (A.clockExpression 0) t : ℝ) : ℂ) := by
      rw [(X.data.clock 0).real_agreement t ht, mlb_clockOrdinary_eq]
    have hc1 : (X.data.clock 1).value (complexify t) =
        ((clockOrdinary (A.clockExpression 1) t : ℝ) : ℂ) := by
      rw [(X.data.clock 1).real_agreement t ht, mlb_clockOrdinary_eq]
    show (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p
        (mixedKernelPoint C (A.boundedArguments t)) ((clockOrdinary (A.clockExpression 0) t : ℝ) : ℂ)
        ((clockOrdinary (A.clockExpression 1) t : ℝ) : ℂ) = _
    rw [hval, mlb_kernel_point_real, hc0, hc1]
  rw [FlagPresentation.flagEvaluation_ordinary _ hVopen hbV hh]
  exact mlb_flagConstant_congr hfun

/-- The complex coefficient of a term is analytic on an open set containing the base point (K3 input). -/
private theorem mlb_coef_analytic (X : MixedComparableChart G c₀ word A) (hC : (mixedTreeSize G).Compatible C)
    (p : ℕ) : ∃ V : Set (ComplexSpace n), IsOpen V ∧ complexify b ∈ V ∧
      AnalyticOnNhd ℂ (fun w => (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p
        (mixedComplexLayout C (fun j => (X.data.bounded j).value w)).2
        ((X.data.clock 0).value w) ((X.data.clock 1).value w)) V := by
  have hA := cmp_jet_coefficient_analytic G C c₀ X.ratio_pos X.rates_pos X.fast_rates word p
  have hbX : complexify b ∈ X.data.ordinaryDomain := (mixedBoxRoom_open_mem X hC).2.1.1
  have hcoefb := ((mixedBoxRoom_open_mem X hC).2).2.1
  have hbox4 : (mixedComplexLayout C (fun j => (X.data.bounded j).value (complexify b))).2 ∈ cmpBox4 G :=
    mlb_box_le_cmpBox4 G hcoefb
  have hopen4 : IsOpen (cmpBox4 G) := cmpBox_open _ _ _ _
  set V : Set (ComplexSpace n) := X.data.ordinaryDomain ∩
    (fun w => (mixedComplexLayout C (fun j => (X.data.bounded j).value w)).2) ⁻¹' cmpBox4 G with hVdef
  have hVopen : IsOpen V := by
    have hcont : ContinuousOn (fun w => (mixedComplexLayout C (fun j => (X.data.bounded j).value w)).2)
        X.data.ordinaryDomain := fun w hw => (mlb_layout_analytic X C w hw).continuousAt.continuousWithinAt
    exact hcont.isOpen_inter_preimage (isOpen_mixedChartData_ordinaryDomain X.data) hopen4
  have hbV : complexify b ∈ V := ⟨hbX, hbox4⟩
  refine ⟨V, hVopen, hbV, ?_⟩
  intro w hw
  have hc0 : AnalyticAt ℂ (fun w => (X.data.clock 0).value w) w := (X.data.clock 0).analytic w hw.1.1.1.2
  have hc1 : AnalyticAt ℂ (fun w => (X.data.clock 1).value w) w := (X.data.clock 1).analytic w hw.1.1.2
  have hL : AnalyticAt ℂ (fun w => (mixedComplexLayout C (fun j => (X.data.bounded j).value w)).2) w :=
    mlb_layout_analytic X C w hw.1
  have hz : AnalyticAt ℂ (fun x : ComplexSpace n => ((mixedComplexLayout C (fun j => (X.data.bounded j).value x)).2,
      ((X.data.clock 0).value x, (X.data.clock 1).value x))) w := hL.prod (hc0.prod hc1)
  have hpt : ((mixedComplexLayout C (fun j => (X.data.bounded j).value w)).2,
      ((X.data.clock 0).value w, (X.data.clock 1).value w)) ∈ cmpBox4 G ×ˢ (Set.univ : Set (ℂ × ℂ)) :=
    ⟨hw.2, Set.mem_univ _⟩
  exact AnalyticAt.comp (f := fun x : ComplexSpace n => ((mixedComplexLayout C (fun j => (X.data.bounded j).value x)).2,
      ((X.data.clock 0).value x, (X.data.clock 1).value x))) (x := w) (hA _ hpt) hz

/-- Sketch (b), K3 ingredient: the clock part of a term is small analytic (its two cases, and the zero case
beyond the cluster bound). -/
private theorem mlb_clk_SA (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) (hpos : ν ≠ 0)
    (hC : (mixedTreeSize G).Compatible C) (μ : MixedMonomial) :
    (X.rooms.presentation ν hν).SmallAnalytic (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
      ComplexSpace n => mixedClockPart X.data ν (X.rooms.size ν) μ y) := by
  have hθ := mlb_theta_SA X ν hν hC
  have hθi := mlb_theta_inv_SA X ν hν hC
  by_cases hqp : μ.inversePower 0 ≤ μ.clockPower 0
  · by_cases hk : μ.clockPower 0 - μ.inversePower 0 ≤ X.rooms.size ν
    · have hkl : μ.clockPower 0 - μ.inversePower 0 < X.rooms.size ν + m + 2 := by omega
      have hfun : (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) × ComplexSpace n =>
          mixedClockPart X.data ν (X.rooms.size ν) μ y) =
          fun y => ((mixedLeadCoeff A : ℂ) * (1 + mixedTheta X.data (X.rooms.size ν) y)) ^
            (μ.clockPower 0 - μ.inversePower 0) * y.1 ⟨μ.clockPower 0 - μ.inversePower 0, hkl⟩ := by
        funext y
        unfold mixedClockPart
        rw [if_neg hpos, if_pos hqp, dif_pos hk]
      rw [hfun]
      exact mlb_sa_mul _ (mlb_sa_pow _ (mlb_sa_mul _ (mlb_sa_const _ _) hθ) _)
        (mlb_sa_coord _ _)
    · have hfun : (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) × ComplexSpace n =>
          mixedClockPart X.data ν (X.rooms.size ν) μ y) = fun _ => 0 := by
        funext y
        unfold mixedClockPart
        rw [if_neg hpos, if_pos hqp, dif_neg hk]
      rw [hfun]
      exact mlb_sa_const _ 0
  · have hfun : (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) × ComplexSpace n =>
        mixedClockPart X.data ν (X.rooms.size ν) μ y) =
        fun y => y.1 ⟨0, by omega⟩ * (y.1 ⟨X.rooms.size ν + 1, by omega⟩ *
          (1 + mixedTheta X.data (X.rooms.size ν) y)⁻¹) ^ (μ.inversePower 0 - μ.clockPower 0) := by
      funext y
      unfold mixedClockPart
      rw [if_neg hpos, if_neg hqp]
    rw [hfun]
    exact mlb_sa_mul _ (mlb_sa_coord _ _)
      (mlb_sa_pow _ (mlb_sa_mul _ (mlb_sa_coord _ _) hθi) _)

/-- The exponential of a complex multiple of the detuning is analytic on the ordinary domain. -/
private theorem mlb_detuning_exp_analytic (X : MixedComparableChart G c₀ word A) (r : ℂ) :
    AnalyticOnNhd ℂ (fun w => Complex.exp (-r * mixedDetuning X.data c₀ w)) X.data.ordinaryDomain := by
  intro w hw
  have h1 : AnalyticAt ℂ (fun w => (X.data.clock 1).value w) w := (X.data.clock 1).analytic w hw.1.2
  have h0 : AnalyticAt ℂ (fun w => (X.data.clock 0).value w) w := (X.data.clock 0).analytic w hw.1.1.2
  have hd : AnalyticAt ℂ (fun w => mixedDetuning X.data c₀ w) w := by
    unfold mixedDetuning
    exact h1.sub (analyticAt_const.mul h0)
  exact (analyticAt_const.mul hd).cexp

/-- Sketch (b), K3: a term of the restricted recipe at charge `ν ≠ 0` is the flag evaluation of its summand
of `mixedRecipeChargeValue` (coefficient, detuning exponential, clock part). -/
private theorem mlb_term_summand (X : MixedComparableChart G c₀ word A) (hC : (mixedTreeSize G).Compatible C)
    (sign : Bool) (p : ℕ) (ν : ℝ) (hν : 0 ≤ ν) (hpos : ν ≠ 0)
    (hrate : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 0 +
      c₀ * ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 = ν)
    (hcl1 : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 1 = 0)
    (hin1 : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower 1 = 0)
    (hdet : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).detuningPower = 0)
    (hdet' : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inverseDetuningPower = 0)
    (hprop : clockCoefficients (A.clockExpression 1) = c₀ • clockCoefficients (A.clockExpression 0))
    (hk : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 0 -
      ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower 0 ≤ X.rooms.size ν)
    (hlt : ∀ l : Fin m, X.rooms.size ν + 2 + l.val < X.rooms.size ν + m + 2)
    (hlt0 : X.rooms.size ν + 1 < X.rooms.size ν + m + 2)
    (hb : complexify b ∈ (X.rooms.presentation ν hν).ordinaryDomain)
    (hbX : complexify b ∈ X.data.ordinaryDomain) :
    (mixedTerm ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C) A sign p :
        FlagArray m n b) =
      (X.rooms.presentation ν hν).flagEvaluation (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
        ComplexSpace n =>
          (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p
            (mixedComplexLayout C (fun j => (X.data.bounded j).value y.2)).2
            ((X.data.clock 0).value y.2) ((X.data.clock 1).value y.2) *
          Complex.exp (-((((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 : ℝ) : ℂ) *
            mixedDetuning X.data c₀ y.2) *
          mixedClockPart X.data ν (X.rooms.size ν)
            ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p) y) := by
  set μ := (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p with hμ
  obtain ⟨V, hVopen, hbV, hh⟩ := mlb_coef_analytic X hC p
  have hcoefSA := mlb_sa_ordinary (X.rooms.presentation ν hν)
    (fun w => (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p
      (mixedComplexLayout C (fun j => (X.data.bounded j).value w)).2
      ((X.data.clock 0).value w) ((X.data.clock 1).value w)) hVopen hbV hh
  have hexpSA := mlb_sa_ordinary (X.rooms.presentation ν hν)
    (fun w => Complex.exp (-((μ.rate 1 : ℝ) : ℂ) * mixedDetuning X.data c₀ w))
    (isOpen_mixedChartData_ordinaryDomain X.data) hbX (mlb_detuning_exp_analytic X _)
  have hprodSA := mlb_sa_mul _ hexpSA (mlb_clk_SA X ν hν hpos hC μ)
  unfold mixedTerm
  show flagConstant m (mixedTermFunction ((MixedComplexRecipe.jet C word
      (mixedComparableComplexRecipe S c₀)).restrict C) A sign p) * mixedMonomialArray A μ = _
  rw [mlb_coef_flag X hC sign p ν hν]
  by_cases hqp : μ.inversePower 0 ≤ μ.clockPower 0
  · rw [mlb_term_flag_A X ν hν hpos hC μ hrate hcl1 hin1 hdet hdet' hprop hqp hk hlt hlt0 hb hbX,
      ← FlagPresentation.flagEvaluation_mul _ hcoefSA hprodSA]
    congr 1
    funext y
    ring
  · rw [mlb_term_flag_B X ν hν hpos hC μ hrate hcl1 hin1 hdet hdet' hprop (lt_of_not_ge hqp) hlt hlt0 hb hbX,
      ← FlagPresentation.flagEvaluation_mul _ hcoefSA hprodSA]
    congr 1
    funext y
    ring

/-! ### Terms with second-clock or detuning powers have zero coefficients (K4, part a) -/

/-- A monomial with a nonzero second-clock, second inverse-clock, detuning or inverse detuning power. -/
private def mlbBad (μ : MixedMonomial) : Prop :=
  μ.clockPower 1 ≠ 0 ∨ μ.inversePower 1 ≠ 0 ∨ μ.detuningPower ≠ 0 ∨ μ.inverseDetuningPower ≠ 0

/-- A derivative piece that makes a good monomial bad carries a zero factor. -/
private theorem mlb_shift_factor (μ : MixedMonomial) (vL vW : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk10 : k ≤ 10)
    (h1 : μ.clockPower 1 = 0) (h2 : μ.inversePower 1 = 0) (h3 : μ.detuningPower = 0)
    (h4 : μ.inverseDetuningPower = 0) (hb : mlbBad (mixedMonomialShift μ k)) :
    mixedMonomialFactor μ vL vW k = 0 := by
  interval_cases k <;> simp_all [mlbBad, mixedMonomialShift, mixedMonomialFactor, Function.update_apply]

private theorem mlb_derivative_bad {S : MixedSpec} (v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ)
    (R : MixedComplexRecipe S)
    (hR : ∀ q, mlbBad (R.monomial q) → ∀ x oL oW, R.coefficient q x oL oW = 0) :
    ∀ p, mlbBad ((MixedComplexRecipe.derivative v vL vW R).monomial p) →
      ∀ x oL oW, (MixedComplexRecipe.derivative v vL vW R).coefficient p x oL oW = 0 := by
  intro p hp x oL oW
  have hk1 : p % 11 < 11 := Nat.mod_lt _ (by norm_num)
  have hp' : mlbBad (mixedMonomialShift (R.monomial (p / 11)) (p % 11)) := hp
  by_cases hk0 : p % 11 = 0
  · have hbq : mlbBad (R.monomial (p / 11)) := by
      have h := hp'
      rw [hk0] at h
      simpa [mixedMonomialShift] using h
    have hzf : (fun y => R.coefficient (p / 11) y oL oW) = fun _ => 0 :=
      funext fun y => hR _ hbq y oL oW
    have hzg : (fun s => R.coefficient (p / 11) x s oW) = fun _ => 0 :=
      funext fun s => hR _ hbq x s oW
    have hzh : (fun s => R.coefficient (p / 11) x oL s) = fun _ => 0 :=
      funext fun s => hR _ hbq x oL s
    simp only [MixedComplexRecipe.derivative, hk0, if_true]
    rw [hzf, hzg, hzh]
    simp
  · simp only [MixedComplexRecipe.derivative, hk0, if_false]
    by_cases hbq : mlbBad (R.monomial (p / 11))
    · rw [hR _ hbq x oL oW, mul_zero]
    · have hbq' := hbq
      unfold mlbBad at hbq'
      push_neg at hbq'
      obtain ⟨h1, h2, h3, h4⟩ := hbq'
      rw [mlb_shift_factor (R.monomial (p / 11)) vL vW (p % 11) (Nat.one_le_iff_ne_zero.mpr hk0)
        (by omega) h1 h2 h3 h4 hp', zero_mul]

/-- The base recipe's monomials have no second-clock or detuning powers. -/
private theorem mlb_base_good (q : ℕ) : ¬ mlbBad ((mixedComparableComplexRecipe S c₀).monomial q) := by
  have hgood : ∀ i : MixedComparableIndex S c₀, ¬ mlbBad (mixedComparableMonomial (S := S) c₀ i) := by
    intro i
    cases i with
    | none => simp [mlbBad, mixedComparableMonomial]
    | some x =>
      obtain ⟨ν, a, r⟩ := x
      simp [mlbBad, mixedComparableMonomial]
  unfold mixedComparableComplexRecipe
  dsimp only
  split_ifs with h
  · exact hgood _
  · exact hgood _

/-- The coefficients of a jet vanish at monomials with second-clock or detuning powers. -/
private theorem mlb_jet_bad {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (word : List (Fin a)) :
    ∀ p, mlbBad ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p) →
      ∀ x oL oW, (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p x oL oW = 0 := by
  induction word with
  | nil =>
    intro p hp
    exact absurd hp (mlb_base_good p)
  | cons j rest ih =>
    exact mlb_derivative_bad _ _ _ (MixedComplexRecipe.jet C rest (mixedComparableComplexRecipe S c₀)) ih

/-! ### Node grading of the formal terms (charge separation at the leading node) -/

/-- The support exponents of an array have coordinate `r` at the node `i`. -/
private def mlbGrade (i : Fin m) (r : ℝ) (A : FlagArray m n b) : Prop :=
  ∀ β ∈ Function.support A.coeff, exponentCoordinates m β i = r

private theorem mlb_coord_add {p : ℕ} (i : Fin p) (β γ : Hilbert16.Retest.FlagExponent p) :
    exponentCoordinates p (β + γ) i = exponentCoordinates p β i + exponentCoordinates p γ i := by
  obtain ⟨v, rfl⟩ : ∃ v, β = exponentOfCoordinates p v :=
    ⟨exponentCoordinates p β, (exponentOfCoordinates_coordinates p β).symm⟩
  obtain ⟨w, rfl⟩ : ∃ w, γ = exponentOfCoordinates p w :=
    ⟨exponentCoordinates p γ, (exponentOfCoordinates_coordinates p γ).symm⟩
  rw [← mlb_exponent_add, exponentCoordinates_ofCoordinates, exponentCoordinates_ofCoordinates,
    exponentCoordinates_ofCoordinates]
  rfl

private theorem mlb_coord_zero {p : ℕ} (i : Fin p) : exponentCoordinates p 0 i = 0 := by
  rw [← exponentOfCoordinates_zero p, exponentCoordinates_ofCoordinates]
  rfl

private theorem mlbGrade_zero_array (i : Fin m) (r : ℝ) : mlbGrade i r (0 : FlagArray m n b) := by
  intro β hβ
  simp [Hilbert16.Retest.CoefficientArray.coeff_zero] at hβ

private theorem mlbGrade_mul {i : Fin m} {r s : ℝ} {A B : FlagArray m n b}
    (hA : mlbGrade i r A) (hB : mlbGrade i s B) : mlbGrade i (r + s) (A * B) := by
  intro g hg
  obtain ⟨x, hx, y, hy, rfl⟩ := Hilbert16.Retest.CoefficientArray.support_mul_subset A B hg
  rw [mlb_coord_add, hA x hx, hB y hy]

private theorem mlbGrade_add {i : Fin m} {r : ℝ} {A B : FlagArray m n b}
    (hA : mlbGrade i r A) (hB : mlbGrade i r B) : mlbGrade i r (A + B) := by
  intro g hg
  rcases Function.support_add A.coeff B.coeff hg with h | h
  · exact hA g h
  · exact hB g h

private theorem mlbGrade_sum {i : Fin m} {r : ℝ} {ι : Type*} (s : Finset ι) (f : ι → FlagArray m n b)
    (h : ∀ t ∈ s, mlbGrade i r (f t)) : mlbGrade i r (∑ t ∈ s, f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact mlbGrade_zero_array i r
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact mlbGrade_add (h a (Finset.mem_insert_self a s))
      (ih fun t ht => h t (Finset.mem_insert_of_mem ht))

private theorem mlbGrade_const (i : Fin m) (g : Space n → ℂ) :
    mlbGrade i 0 (flagConstant m (b := b) g) := by
  intro β hβ
  have h0 : β = 0 := Set.mem_singleton_iff.mp
    (Hilbert16.Retest.CoefficientArray.support_constantHom_subset (ordinaryGermAt b g) hβ)
  subst h0
  exact mlb_coord_zero i

private theorem mlbGrade_monomial (i : Fin m) (ν : Space m) :
    mlbGrade i (ν i) (flagMonomial m (b := b) ν) := by
  intro β hβ
  have h := Set.mem_singleton_iff.mp
    (Hilbert16.Retest.CoefficientArray.support_single_subset (exponentOfCoordinates m ν)
      (1 : ComplexOrdinaryGerm b) hβ)
  subst h
  rw [exponentCoordinates_ofCoordinates]

private theorem mlbGrade_one (i : Fin m) : mlbGrade i 0 (1 : FlagArray m n b) := by
  intro β hβ
  have h0 : β = 0 := by
    by_contra h
    exact hβ (by simp [Hilbert16.Retest.CoefficientArray.coeff_one, h])
  subst h0
  exact mlb_coord_zero i

private theorem mlbGrade_pow {i : Fin m} {x : FlagArray m n b} (hx : mlbGrade i 0 x) (q : ℕ) :
    mlbGrade i 0 (x ^ q) := by
  induction q with
  | zero => rw [pow_zero]; exact mlbGrade_one i
  | succ q ih =>
    rw [pow_succ]
    have := mlbGrade_mul ih hx
    rwa [add_zero] at this

/-- The inverse of a grade-zero array is grade zero: a homogeneous unit has homogeneous inverse. -/
private theorem mlbGrade_inverse {i : Fin m} {x : FlagArray m n b} (hx : mlbGrade i 0 x) :
    mlbGrade i 0 (Ring.inverse x) := by
  by_cases hu : IsUnit x
  · set y := Ring.inverse x with hy
    have h1 : x * y = 1 := Ring.mul_inverse_cancel x hu
    have h2 : y * x = 1 := Ring.inverse_mul_cancel x hu
    intro β hβ
    by_contra hne
    obtain ⟨z, hz⟩ : ∃ z : FlagArray m n b, ∀ g, z.coeff g =
        if exponentCoordinates m g i = exponentCoordinates m β i then y.coeff g else 0 :=
      ⟨⟨fun g => if exponentCoordinates m g i = exponentCoordinates m β i then y.coeff g else 0,
        y.prefixLeftFinite.mono (fun g hg => by
          by_contra h0
          apply hg
          simp only [Function.mem_support] at h0 ⊢
          split_ifs at h0 ⊢ <;> simp_all)⟩, fun g => rfl⟩
    have hsubz : Function.support z.coeff ⊆ Function.support y.coeff := fun g hg => by
      by_contra h0
      apply hg
      rw [hz g]
      split_ifs with hc
      · simpa using h0
      · rfl
    have hA : ∀ g, (x * z).coeff g =
        if exponentCoordinates m g i = exponentCoordinates m β i then (x * y).coeff g else 0 := by
      intro g
      rw [Hilbert16.Retest.CoefficientArray.coeff_mul_of_support_subset x z
        (A := Function.support x.coeff) (C := Function.support y.coeff) x.prefixLeftFinite
        y.prefixLeftFinite (subset_refl _) hsubz g,
        Hilbert16.Retest.CoefficientArray.coeff_mul_of_support_subset x y
        (A := Function.support x.coeff) (C := Function.support y.coeff) x.prefixLeftFinite
        y.prefixLeftFinite (subset_refl _) (subset_refl _) g]
      split_ifs with hg
      · apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨hpa, hpb, hsum⟩ := Finset.mem_antidiagonal.mp hp
        by_cases hx0 : x.coeff p.1 = 0
        · simp [hx0]
        · have hc1 : exponentCoordinates m p.1 i = 0 := hx p.1 (Function.mem_support.mpr hx0)
          have hc2 : exponentCoordinates m p.2 i = exponentCoordinates m β i := by
            have h3 : exponentCoordinates m (p.1 + p.2) i = exponentCoordinates m g i := by
              rw [hsum]
            rw [mlb_coord_add, hc1, zero_add, hg] at h3
            exact h3
          rw [hz p.2, if_pos hc2]
      · apply Finset.sum_eq_zero
        intro p hp
        obtain ⟨hpa, hpb, hsum⟩ := Finset.mem_antidiagonal.mp hp
        by_cases hx0 : x.coeff p.1 = 0
        · simp [hx0]
        · have hc1 : exponentCoordinates m p.1 i = 0 := hx p.1 (Function.mem_support.mpr hx0)
          have hc2 : exponentCoordinates m p.2 i ≠ exponentCoordinates m β i := by
            intro hc
            apply hg
            have h3 : exponentCoordinates m (p.1 + p.2) i = exponentCoordinates m g i := by
              rw [hsum]
            rw [mlb_coord_add, hc1, zero_add, hc] at h3
            exact h3.symm
          rw [hz p.2, if_neg hc2, mul_zero]
    have hAz : x * z = 0 := by
      apply Hilbert16.Retest.CoefficientArray.ext
      funext g
      rw [hA g, Hilbert16.Retest.CoefficientArray.coeff_zero]
      split_ifs with hg
      · have hg0 : g ≠ 0 := by
          rintro rfl
          exact hne (hg.symm.trans (mlb_coord_zero i))
        rw [h1, Hilbert16.Retest.CoefficientArray.coeff_one, if_neg hg0]
        rfl
      · rfl
    have hz0 : z = 0 := by
      calc z = (y * x) * z := by rw [h2, one_mul]
        _ = y * (x * z) := by rw [mul_assoc]
        _ = 0 := by rw [hAz, mul_zero]
    have hzβ := hz β
    rw [hz0, if_pos rfl, Hilbert16.Retest.CoefficientArray.coeff_zero] at hzβ
    exact Function.mem_support.mp hβ (by simpa using hzβ.symm)
  · rw [Ring.inverse_non_unit x hu]
    exact mlbGrade_zero_array i 0

/-- The formal shift of a node at or after `i` has grade zero at `i`. -/
private theorem mlbGrade_formalScale {i j : Fin m} (hij : i ≤ j) :
    mlbGrade i 0 (formalScale D j : FlagArray m n b) := by
  unfold formalScale
  have h := mlbGrade_mul (mlbGrade_monomial (b := b) i (-(F.coefficient j)))
    (mlbGrade_const (b := b) i (fun t => ((Real.exp (D.background t j) : ℝ) : ℂ)))
  have h0 : (-(F.coefficient j)) i = 0 := by
    rw [Pi.neg_apply, F.triangular j i hij, neg_zero]
  rw [h0, add_zero] at h
  exact h

/-- A clock whose coefficients vanish below the node `i` has grade zero at `i`. -/
private theorem mlbGrade_formalClock {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) (i : Fin m)
    (hq : ∀ j : Fin m, j < i → clockCoefficients q j = 0) :
    mlbGrade i 0 (formalClock D q : FlagArray m n b) := by
  cases q with
  | primary c =>
    unfold formalClock
    apply mlbGrade_add
    · apply mlbGrade_sum
      intro t _
      by_cases hti : t < i
      · have h0 : (primary c).coefficient t = 0 := hq t hti
        simp only [h0, Complex.ofReal_zero]
        rw [mlb_flagConstant_zero, zero_mul]
        exact mlbGrade_zero_array i 0
      · have := mlbGrade_mul (mlbGrade_const (b := b) i (fun _ => ((primary c).coefficient t : ℂ)))
          (mlbGrade_formalScale (D := D) (not_lt.mp hti))
        rwa [add_zero] at this
    · exact mlbGrade_const (b := b) i _
  | ordinary v => exact mlbGrade_const (b := b) i _

/-- The formal decay of a clock at the real rate `ρ` has grade `ρ` times its coefficient at `i`. -/
private theorem mlbGrade_formalDecayRate {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) (ρ : ℝ) (i : Fin m) :
    mlbGrade i (ρ * clockCoefficients q i) (formalDecayRate D q ρ : FlagArray m n b) := by
  cases q with
  | primary c =>
    have h := mlbGrade_mul (mlbGrade_monomial (b := b) i (ρ • (primary c).coefficient))
      (mlbGrade_const (b := b) i (fun t => ((Real.exp (-(ρ * (primary c).ordinary.value t)) : ℝ) : ℂ)))
    have key : (ρ • (primary c).coefficient) i + 0 = ρ * (primary c).coefficient i := by
      simp
    rw [key] at h
    simp only [clockCoefficients]
    exact h
  | ordinary v =>
    simp only [clockCoefficients, Pi.zero_apply, mul_zero]
    exact mlbGrade_const (b := b) i _

/-- A good monomial's formal array has grade `(rate₀ + c₀ rate₁) A_L` at the leading node. -/
private theorem mlb_monomial_grade (μ : MixedMonomial) (c₀ : ℝ)
    (hcl1 : μ.clockPower 1 = 0) (hin1 : μ.inversePower 1 = 0) (hdet : μ.detuningPower = 0)
    (hdet' : μ.inverseDetuningPower = 0)
    (hprop : clockCoefficients (A.clockExpression 1) = c₀ • clockCoefficients (A.clockExpression 0)) :
    mlbGrade (mixedLeadNode A) ((μ.rate 0 + c₀ * μ.rate 1) * mixedLeadCoeff A)
      (mixedMonomialArray A μ : FlagArray m n b) := by
  rw [mlb_monomial_formal μ (μ.rate 0 + c₀ * μ.rate 1) c₀ rfl hcl1 hin1 hdet hdet' hprop]
  have hd := mlbGrade_formalDecayRate (D := D) (A.clockExpression 0) (μ.rate 0 + c₀ * μ.rate 1)
    (mixedLeadNode A)
  rw [mlb_clockCoefficients_first] at hd
  have hC0 : mlbGrade (mixedLeadNode A) 0 (formalClock D (A.clockExpression 0) : FlagArray m n b) :=
    mlbGrade_formalClock (A.clockExpression 0) (mixedLeadNode A) (fun j hj => by
      rw [mlb_clockCoefficients_first]
      exact (mixedPrimary A).positive_leading.choose_spec.2 j hj)
  have hG : mlbGrade (mixedLeadNode A)
      ((μ.rate 0 + c₀ * μ.rate 1) * (mixedPrimary A).coefficient (mixedLeadNode A) + 0 + (0 + 0))
      (formalDecayRate D (A.clockExpression 0) (μ.rate 0 + c₀ * μ.rate 1) *
        flagConstant m (fun t => ((Real.exp (-(μ.rate 1 * (clockOrdinaryPart (A.clockExpression 1) t -
          c₀ * clockOrdinaryPart (A.clockExpression 0) t))) : ℝ) : ℂ)) *
        (formalClock D (A.clockExpression 0) ^ μ.clockPower 0 *
          Ring.inverse (formalClock D (A.clockExpression 0)) ^ μ.inversePower 0)) :=
    mlbGrade_mul (mlbGrade_mul hd (mlbGrade_const (b := b) (mixedLeadNode A) _))
      (mlbGrade_mul (mlbGrade_pow hC0 (μ.clockPower 0))
        (mlbGrade_pow (mlbGrade_inverse hC0) (μ.inversePower 0)))
  have e1 : (μ.rate 0 + c₀ * μ.rate 1) * (mixedPrimary A).coefficient (mixedLeadNode A) + 0 + (0 + 0) =
      (μ.rate 0 + c₀ * μ.rate 1) * mixedLeadCoeff A := by
    simp [mixedLeadCoeff]
  rw [e1] at hG
  exact hG

/-- The leftward rates of a tree's gap action are nonnegative at a positive rate. -/
private theorem mlb_leftCost_charge_nonneg (c₀ : ℝ) (hr : ∀ j, 0 < S.left.rate c₀ j)
    (μ : MixedFastIndex S) :
    0 ≤ ((mixedLeftCost S false μ : ℚ) : ℝ) + c₀ * ((mixedLeftCost S true μ : ℚ) : ℝ) := by
  unfold mixedLeftCost
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro j _
  have h1 := hr j
  unfold MixedRateList.rate at h1
  have h2 : (0 : ℝ) ≤ (μ (Fin.castAdd S.right.count j) : ℝ) := Nat.cast_nonneg _
  simp only [Bool.false_eq_true, ↓reduceIte, if_true]
  nlinarith [mul_nonneg h1.le h2]

/-- The rightward rates of a tree's gap action are nonnegative at a positive rate. -/
private theorem mlb_rightCost_charge_nonneg (c₀ : ℝ) (hr : ∀ j, 0 < S.right.rate c₀ j)
    (μ : MixedFastIndex S) :
    0 ≤ ((mixedRightCost S false μ : ℚ) : ℝ) + c₀ * ((mixedRightCost S true μ : ℚ) : ℝ) := by
  unfold mixedRightCost
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro j _
  have h1 := hr j
  unfold MixedRateList.rate at h1
  have h2 : (0 : ℝ) ≤ (μ (Fin.natAdd S.left.count j) : ℝ) := Nat.cast_nonneg _
  simp only [Bool.false_eq_true, ↓reduceIte, if_true]
  nlinarith [mul_nonneg h1.le h2]

private theorem mlb_homogeneousCost_nonneg (T : OrderedMixedTree S) (gap : Fin (T.eventCount + 1)) :
    0 ≤ T.homogeneousCost gap := by
  unfold OrderedMixedTree.homogeneousCost
  apply add_nonneg
  · split_ifs <;> norm_num
  · apply Finset.sum_nonneg
    intro p _
    apply List.sum_nonneg
    intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    cases c with
    | none => dsimp only; split_ifs <;> norm_num
    | some i => dsimp only; split_ifs <;> norm_num

/-- The gap action of a tree has nonnegative charge at a nonnegative ratio. -/
private theorem mlb_cost_charge_nonneg (T : OrderedMixedTree S) (c₀ : ℝ) (hc : 0 ≤ c₀)
    (hr : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (gap : Fin (T.eventCount + 1)) :
    0 ≤ ((T.cost gap).1 : ℝ) + c₀ * ((T.cost gap).2 : ℝ) := by
  have hparent : ∀ p : Fin T.eventCount,
      0 ≤ (if gap.val ≤ p.val then ((mixedLeftCost S false (T.index p) : ℚ) : ℝ)
          else ((mixedRightCost S false (T.index p) : ℚ) : ℝ)) +
        c₀ * (if gap.val ≤ p.val then ((mixedLeftCost S true (T.index p) : ℚ) : ℝ)
          else ((mixedRightCost S true (T.index p) : ℚ) : ℝ)) := by
    intro p
    split_ifs
    · exact mlb_leftCost_charge_nonneg c₀ hr.1 _
    · exact mlb_rightCost_charge_nonneg c₀ hr.2 _
  have hhom : 0 ≤ c₀ * (if S.damped then ((T.homogeneousCost gap : ℚ) : ℝ) else 0) := by
    split_ifs
    · exact mul_nonneg hc (by exact_mod_cast mlb_homogeneousCost_nonneg T gap)
    · simp
  have hsum := add_nonneg (Finset.sum_nonneg (fun p (_ : p ∈ (Finset.univ : Finset (Fin T.eventCount))) => hparent p)) hhom
  have hEq : ((T.cost gap).1 : ℝ) + c₀ * ((T.cost gap).2 : ℝ) =
      (∑ p : Fin T.eventCount,
          ((if gap.val ≤ p.val then ((mixedLeftCost S false (T.index p) : ℚ) : ℝ)
            else ((mixedRightCost S false (T.index p) : ℚ) : ℝ)) +
          c₀ * (if gap.val ≤ p.val then ((mixedLeftCost S true (T.index p) : ℚ) : ℝ)
            else ((mixedRightCost S true (T.index p) : ℚ) : ℝ)))) +
        c₀ * (if S.damped then ((T.homogeneousCost gap : ℚ) : ℝ) else 0) := by
    unfold OrderedMixedTree.cost
    push_cast [apply_ite (Rat.cast : ℚ → ℝ)]
    rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    split_ifs <;> push_cast <;> ring
  rw [hEq]
  exact hsum

private theorem mlb_main_charge_nonneg (T : OrderedMixedTree S) (c₀ : ℝ) (hc : 0 ≤ c₀)
    (hr : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (j : Fin (T.eventCount + 1)) : 0 ≤ mixedMainCost T.cost c₀ j := by
  unfold mixedMainCost
  exact mlb_cost_charge_nonneg T c₀ hc hr j

/-- The base terms of the comparable recipe have nonnegative charge. -/
private theorem mlb_base_charge_nonneg (c₀ : ℝ) (hc : 0 < c₀)
    (hr : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (i : MixedComparableIndex S c₀) :
    0 ≤ (mixedComparableMonomial c₀ i).rate 0 + c₀ * (mixedComparableMonomial c₀ i).rate 1 := by
  cases i with
  | none =>
    simp only [mixedComparableMonomial]
    split_ifs <;> norm_num [hc.le]
  | some x =>
    obtain ⟨ν, a, q⟩ := x
    have hν : 0 ≤ (ν : ℝ) := by
      obtain ⟨T, hT⟩ := ν.2
      have hT' : (ν : ℝ) ∈ mixedMainCharges T.cost c₀ := hT
      unfold mixedMainCharges at hT'
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hT'
      rw [← hj]
      exact mlb_main_charge_nonneg T c₀ hc.le hr j
    simp only [mixedComparableMonomial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linarith

private theorem mlb_shift_rate (μ : MixedMonomial) (k : ℕ) :
    (mixedMonomialShift μ k).rate = μ.rate := by
  unfold mixedMonomialShift
  split <;> rfl

/-- Every term of the restricted jet has nonnegative charge. -/
private theorem mlb_jet_charge_nonneg {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (c₀ : ℝ) (hc : 0 < c₀) (hr : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (word : List (Fin a)) :
    ∀ p, 0 ≤ ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 0 +
      c₀ * ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 := by
  induction word with
  | nil =>
    intro p
    show 0 ≤ ((mixedComparableComplexRecipe S c₀).monomial p).rate 0 +
      c₀ * ((mixedComparableComplexRecipe S c₀).monomial p).rate 1
    unfold mixedComparableComplexRecipe
    dsimp only
    split_ifs
    · exact mlb_base_charge_nonneg c₀ hc hr _
    · exact mlb_base_charge_nonneg c₀ hc hr _
  | cons j rest ih =>
    intro p
    show 0 ≤ (mixedMonomialShift ((MixedComplexRecipe.jet C rest
        (mixedComparableComplexRecipe S c₀)).monomial (p / 11)) (p % 11)).rate 0 +
      c₀ * (mixedMonomialShift ((MixedComplexRecipe.jet C rest
        (mixedComparableComplexRecipe S c₀)).monomial (p / 11)) (p % 11)).rate 1
    rw [mlb_shift_rate]
    exact ih (p / 11)

/-- A term of the restricted jet has zero coefficient at `e` unless its charge is the leading charge
of `e`: the formal array of a good term is graded by its charge at the leading node. -/
private theorem mlb_term_coeff_zero_of_charge (word : List (Fin a)) (c₀ : ℝ)
    (hprop : clockCoefficients (A.clockExpression 1) = c₀ • clockCoefficients (A.clockExpression 0))
    (sign : Bool) (e : Space m) (p : ℕ)
    (hq : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 0 +
        c₀ * ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 ≠
      mixedLeadCharge A e) :
    (mixedTerm ((fun _ => (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C)
        (mixedRegime A)) A sign p).coeff (exponentOfCoordinates m e) = 0 := by
  set R := MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀) with hR
  set ρ : MixedRegime → MixedTerminalRecipe a := fun _ => R.restrict C with hρ
  by_cases hbad : mlbBad (R.monomial p)
  · have hfun : mixedTermFunction (ρ (mixedRegime A)) A sign p = fun _ => 0 := by
      funext t
      exact mlb_jet_bad C word p hbad _ _ _
    unfold mixedTerm
    rw [hfun, mlb_flagConstant_zero, zero_mul, Hilbert16.Retest.CoefficientArray.coeff_zero]
    rfl
  · unfold mlbBad at hbad
    push_neg at hbad
    obtain ⟨h1, h2, h3, h4⟩ := hbad
    have hg := mlb_monomial_grade (A := A) (R.monomial p) c₀ h1 h2 h3 h4 hprop
    have hfc := mlbGrade_const (b := b) (mixedLeadNode A) (mixedTermFunction (ρ (mixedRegime A)) A sign p)
    have hgrade := mlbGrade_mul hfc hg
    rw [zero_add] at hgrade
    have hgrade' : mlbGrade (mixedLeadNode A)
        (((R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1) * mixedLeadCoeff A)
        (mixedTerm (ρ (mixedRegime A)) A sign p) := hgrade
    by_contra hne
    have hmem : exponentOfCoordinates m e ∈ Function.support (mixedTerm (ρ (mixedRegime A)) A sign p).coeff :=
      hne
    have hcoord := hgrade' _ hmem
    rw [exponentCoordinates_ofCoordinates] at hcoord
    have he : e (mixedLeadNode A) = mixedLeadCharge A e * mixedLeadCoeff A := by
      unfold mixedLeadCharge
      rw [dif_pos (mixedLeadNode A).isLt, div_mul_cancel₀ _ (mixedLeadCoeff_pos A).ne']
    have hAL := (mixedLeadCoeff_pos A).ne'
    rw [he] at hcoord
    apply hq
    exact (mul_right_cancel₀ hAL hcoord).symm

/-- The coefficient of the flag sum of a summable family is the finite sum of the coefficients. -/
private theorem mlb_flagSum_coeff {R : Type*} [Ring R] {t : ℕ → Hilbert16.Retest.CoefficientArray m R}
    (ht : FlagFamilySummable t) (ν : Hilbert16.Retest.FlagExponent m) :
    (flagSum t).coeff ν = ∑ᶠ p, (t p).coeff ν := by
  classical
  have hsupp : Function.support (fun ν' => ∑ᶠ p, (t p).coeff ν') ⊆
      ⋃ p, Function.support (t p).coeff := by
    intro x hx
    rw [Function.mem_support] at hx
    rw [Set.mem_iUnion]
    by_contra hno
    apply hx
    have h0 : ∀ p, (t p).coeff x = 0 := fun p => by
      by_contra hp
      exact hno ⟨p, Function.mem_support.mpr hp⟩
    simp [h0]
  unfold flagSum arrayOfCoeff
  rw [dif_pos (Hilbert16.Retest.PrefixLeftFinite.mono ht.1 hsupp)]

/-! Copies of the cluster-support lemmas of Pending/ComparableJetSummable.lean (private there). -/
/-- A complex recipe term has a coefficient that is not identically zero. -/
private def mlbCmpNonzero {S : MixedSpec} (R : MixedComplexRecipe S) (p : ℕ) : Prop :=
  ∃ x oL oW, R.coefficient p x oL oW ≠ 0

private lemma mlb_cmp_derivative_coeff_zero {S : MixedSpec} (v : (ℂ × ℂ) × MixedCoefficientPoint S)
    (vL vW : ℝ) (R : MixedComplexRecipe S) (p : ℕ) (hR : ¬ mlbCmpNonzero R (p / 11))
    (x : MixedCoefficientPoint S) (oL oW : ℂ) :
    (MixedComplexRecipe.derivative v vL vW R).coefficient p x oL oW = 0 := by
  have hz : ∀ y oL' oW', R.coefficient (p / 11) y oL' oW' = 0 := by
    intro y oL' oW'
    by_contra h
    exact hR ⟨y, oL', oW', h⟩
  unfold MixedComplexRecipe.derivative
  by_cases h : p % 11 = 0
  · have h1 : (fun y => R.coefficient (p / 11) y oL oW) = fun _ => 0 := funext fun y => hz y oL oW
    have h2 : (fun s => R.coefficient (p / 11) x s oW) = fun _ => 0 := funext fun s => hz x s oW
    have h3 : (fun s => R.coefficient (p / 11) x oL s) = fun _ => 0 := funext fun s => hz x oL s
    simp [h, h1, h2, h3]
  · simp [h, hz x oL oW]

private lemma mlb_cmp_derivative_base_nonzero {S : MixedSpec} (v : (ℂ × ℂ) × MixedCoefficientPoint S)
    (vL vW : ℝ) (R : MixedComplexRecipe S) (p : ℕ)
    (hp : mlbCmpNonzero (MixedComplexRecipe.derivative v vL vW R) p) : mlbCmpNonzero R (p / 11) := by
  obtain ⟨x, oL, oW, hne⟩ := hp
  by_contra hnot
  exact hne (mlb_cmp_derivative_coeff_zero v vL vW R p hnot x oL oW)

/-- One derivative piece keeps the rate and moves the clock powers by at most one. -/
private lemma mlb_cmp_shift_bounds (μ : MixedMonomial) (k : ℕ) :
    (mixedMonomialShift μ k).rate = μ.rate ∧
      (mixedMonomialShift μ k).clockPower 0 ≤ μ.clockPower 0 ∧
      μ.clockPower 0 ≤ (mixedMonomialShift μ k).clockPower 0 + 1 ∧
      μ.inversePower 0 ≤ (mixedMonomialShift μ k).inversePower 0 ∧
      (mixedMonomialShift μ k).inversePower 0 ≤ μ.inversePower 0 + 1 := by
  unfold mixedMonomialShift
  split <;> simp [Function.update_apply] <;> omega

private lemma mlb_cmp_jet_shape {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    (word : List (Fin a)) :
    ∀ (R : MixedComplexRecipe S) (p : ℕ), mlbCmpNonzero (MixedComplexRecipe.jet C word R) p →
      mlbCmpNonzero R (p / 11 ^ word.length) ∧
      ((MixedComplexRecipe.jet C word R).monomial p).rate =
        (R.monomial (p / 11 ^ word.length)).rate ∧
      ((MixedComplexRecipe.jet C word R).monomial p).clockPower 0 ≤
        (R.monomial (p / 11 ^ word.length)).clockPower 0 ∧
      (R.monomial (p / 11 ^ word.length)).clockPower 0 ≤
        ((MixedComplexRecipe.jet C word R).monomial p).clockPower 0 + word.length ∧
      (R.monomial (p / 11 ^ word.length)).inversePower 0 ≤
        ((MixedComplexRecipe.jet C word R).monomial p).inversePower 0 ∧
      ((MixedComplexRecipe.jet C word R).monomial p).inversePower 0 ≤
        (R.monomial (p / 11 ^ word.length)).inversePower 0 + word.length := by
  induction word with
  | nil =>
    intro R p hp
    simp only [List.length_nil, pow_zero, Nat.div_one, add_zero]
    exact ⟨hp, rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | cons j rest ih =>
    intro R p hp
    have hp' : mlbCmpNonzero (MixedComplexRecipe.derivative
        (mixedDirection (C.layout (Pi.single j 1))) (C.layout (Pi.single j 1)).1
        (C.layout (Pi.single j 1)).2.1 (MixedComplexRecipe.jet C rest R)) p := hp
    have hR' := mlb_cmp_derivative_base_nonzero _ _ _ _ p hp'
    obtain ⟨hnz, hrate, hc1, hc2, hi1, hi2⟩ := ih R (p / 11) hR'
    have hdiv : p / 11 ^ (rest.length + 1) = p / 11 / 11 ^ rest.length := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    have hmon : (MixedComplexRecipe.jet C (j :: rest) R).monomial p =
        mixedMonomialShift ((MixedComplexRecipe.jet C rest R).monomial (p / 11)) (p % 11) := rfl
    obtain ⟨hsr, hs1, hs2, hs3, hs4⟩ :=
      mlb_cmp_shift_bounds ((MixedComplexRecipe.jet C rest R).monomial (p / 11)) (p % 11)
    rw [List.length_cons, hdiv, hmon]
    refine ⟨hnz, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsr, hrate]
    · omega
    · omega
    · omega
    · omega

private lemma mlb_cmp_cluster_bound {S : MixedSpec} {c₀ : ℝ}
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hc₀ : 0 ≤ c₀) {a q : ℕ} {ν : ℝ} (x : MixedCoefficientPoint S) (H : ℂ)
    (hne : mixedTreeClusterSum c₀ ν a q x H ≠ 0) :
    0 ≤ ν ∧ a ≤ ⌊2 * ν / S.fastLower⌋₊ := by
  have hex : ∃ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ ∧
      (mixedCollisionCluster T.cost c₀ ν).card = a + 1 := by
    by_contra hno
    apply hne
    unfold mixedTreeClusterSum
    refine (tsum_congr (fun T => ?_)).trans tsum_zero
    rw [if_neg (fun h => hno ⟨T, h⟩)]
  obtain ⟨T, hT1, hT2⟩ := hex
  have hν : 0 ≤ ν := mixedMainCharge_nonneg hrates hc₀ T hT1
  have hcard := mixedCollisionCluster_card_le (c₀ := c₀) (ν := ν) (lam := S.fastLower)
    S.fastLower_positive T (fun j j' => mixedMainCost_pair_lower hrates hfast hc₀ T j j')
  exact ⟨hν, by omega⟩

private lemma mlb_cmp_base_cases {S : MixedSpec} [Countable (OrderedMixedTree S)] {c₀ : ℝ}
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hc₀ : 0 < c₀) (b : ℕ)
    (hb : ∃ x oL oW, (mixedComparableComplexRecipe S c₀).coefficient b x oL oW ≠ 0) :
    ∃ i : MixedComparableIndex S c₀, mixedComparableNumbering S c₀ i = b ∧
      (mixedComparableComplexRecipe S c₀).monomial b = mixedComparableMonomial c₀ i ∧
      ∀ (ν : mixedTreeChargeSet S c₀) (a' q : ℕ), i = some ⟨ν, a', q⟩ →
        a' ≤ ⌊2 * (ν : ℝ) / S.fastLower⌋₊ := by
  classical
  obtain ⟨x0, oL0, oW0, hne⟩ := hb
  have h : ∃ i, mixedComparableNumbering S c₀ i = b := by
    by_contra hno
    apply hne
    unfold mixedComparableComplexRecipe
    dsimp only
    rw [dif_neg hno]
  refine ⟨h.choose, h.choose_spec, ?_, ?_⟩
  · unfold mixedComparableComplexRecipe
    dsimp only
    rw [dif_pos h]
  · intro ν a' q hi
    have hne' := hne
    unfold mixedComparableComplexRecipe at hne'
    dsimp only at hne'
    rw [dif_pos h, hi] at hne'
    dsimp only at hne'
    exact (mlb_cmp_cluster_bound hrates hfast hc₀.le _ _ hne').2

/-- Cluster bound of a jet term: when the clock power of a term of charge `ν` exceeds the cluster
estimate `⌊2ν / fastLower⌋₊`, its coefficient vanishes identically. Source: `08-mixed.tex:453–517`
(the cluster support bound with the derivative shift of `ComparableJetSummable`). -/
private theorem mlb_term_clock_bound (X : MixedComparableChart G c₀ word A)
    (hC : (mixedTreeSize G).Compatible C) (p : ℕ) (ν : ℝ) (hν : 0 ≤ ν)
    (hq : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 0 +
      c₀ * ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 = ν) :
    ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 0 ≤
        ⌊2 * ν / S.fastLower⌋₊ ∨
      ∀ (x : MixedCoefficientPoint S) (oL oW : ℂ),
        (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p x oL oW = 0 := by
  by_cases hz : ∀ (x : MixedCoefficientPoint S) (oL oW : ℂ),
      (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p x oL oW = 0
  · exact Or.inr hz
  · left
    have hnz : mlbCmpNonzero (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) p := by
      unfold mlbCmpNonzero
      push_neg at hz
      exact hz
    obtain ⟨hbnz, hrate, hc1, -, -, -⟩ :=
      mlb_cmp_jet_shape C word (mixedComparableComplexRecipe S c₀) p hnz
    obtain ⟨i, -, hmono, hbound⟩ := mlb_cmp_base_cases X.rates_pos X.fast_rates X.ratio_pos
      (p / 11 ^ word.length) hbnz
    have hrt0 := congrFun hrate 0
    have hrt1 := congrFun hrate 1
    rw [hmono] at hc1 hrt0 hrt1
    rcases i with _ | ⟨ν', a', q'⟩
    · have h0 : (mixedComparableMonomial (S := S) c₀ none).clockPower 0 = 0 := rfl
      rw [h0] at hc1
      exact hc1.trans (Nat.zero_le _)
    · have hc' : (mixedComparableMonomial (S := S) c₀ (some ⟨ν', a', q'⟩)).clockPower 0 = a' := rfl
      have hr0 : (mixedComparableMonomial (S := S) c₀ (some ⟨ν', a', q'⟩)).rate 0 = (ν' : ℝ) := rfl
      have hr1 : (mixedComparableMonomial (S := S) c₀ (some ⟨ν', a', q'⟩)).rate 1 = 0 := rfl
      rw [hc'] at hc1
      rw [hr0] at hrt0
      rw [hr1] at hrt1
      have hνeq : ν = (ν' : ℝ) := by
        rw [← hq, hrt0, hrt1]
        ring
      rw [hνeq]
      exact hc1.trans (hbound ν' a' q' rfl)

/-! Zero-charge copies of the inverse-clock identities (the `hpos` hypothesis is not needed when the charge is zero). -/
/-- The formal exponential at rate zero is the unit (no `hpos`). -/
private theorem mlb0_formalDecayRate_zero {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (q : ClockExpression D r primary) :
    (formalDecayRate D q 0 : FlagArray m n b) = 1 := by
  cases q with
  | primary i => simp [formalDecayRate, mlb_flagMonomial_zero, mlb_flagConstant_one]
  | ordinary v => simp [formalDecayRate, mlb_flagConstant_one]

private theorem mlb0_slot_h0 (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (hlt : X.rooms.size ν + 1 < X.rooms.size ν + m + 2) :
    (X.rooms.presentation ν hν).flagEvaluation (fun y => y.1 ⟨X.rooms.size ν + 1, hlt⟩) =
      flagMonomial m (F.coefficient (mixedLeadNode A)) *
        flagConstant m (fun t => (((Real.exp (-(D.background t (mixedLeadNode A)))) : ℝ) : ℂ) /
          (mixedLeadCoeff A : ℂ)) := by
  have hexp : (X.rooms.presentation ν hν).exponent ⟨X.rooms.size ν + 1, hlt⟩ =
      F.coefficient (mixedLeadNode A) := by
    simp only [MixedChargeRooms.presentation, mixedChargePresentation, mixedExponent, Nat.not_succ_le_self,
      if_false, Fin.val_mk, if_true]
  have hagree : ∀ᶠ s in nhds b, X.extension.background (complexify s) (mixedLeadNode A) =
      (D.background s (mixedLeadNode A) : ℂ) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds b X.extension.radius_positive)
      (fun s hs => X.extension.real_agreement s hs (mixedLeadNode A))
  have hfac : (fun s : Space n => (X.rooms.presentation ν hν).factor ⟨X.rooms.size ν + 1, hlt⟩ (complexify s)) =ᶠ[nhds b]
      (fun s : Space n => (((Real.exp (-(D.background s (mixedLeadNode A)))) : ℝ) : ℂ) /
          (mixedLeadCoeff A : ℂ)) := by
    filter_upwards [hagree] with s hs
    simp only [MixedChargeRooms.presentation, mixedChargePresentation, mixedFactor, Nat.not_succ_le_self,
      if_false, Fin.val_mk, if_true]
    rw [hs]
    push_cast
    rfl
  rw [FlagPresentation.flagEvaluation_coordinate, hexp, mlb_flagConstant_congr hfac]

private theorem mlb0_formalClock_G (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (hlt : ∀ l : Fin m, X.rooms.size ν + 2 + l.val < X.rooms.size ν + m + 2)
    (hlt0 : X.rooms.size ν + 1 < X.rooms.size ν + m + 2)
    (hb : complexify b ∈ (X.rooms.presentation ν hν).ordinaryDomain) :
    formalScale D (mixedLeadNode A) * (X.rooms.presentation ν hν).flagEvaluation
        (fun y => (mixedLeadCoeff A : ℂ) * (1 + mixedTheta X.data (X.rooms.size ν) y)) =
      (formalClock D (A.clockExpression 0) : FlagArray m n b) := by
  have hA : (mixedLeadCoeff A : ℝ) ≠ 0 := (mixedLeadCoeff_pos A).ne'
  have hanalO : AnalyticAt ℝ (fun t => ((clockOrdinaryPart (A.clockExpression 0) t : ℝ) : ℂ)) b :=
    (Complex.ofRealCLM.analyticAt _).comp (mlb_analyticAt_clockOrdinaryPart (A.clockExpression 0))
  have hagreeO : ∀ᶠ t in nhds b, (X.data.clock 0).value (complexify t) =
      ((clockOrdinaryPart (A.clockExpression 0) t : ℝ) : ℂ) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds b X.extension.radius_positive)
      (fun t ht => (X.data.clock 0).real_agreement t ht)
  have hfunO : (fun t => (mixedLeadCoeff A : ℂ) * (X.data.clock 0).value (complexify t)) =ᶠ[nhds b]
      (fun t => (mixedLeadCoeff A : ℂ) * ((clockOrdinaryPart (A.clockExpression 0) t : ℝ) : ℂ)) := by
    filter_upwards [hagreeO] with t ht
    rw [ht]
  have hO : (flagConstant m (fun t => (mixedLeadCoeff A : ℂ) * (X.data.clock 0).value (complexify t)) :
      FlagArray m n b) = flagConstant m (fun _ => (mixedLeadCoeff A : ℂ)) *
        flagConstant m (fun t => ((clockOrdinaryPart (A.clockExpression 0) t : ℝ) : ℂ)) := by
    rw [mlb_flagConstant_congr hfunO,
      mlb_flagConstant_mul (analyticAt_const : AnalyticAt ℝ (fun _ : Space n => (mixedLeadCoeff A : ℂ)) b)
        hanalO]
  -- the per-slot identities of the ratio terms
  have hT : ∀ l : Fin m, formalScale D (mixedLeadNode A) *
      (flagConstant m (fun _ => (mixedLeadCoeff A : ℂ) * (mixedRatioCoeff A l : ℂ)) *
        (X.rooms.presentation ν hν).flagEvaluation (fun y => y.1 ⟨X.rooms.size ν + 2 + l.val, hlt l⟩)) =
      (if l = mixedLeadNode A then 0 else
        flagConstant m (fun _ => ((clockCoefficients (A.clockExpression 0) l : ℝ) : ℂ)) * formalScale D l) := by
    intro l
    by_cases hl : l = mixedLeadNode A
    · subst hl
      simp [mixedRatioCoeff, mlb_flagConstant_zero]
    · have hcl : (mixedLeadCoeff A : ℂ) * (mixedRatioCoeff A l : ℂ) =
          ((clockCoefficients (A.clockExpression 0) l : ℝ) : ℂ) := by
        rw [mlb_clockCoefficients_first, mixedRatioCoeff, if_neg hl]
        have hA' : (mixedLeadCoeff A : ℂ) ≠ 0 := by exact_mod_cast hA
        push_cast
        field_simp
      rw [show (fun _ : Space n => (mixedLeadCoeff A : ℂ) * (mixedRatioCoeff A l : ℂ)) =
          fun _ => ((clockCoefficients (A.clockExpression 0) l : ℝ) : ℂ) from funext fun _ => hcl]
      simp only [hl, if_false]
      by_cases hw : (mixedPrimary A).coefficient l = 0
      · have hc0 : clockCoefficients (A.clockExpression 0) l = 0 := by
          rw [mlb_clockCoefficients_first, hw]
        rw [hc0]
        simp [mlb_flagConstant_zero]
      · rw [mlb_slot_ratio X ν hν l ⟨hl, hw⟩ (hlt l), mul_left_comm, mlb_formalScale_ratio]
  have hci : (clockCoefficients (A.clockExpression 0) (mixedLeadNode A) : ℝ) = mixedLeadCoeff A := by
    rw [mlb_clockCoefficients_first]
    rfl
  have hZ : formalScale D (mixedLeadNode A) *
      ((flagConstant m (fun _ => (mixedLeadCoeff A : ℂ)) *
          flagConstant m (fun t => ((clockOrdinaryPart (A.clockExpression 0) t : ℝ) : ℂ))) *
        (flagMonomial m (F.coefficient (mixedLeadNode A)) *
          flagConstant m (fun t => (((Real.exp (-(D.background t (mixedLeadNode A))) : ℝ) : ℂ) /
            (mixedLeadCoeff A : ℂ)))) ) =
      flagConstant m (fun t => ((clockOrdinaryPart (A.clockExpression 0) t : ℝ) : ℂ)) := by
    have hh := mlb_formalScale_h0 (D := D) (mixedLeadNode A) (mixedLeadCoeff A) hA
    linear_combination (flagConstant m (fun t => ((clockOrdinaryPart (A.clockExpression 0) t : ℝ) : ℂ)) :
      FlagArray m n b) * hh
  have hsplit : ∀ f : Fin m → FlagArray m n b,
      ∑ l : Fin m, (if l = mixedLeadNode A then 0 else f l) = ∑ j, f j - f (mixedLeadNode A) := by
    intro f
    have h1 : ∀ l, (if l = mixedLeadNode A then 0 else f l) =
        f l - (if l = mixedLeadNode A then f l else 0) := fun l => by
      split_ifs <;> simp
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [mlb_G_decomp X ν hν hb hlt hlt0, mlb0_slot_h0 X ν hν hlt0, hO, mlb_formalClock_eq, mul_add,
    mul_add, Finset.mul_sum, Finset.sum_congr rfl (fun l _ => hT l), hZ, hsplit]
  have hfi : flagConstant m (fun _ => ((clockCoefficients (A.clockExpression 0) (mixedLeadNode A) : ℝ) : ℂ)) *
      formalScale D (mixedLeadNode A) = flagConstant m (fun _ => (mixedLeadCoeff A : ℂ)) *
        formalScale D (mixedLeadNode A) := by
    rw [hci]
  rw [hfi]
  ring

private theorem mlb0_clock_mul_inv (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (hC : (mixedTreeSize G).Compatible C)
    (hlt : ∀ l : Fin m, X.rooms.size ν + 2 + l.val < X.rooms.size ν + m + 2)
    (hlt0 : X.rooms.size ν + 1 < X.rooms.size ν + m + 2)
    (hb : complexify b ∈ (X.rooms.presentation ν hν).ordinaryDomain) :
    (formalClock D (A.clockExpression 0) : FlagArray m n b) *
      (X.rooms.presentation ν hν).flagEvaluation (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
        ComplexSpace n => y.1 ⟨X.rooms.size ν + 1, hlt0⟩ * (1 + mixedTheta X.data (X.rooms.size ν) y)⁻¹) = 1 := by
  have hA : (mixedLeadCoeff A : ℝ) ≠ 0 := (mixedLeadCoeff_pos A).ne'
  have hθ := mlb_theta_pair X ν hν hC
  have hunit := IsUnit.of_mul_eq_one _ hθ
  have hH1 := mlb0_formalClock_G X ν hν hlt hlt0 hb
  have hG := mlb_flagEval_scale (X.rooms.presentation ν hν) (mixedLeadCoeff A : ℂ)
    (mlb_theta_SA X ν hν hC)
  have hw := (X.rooms.presentation ν hν).flagEvaluation_mul
    (mlb_sa_coord (X.rooms.presentation ν hν) ⟨X.rooms.size ν + 1, hlt0⟩) (mlb_theta_inv_SA X ν hν hC)
  have h0 := mlb0_slot_h0 X ν hν hlt0
  have hS0 := mlb_formalScale_h0 (D := D) (mixedLeadNode A) (mixedLeadCoeff A) hA
  rw [← hH1, hG, hw, h0]
  linear_combination (((X.rooms.presentation ν hν).flagEvaluation (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
      ComplexSpace n => 1 + mixedTheta X.data (X.rooms.size ν) y)) *
    ((X.rooms.presentation ν hν).flagEvaluation (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
      ComplexSpace n => (1 + mixedTheta X.data (X.rooms.size ν) y)⁻¹))) * hS0 + hθ

private theorem mlb0_inv_clock0 (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (hC : (mixedTreeSize G).Compatible C)
    (hlt : ∀ l : Fin m, X.rooms.size ν + 2 + l.val < X.rooms.size ν + m + 2)
    (hlt0 : X.rooms.size ν + 1 < X.rooms.size ν + m + 2)
    (hb : complexify b ∈ (X.rooms.presentation ν hν).ordinaryDomain) :
    Ring.inverse (formalClock D (A.clockExpression 0) : FlagArray m n b) =
      (X.rooms.presentation ν hν).flagEvaluation (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
        ComplexSpace n => y.1 ⟨X.rooms.size ν + 1, hlt0⟩ * (1 + mixedTheta X.data (X.rooms.size ν) y)⁻¹) := by
  have hA : (mixedLeadCoeff A : ℝ) ≠ 0 := (mixedLeadCoeff_pos A).ne'
  have hθ := mlb_theta_pair X ν hν hC
  have hunit := IsUnit.of_mul_eq_one _ hθ
  have hH1 := mlb0_formalClock_G X ν hν hlt hlt0 hb
  have hG := mlb_flagEval_scale (X.rooms.presentation ν hν) (mixedLeadCoeff A : ℂ)
    (mlb_theta_SA X ν hν hC)
  have hw := (X.rooms.presentation ν hν).flagEvaluation_mul
    (mlb_sa_coord (X.rooms.presentation ν hν) ⟨X.rooms.size ν + 1, hlt0⟩) (mlb_theta_inv_SA X ν hν hC)
  have h0 := mlb0_slot_h0 X ν hν hlt0
  have hS0 := mlb_formalScale_h0 (D := D) (mixedLeadNode A) (mixedLeadCoeff A) hA
  have hcw := mlb0_clock_mul_inv X ν hν hC hlt hlt0 hb
  have hunitc := IsUnit.of_mul_eq_one _ hcw
  calc Ring.inverse (formalClock D (A.clockExpression 0) : FlagArray m n b)
      = Ring.inverse (formalClock D (A.clockExpression 0) : FlagArray m n b) *
          ((formalClock D (A.clockExpression 0) : FlagArray m n b) * _) := by rw [hcw, mul_one]
    _ = _ := by
      rw [← mul_assoc, Ring.inverse_mul_cancel _ hunitc, one_mul]

/-- The zero-charge term identity: a term of charge `0` with no clock power has the flag evaluation
of its charge summand. Source: `08-mixed.tex:1366–1408`, zero-charge branch. -/
private theorem mlb_term_identity_zero (X : MixedComparableChart G c₀ word A)
    (hC : (mixedTreeSize G).Compatible C) (sign : Bool) (p : ℕ) (ν : ℝ) (hν : 0 ≤ ν) (hν0 : ν = 0)
    (hq : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 0 +
      c₀ * ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 = ν)
    (h1 : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 1 = 0)
    (h2 : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower 1 = 0)
    (h3 : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).detuningPower = 0)
    (h4 : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inverseDetuningPower
      = 0)
    (hclock : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 0 = 0)
    (hprop : clockCoefficients (A.clockExpression 1) = c₀ • clockCoefficients (A.clockExpression 0))
    (hlt : ∀ l : Fin m, X.rooms.size ν + 2 + l.val < X.rooms.size ν + m + 2)
    (hlt0 : X.rooms.size ν + 1 < X.rooms.size ν + m + 2)
    (hb : complexify b ∈ (X.rooms.presentation ν hν).ordinaryDomain)
    (hbX : complexify b ∈ X.data.ordinaryDomain) :
    mixedTerm ((fun _ => (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C)
        (mixedRegime A)) A sign p =
      (X.rooms.presentation ν hν).flagEvaluation (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) ×
        ComplexSpace n => mixedChargeSummand X.data
          (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν
          (X.rooms.size ν) p y) := by
  subst hν0
  have hle : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 0 ≤
      ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower 0 := by
    rw [hclock]
    exact Nat.zero_le _
  have hclkpart : ∀ y : (Fin (X.rooms.presentation 0 hν).count → ℂ) × ComplexSpace n,
      mixedClockPart X.data 0 (X.rooms.size 0)
          ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p) y =
        (y.1 ⟨X.rooms.size 0 + 1, hlt0⟩ * (1 + mixedTheta X.data (X.rooms.size 0) y)⁻¹) ^
          ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower 0 := by
    intro y
    unfold mixedClockPart
    rw [if_pos rfl, if_pos hle, hclock, Nat.sub_zero]
    rfl
  obtain ⟨V, hVopen, hbV, hh⟩ := mlb_coef_analytic X hC p
  have hcoefSA := mlb_sa_ordinary (X.rooms.presentation 0 hν)
    (fun w => (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p
      (mixedComplexLayout C (fun j => (X.data.bounded j).value w)).2
      ((X.data.clock 0).value w) ((X.data.clock 1).value w)) hVopen hbV hh
  have hexpSA := mlb_sa_ordinary (X.rooms.presentation 0 hν)
    (fun w => Complex.exp (-(((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 :
      ℂ) * mixedDetuning X.data c₀ w))
    (isOpen_mixedChartData_ordinaryDomain X.data) hbX (mlb_detuning_exp_analytic X _)
  have hhSA : (X.rooms.presentation 0 hν).SmallAnalytic
      (fun y : (Fin (X.rooms.presentation 0 hν).count → ℂ) × ComplexSpace n =>
        y.1 ⟨X.rooms.size 0 + 1, hlt0⟩ * (1 + mixedTheta X.data (X.rooms.size 0) y)⁻¹) :=
    mlb_sa_mul _ (mlb_sa_coord _ ⟨X.rooms.size 0 + 1, hlt0⟩) (mlb_theta_inv_SA X 0 hν hC)
  have hpowSA := mlb_sa_pow _ hhSA (((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower 0)
  have hprodSA := mlb_sa_mul _ hexpSA hpowSA
  have hmon : (mixedMonomialArray A ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p) :
      FlagArray m n b) =
      (X.rooms.presentation 0 hν).flagEvaluation (fun y : (Fin (X.rooms.presentation 0 hν).count → ℂ) ×
        ComplexSpace n => Complex.exp (-(((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate
          1 : ℂ) * mixedDetuning X.data c₀ y.2) *
          (y.1 ⟨X.rooms.size 0 + 1, hlt0⟩ * (1 + mixedTheta X.data (X.rooms.size 0) y)⁻¹) ^
            ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower 0) := by
    rw [mlb_monomial_formal _ 0 c₀ hq h1 h2 h3 h4 hprop, hclock, pow_zero, one_mul,
      mlb0_formalDecayRate_zero, one_mul, mlb0_inv_clock0 X 0 hν hC hlt hlt0 hb,
      ← mlb_flagEval_pow _ hhSA, FlagPresentation.flagEvaluation_mul _ hexpSA hpowSA,
      mlb_detuning_flag X 0 hν _ hbX]
  unfold mixedTerm
  show flagConstant m (mixedTermFunction ((MixedComplexRecipe.jet C word
      (mixedComparableComplexRecipe S c₀)).restrict C) A sign p) *
      mixedMonomialArray A ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p) = _
  rw [mlb_coef_flag X hC sign p 0 hν, hmon, ← FlagPresentation.flagEvaluation_mul _ hcoefSA hprodSA]
  congr 1
  funext y
  unfold mixedChargeSummand
  rw [if_pos ⟨hq, h1, h2, h3, h4⟩, hclkpart y]
  ring

/-- A jet term whose coefficient function vanishes is the zero flag array. -/
private theorem mlb_term_eq_zero_of_coeff (X : MixedComparableChart G c₀ word A) (sign : Bool) (p : ℕ)
    (hz0 : ∀ (x : MixedCoefficientPoint S) (oL oW : ℂ),
      (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p x oL oW = 0) :
    mixedTerm ((fun _ => (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C)
        (mixedRegime A)) A sign p = 0 := by
  have hfun : mixedTermFunction ((fun _ => (MixedComplexRecipe.jet C word
      (mixedComparableComplexRecipe S c₀)).restrict C) (mixedRegime A)) A sign p = fun _ => 0 := by
    funext t
    exact hz0 _ _ _
  unfold mixedTerm
  rw [hfun, mlb_flagConstant_zero, zero_mul]

/-- A charge summand of a term whose coefficient vanishes identically is the zero function. -/
private theorem mlb_chargeSummand_eq_zero_of_coeff {E : FlagChartExtension D} (Y : MixedChartData A E)
    (R : MixedComplexRecipe S) (c₀ ν : ℝ) (P p : ℕ)
    (hz0 : ∀ (x : MixedCoefficientPoint S) (oL oW : ℂ), R.coefficient p x oL oW = 0) :
    mixedChargeSummand Y R c₀ ν P p = fun _ => 0 := by
  funext y
  unfold mixedChargeSummand
  split_ifs <;> simp [hz0]

/-- A charge summand whose charge, second-clock or detuning condition fails vanishes. -/
private theorem mlb_chargeSummand_zero {E : FlagChartExtension D} (Y : MixedChartData A E)
    (R : MixedComplexRecipe S) (c₀ ν : ℝ) (P p : ℕ) (y : (Fin (P + m + 2) → ℂ) × ComplexSpace n)
    (h : ¬ ((R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν ∧ (R.monomial p).clockPower 1 = 0 ∧
      (R.monomial p).inversePower 1 = 0 ∧ (R.monomial p).detuningPower = 0 ∧
      (R.monomial p).inverseDetuningPower = 0)) :
    mixedChargeSummand Y R c₀ ν P p y = 0 := by
  unfold mixedChargeSummand
  rw [if_neg h]

set_option maxHeartbeats 1000000 in
/-- Per term: the coefficient at `e` of a term of the restricted jet recipe is the coefficient of
the flag evaluation of its charge summand. Terms of another charge or with a second-clock or detuning
power have zero coefficient; the nonzero-charge case uses `mlb_term_summand` and the clock-size
bound `mlb_term_zero_of_clock`. -/
private theorem mlb_term_coeff_flag (X : MixedComparableChart G c₀ word A)
    (hC : (mixedTreeSize G).Compatible C) (sign : Bool) (e : Space m) (hν : 0 ≤ mixedLeadCharge A e)
    (p : ℕ) :
    (mixedTerm ((fun _ => (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C)
        (mixedRegime A)) A sign p).coeff (exponentOfCoordinates m e) =
      ((X.rooms.presentation _ hν).flagEvaluation (fun y : (Fin (X.rooms.presentation _ hν).count → ℂ) ×
        ComplexSpace n => mixedChargeSummand X.data
          (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ (mixedLeadCharge A e)
          (X.rooms.size (mixedLeadCharge A e)) p y)).coeff (exponentOfCoordinates m e) := by
  classical
  by_cases hgood : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 0 +
      c₀ * ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 =
        mixedLeadCharge A e ∧
      ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 1 = 0 ∧
      ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower 1 = 0 ∧
      ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).detuningPower = 0 ∧
      ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inverseDetuningPower = 0
  · obtain ⟨hq, h1, h2, h3, h4⟩ := hgood
    have hb : complexify b ∈ (X.rooms.presentation _ hν).ordinaryDomain :=
      (mixedBoxRoom_open_mem X hC).2.1.1
    have hbX : complexify b ∈ X.data.ordinaryDomain := (mixedBoxRoom_open_mem X hC).2.1.1
    have hlt : ∀ l : Fin m, X.rooms.size (mixedLeadCharge A e) + 2 + l.val <
        X.rooms.size (mixedLeadCharge A e) + m + 2 := fun l => by
      have := l.isLt
      omega
    have hlt0 : X.rooms.size (mixedLeadCharge A e) + 1 < X.rooms.size (mixedLeadCharge A e) + m + 2 := by
      omega
    have hsum := mlb_term_clock_bound X hC p (mixedLeadCharge A e) hν hq
    have hz : (fun y : (Fin (X.rooms.presentation _ hν).count → ℂ) × ComplexSpace n =>
        mixedChargeSummand X.data (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀
          (mixedLeadCharge A e) (X.rooms.size (mixedLeadCharge A e)) p y) =
        fun y => (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p
            (mixedComplexLayout C (fun j => (X.data.bounded j).value y.2)).2
            ((X.data.clock 0).value y.2) ((X.data.clock 1).value y.2) *
          Complex.exp (-((((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 : ℝ) : ℂ)
            * mixedDetuning X.data c₀ y.2) *
          mixedClockPart X.data (mixedLeadCharge A e) (X.rooms.size (mixedLeadCharge A e))
            ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p) y := by
      funext y
      unfold mixedChargeSummand
      rw [if_pos ⟨hq, h1, h2, h3, h4⟩]
    by_cases hν0 : mixedLeadCharge A e = 0
    · rcases hsum with hle | hzero
      · have hclock : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 0
            = 0 := by
          rw [hν0] at hle
          simpa using hle
        rw [mlb_term_identity_zero X hC sign p (mixedLeadCharge A e) hν hν0 hq h1 h2 h3 h4 hclock X.proportional
          hlt hlt0 hb hbX]
      · have hfun := mlb_term_eq_zero_of_coeff X sign p hzero
        have hR := mlb_chargeSummand_eq_zero_of_coeff X.data (MixedComplexRecipe.jet C word
          (mixedComparableComplexRecipe S c₀)) c₀ (mixedLeadCharge A e) (X.rooms.size (mixedLeadCharge A e)) p hzero
        simp only [hfun, hR, mlb_flagEval_zero, Hilbert16.Retest.CoefficientArray.coeff_zero]
    · by_cases hk : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 0 -
          ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower 0 ≤
            X.rooms.size (mixedLeadCharge A e)
      · rw [mlb_term_summand X hC sign p (mixedLeadCharge A e) hν hν0 hq h1 h2 h3 h4 X.proportional hk hlt
          hlt0 hb hbX, hz]
        rfl
      · rcases hsum with hle | hzero
        · exact absurd ((Nat.sub_le _ _).trans (hle.trans ((Nat.floor_le_ceil _).trans
            (X.rooms.size_bound _)))) hk
        · have hfun := mlb_term_eq_zero_of_coeff X sign p hzero
          have hR := mlb_chargeSummand_eq_zero_of_coeff X.data (MixedComplexRecipe.jet C word
            (mixedComparableComplexRecipe S c₀)) c₀ (mixedLeadCharge A e) (X.rooms.size (mixedLeadCharge A e))
            p hzero
          simp only [hfun, hR, mlb_flagEval_zero, Hilbert16.Retest.CoefficientArray.coeff_zero]
  · by_cases hq : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 0 +
        c₀ * ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 =
          mixedLeadCharge A e
    · have hbad : mlbBad ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p) := by
        unfold mlbBad
        by_contra hcon
        push_neg at hcon
        exact hgood ⟨hq, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2⟩
      have hfun : mixedTermFunction ((fun _ => (MixedComplexRecipe.jet C word
          (mixedComparableComplexRecipe S c₀)).restrict C) (mixedRegime A)) A sign p = fun _ => 0 := by
        funext t
        exact mlb_jet_bad C word p hbad _ _ _
      have hL : mixedTerm ((fun _ => (MixedComplexRecipe.jet C word
          (mixedComparableComplexRecipe S c₀)).restrict C) (mixedRegime A)) A sign p = 0 := by
        unfold mixedTerm
        rw [hfun, mlb_flagConstant_zero, zero_mul]
      have hR : (fun y : (Fin (X.rooms.presentation _ hν).count → ℂ) × ComplexSpace n =>
          mixedChargeSummand X.data (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀
            (mixedLeadCharge A e) (X.rooms.size (mixedLeadCharge A e)) p y) = fun _ => 0 :=
        funext fun y => mlb_chargeSummand_zero _ _ _ _ _ p y hgood
      simp only [hL, hR, mlb_flagEval_zero, Hilbert16.Retest.CoefficientArray.coeff_zero]
    · rw [mlb_term_coeff_zero_of_charge word c₀ X.proportional sign e p hq]
      have hR : (fun y : (Fin (X.rooms.presentation _ hν).count → ℂ) × ComplexSpace n =>
          mixedChargeSummand X.data (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀
            (mixedLeadCharge A e) (X.rooms.size (mixedLeadCharge A e)) p y) = fun _ => 0 :=
        funext fun y => mlb_chargeSummand_zero _ _ _ _ _ p y hgood
      simp only [hR, mlb_flagEval_zero, Hilbert16.Retest.CoefficientArray.coeff_zero]
      rfl


private def mlb_polydiscTaylorIndexEquiv (n : ℕ) :
    (Σ m : ℕ, Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) where
  toFun p := Fin.snoc p.2 p.1
  invFun α := ⟨α (Fin.last n), Fin.init α⟩
  left_inv p := by
    rcases p with ⟨m, β⟩
    simp
  right_inv α := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc, Fin.init]

/-- Geometric series over multi-indices with ratios in `[0, 1)`. -/
private theorem mlb_summable_geom_pi {n : ℕ} (r : Fin n → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) :
    Summable (fun α : Fin n → ℕ => ∏ i, r i ^ α i) := by
  induction n with
  | zero =>
    classical
    have : Fintype (Fin 0 → ℕ) := Fintype.ofSubsingleton default
    exact (hasSum_fintype (fun α : Fin 0 → ℕ => ∏ i, r i ^ α i)).summable
  | succ n ih =>
    classical
    let r' : Fin n → ℝ := fun i => r i.castSucc
    have hInner := ih r' (fun i => hr0 _) (fun i => hr1 _)
    let last : ℝ := r (Fin.last n)
    have hlast0 : 0 ≤ last := hr0 _
    have hlast1 : last < 1 := hr1 _
    let fam : (Σ _ : ℕ, Fin n → ℕ) → ℝ := fun p =>
      (∏ i, r' i ^ p.2 i) * last ^ p.1
    have hfam0 : ∀ p, 0 ≤ fam p := fun p =>
      mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (hr0 _) _) (pow_nonneg hlast0 _)
    have hsig : Summable fam := by
      rw [summable_sigma_of_nonneg hfam0]
      refine ⟨fun m => ?_, ?_⟩
      · simpa [fam, mul_comm] using hInner.mul_right (last ^ m)
      · have hEq : ∀ m, (∑' β : Fin n → ℕ, fam ⟨m, β⟩) =
            (∑' β : Fin n → ℕ, ∏ i, r' i ^ β i) * last ^ m := by
          intro m
          simp only [fam]
          rw [tsum_mul_right]
        have hC : Summable (fun m : ℕ =>
            (∑' β : Fin n → ℕ, ∏ i, r' i ^ β i) * last ^ m) :=
          (summable_geometric_of_lt_one hlast0 hlast1).mul_left _
        exact hC.congr fun m => (hEq m).symm
    let E := mlb_polydiscTaylorIndexEquiv n
    have hcomp : Summable (fun α : Fin (n + 1) → ℕ => fam (E.symm α)) :=
      (E.symm.summable_iff).2 hsig
    refine hcomp.congr fun α => ?_
    have hsplit : (∏ i : Fin (n + 1), r i ^ α i) =
        (∏ i : Fin n, r' i ^ (Fin.init α) i) * last ^ α (Fin.last n) := by
      rw [Fin.prod_univ_castSucc]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp [r', Fin.init]
      · simp [last, Fin.last]
    have hE : E.symm α = ⟨α (Fin.last n), Fin.init α⟩ := by
      simp [E, mlb_polydiscTaylorIndexEquiv]
    rw [hsplit, hE]

/-- Taylor coefficients of a locally uniformly summable series are the sums of the Taylor coefficients of
its terms, at a point with fixed ordinary part (the terms and the sum are analytic on the closed
polydisc of radius `ρ`, the terms bounded by a summable family). -/
private theorem mlb_smallTaylor_tsum {p : ℕ} {c : (Fin p → ℂ) × ComplexSpace n} {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℕ → (Fin p → ℂ) × ComplexSpace n → ℂ} {W : ℕ → ℝ} (hW : Summable W) (hW0 : ∀ q, 0 ≤ W q)
    (hg : ∀ (q : ℕ) (y : (Fin p → ℂ) × ComplexSpace n), y.2 = c.2 → (∀ t, ‖y.1 t - c.1 t‖ ≤ ρ) →
      AnalyticAt ℂ (g q) y ∧ ‖g q y‖ ≤ W q)
    (hG : ∀ y : (Fin p → ℂ) × ComplexSpace n, y.2 = c.2 → (∀ t, ‖y.1 t - c.1 t‖ ≤ ρ) →
      AnalyticAt ℂ (fun z => ∑' q, g q z) y)
    (β : Fin p → ℕ) :
    smallTaylorCoeff (fun z => ∑' q, g q z) c β = ∑' q, smallTaylorCoeff (g q) c β := by
  have hcoef : ∀ (q : ℕ) (γ : Fin p → ℕ),
      ‖smallTaylorCoeff (g q) c γ‖ ≤ W q / ρ ^ (∑ t, γ t) := fun q γ =>
    smallTaylorCoeff_norm_le_polydisc hρ (fun y h1 h2 => hg q y h1 h2) γ
  have key : ∀ X : Fin p → ℂ, ‖X‖ < ρ →
      HasSum (fun γ : Fin p → ℕ => (∑' q, smallTaylorCoeff (g q) c γ) * ∏ t, X t ^ γ t)
        (∑' q, g q (c.1 + X, c.2)) := by
    intro X hX
    have hXt : ∀ t, ‖X t‖ < ρ := fun t => lt_of_le_of_lt (norm_le_pi_norm X t) hX
    have hbound : ∀ (γ : Fin p → ℕ) (q : ℕ),
        ‖smallTaylorCoeff (g q) c γ * ∏ t, X t ^ γ t‖ ≤ W q * ∏ t, (‖X t‖ / ρ) ^ γ t := by
      intro γ q
      have h2 : ‖∏ t, X t ^ γ t‖ = ∏ t, ‖X t‖ ^ γ t := by
        simp [norm_prod, norm_pow]
      have h3 : ∏ t, (‖X t‖ / ρ) ^ γ t = (∏ t, ‖X t‖ ^ γ t) / ρ ^ (∑ t, γ t) := by
        simp only [div_pow]
        rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
      have hpos : 0 ≤ ∏ t, ‖X t‖ ^ γ t := Finset.prod_nonneg fun t _ => pow_nonneg (norm_nonneg _) _
      rw [norm_mul, h2, h3]
      calc ‖smallTaylorCoeff (g q) c γ‖ * ∏ t, ‖X t‖ ^ γ t
          ≤ (W q / ρ ^ (∑ t, γ t)) * ∏ t, ‖X t‖ ^ γ t := mul_le_mul_of_nonneg_right (hcoef q γ) hpos
        _ = W q * ((∏ t, ‖X t‖ ^ γ t) / ρ ^ (∑ t, γ t)) := by ring
    have hgeo : Summable (fun γ : Fin p → ℕ => ∏ t, (‖X t‖ / ρ) ^ γ t) :=
      mlb_summable_geom_pi _ (fun t => div_nonneg (norm_nonneg _) hρ.le)
        (fun t => (div_lt_one hρ).2 (hXt t))
    have hprod : Summable (fun x : (Fin p → ℕ) × ℕ => (∏ t, (‖X t‖ / ρ) ^ x.1 t) * W x.2) :=
      summable_mul_of_summable_norm (f := fun γ : Fin p → ℕ => ∏ t, (‖X t‖ / ρ) ^ γ t) (g := W)
        (hgeo.congr fun γ => (Real.norm_of_nonneg (Finset.prod_nonneg fun t _ =>
          pow_nonneg (div_nonneg (norm_nonneg _) hρ.le) _)).symm)
        (hW.congr fun q => (Real.norm_of_nonneg (hW0 q)).symm)
    have hF : Summable (Function.uncurry
        (fun (γ : Fin p → ℕ) (q : ℕ) => smallTaylorCoeff (g q) c γ * ∏ t, X t ^ γ t)) :=
      Summable.of_norm_bounded hprod (fun x => (hbound x.1 x.2).trans_eq (mul_comm _ _))
    have h1 : ∀ γ : Fin p → ℕ,
        Summable (fun q : ℕ => smallTaylorCoeff (g q) c γ * ∏ t, X t ^ γ t) := fun γ =>
      Summable.of_norm_bounded (hW.mul_right (∏ t, (‖X t‖ / ρ) ^ γ t)) (fun q => hbound γ q)
    have h2 : ∀ q : ℕ,
        Summable (fun γ : Fin p → ℕ => smallTaylorCoeff (g q) c γ * ∏ t, X t ^ γ t) := fun q =>
      Summable.of_norm_bounded (hgeo.mul_left (W q)) (fun γ => hbound γ q)
    have hswap : ∑' q, ∑' γ, smallTaylorCoeff (g q) c γ * ∏ t, X t ^ γ t =
        ∑' γ, ∑' q, smallTaylorCoeff (g q) c γ * ∏ t, X t ^ γ t :=
      Summable.tsum_comm' hF h1 h2
    have hL : ∀ q : ℕ, ∑' γ, smallTaylorCoeff (g q) c γ * ∏ t, X t ^ γ t = g q (c.1 + X, c.2) :=
      fun q => (hasSum_smallTaylorCoeff_polydisc hρ (fun y h1 h2 => (hg q y h1 h2).1) hXt).tsum_eq
    have hval : ∑' γ, ∑' q, smallTaylorCoeff (g q) c γ * ∏ t, X t ^ γ t =
        ∑' q, g q (c.1 + X, c.2) := by
      rw [← hswap]
      exact tsum_congr hL
    have hfun : (fun γ : Fin p → ℕ => (∑' q, smallTaylorCoeff (g q) c γ) * ∏ t, X t ^ γ t) =
        fun γ => ∑' q, smallTaylorCoeff (g q) c γ * ∏ t, X t ^ γ t := by
      funext γ
      rw [tsum_mul_right]
    rw [hfun, ← hval]
    exact hF.prod.hasSum
  have hd : ∀ X : Fin p → ℂ, ‖X‖ < ρ →
      HasSum (fun γ : Fin p → ℕ => (smallTaylorCoeff (fun z => ∑' q, g q z) c γ -
        ∑' q, smallTaylorCoeff (g q) c γ) * fastMonomial X γ) 0 := by
    intro X hX
    have hXt : ∀ t, ‖X t‖ < ρ := fun t => lt_of_le_of_lt (norm_le_pi_norm X t) hX
    have hA := key X hX
    have hB := hasSum_smallTaylorCoeff_polydisc hρ (fun y h1 h2 => hG y h1 h2) hXt
    have hsub := hB.sub hA
    rw [sub_self] at hsub
    convert hsub using 1
    funext γ
    simp only [fastMonomial]
    ring
  have hzero := multiIndexSeries_eq_zero
    (d := fun γ : Fin p → ℕ => smallTaylorCoeff (fun z => ∑' q, g q z) c γ -
      ∑' q, smallTaylorCoeff (g q) c γ) hρ hd
  have hβ := congrFun hzero β
  simpa [sub_eq_zero] using hβ

/-- The small-argument Taylor coefficient is holomorphic in the evaluation point. -/
private theorem mlb_smallTaylor_analyticAt {p n : ℕ}
    (g : (Fin p → ℂ) × ComplexSpace n → ℂ) {U : Set ((Fin p → ℂ) × ComplexSpace n)}
    (hg : AnalyticOnNhd ℂ g U) (β : Fin p → ℕ) {y : (Fin p → ℂ) × ComplexSpace n}
    (hy : y ∈ U) :
    AnalyticAt ℂ (fun z => smallTaylorCoeff g z β) y := by
  have hD : AnalyticAt ℂ (iteratedFDeriv ℂ (multiIndexList β).length g) y :=
    hg.iteratedFDeriv (multiIndexList β).length y hy
  let v : Fin (multiIndexList β).length → (Fin p → ℂ) × ComplexSpace n :=
    fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ComplexSpace n))
  let L : ContinuousMultilinearMap ℂ
      (fun _ : Fin (multiIndexList β).length => (Fin p → ℂ) × ComplexSpace n) ℂ →L[ℂ] ℂ :=
    ContinuousMultilinearMap.apply ℂ _ ℂ v
  have hmul : AnalyticAt ℂ (fun z => L (iteratedFDeriv ℂ (multiIndexList β).length g z) *
      (∏ t, ((β t).factorial : ℂ))⁻¹) y :=
    ((L.analyticAt (iteratedFDeriv ℂ (multiIndexList β).length g y)).comp hD).mul
      (analyticAt_const (v := (∏ t, ((β t).factorial : ℂ))⁻¹) (x := y))
  have hfun : (fun z => smallTaylorCoeff g z β) = fun z =>
      L (iteratedFDeriv ℂ (multiIndexList β).length g z) * (∏ t, ((β t).factorial : ℂ))⁻¹ := by
    funext z
    rw [smallTaylorCoeff, div_eq_mul_inv]
    rfl
  rw [hfun]
  exact hmul

private theorem mlb_germ_add {n : ℕ} {b : Space n} {g₁ g₂ : Space n → ℂ}
    (h₁ : AnalyticAt ℝ g₁ b) (h₂ : AnalyticAt ℝ g₂ b) :
    ordinaryGermAt b (fun t => g₁ t + g₂ t) = ordinaryGermAt b g₁ + ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  have h₃ : AnalyticAt ℝ (fun t => g₁ t + g₂ t) b := h₁.add h₂
  rw [dif_pos h₁, dif_pos h₂, dif_pos h₃]
  rfl

private theorem mlb_germ_sum {n : ℕ} {b : Space n} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (G : ι → Space n → ℂ) (hG : ∀ i ∈ s, AnalyticAt ℝ (G i) b) :
    ordinaryGermAt b (fun t => ∑ i ∈ s, G i t) = ∑ i ∈ s, ordinaryGermAt b (G i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact mlb_germ_zero
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, AnalyticAt ℝ (G i) b := fun i hi => hG i (Finset.mem_insert_of_mem hi)
    have hsum : AnalyticAt ℝ (fun t => ∑ i ∈ s, G i t) b := by
      apply Finset.analyticAt_fun_sum
      exact hs
    have hfun : (fun t => ∑ i ∈ insert a s, G i t) = fun t => G a t + ∑ i ∈ s, G i t := by
      funext t
      rw [Finset.sum_insert ha]
    rw [hfun, mlb_germ_add (hG a (Finset.mem_insert_self a s)) hsum, ih hs,
      Finset.sum_insert ha]

/-- Identity theorem on a ball: a real-analytic function vanishing near the centre vanishes on the ball. -/
private theorem mlb_eq_zero_on_ball {d : ℕ} {f : Space d → ℂ} {c : Space d} {r : ℝ} (hr : 0 < r)
    (hf : ∀ t ∈ Metric.ball c r, AnalyticAt ℝ f t) (h0 : f =ᶠ[nhds c] (0 : Space d → ℂ))
    {t : Space d} (ht : t ∈ Metric.ball c r) : f t = 0 := by
  have hc : c ∈ Metric.ball c r := Metric.mem_ball_self hr
  have hA : AnalyticOnNhd ℝ f (Metric.ball c r) := fun s hs => hf s hs
  have hEq := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball c r).isPreconnected hc h0
  exact hEq ht

/-! Openness of the wide room (copy of the private lemmas of Pending/MixedChargeRoomsBound.lean). -/
/-- The ordinary domain of chart data is open: it is a finite intersection of open domains. -/
private theorem mlb_isOpen_chartData_ordinaryDomain {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D} {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) : IsOpen Y.ordinaryDomain :=
  ((E.domain_open.inter (Y.clock 0).domain_open).inter (Y.clock 1).domain_open).inter
    (isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open)

/-- The coefficient box is open: four strict norm inequalities. -/
private theorem mlb_isOpen_coefBox (S : MixedSpec) (rE rv rp : ℝ) :
    IsOpen (mixedCoefficientBox S rE rv rp) := by
  unfold mixedCoefficientBox
  have h1 : IsOpen {x : MixedCoefficientPoint S | ‖x.1‖ < rE} :=
    isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {x : MixedCoefficientPoint S | ‖x.2.1‖ < rE} :=
    isOpen_lt (by fun_prop) continuous_const
  have h3 : IsOpen {x : MixedCoefficientPoint S | ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < rv} :=
    isOpen_lt (by fun_prop) continuous_const
  have h4 : IsOpen {x : MixedCoefficientPoint S | ‖x.2.2.2 - complexify S.parameterCenter‖ < rp} :=
    isOpen_lt (by fun_prop) continuous_const
  convert ((h1.inter h2).inter h3).inter h4 using 1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  tauto

/-- A room with explicit coefficient box, clock bound, detuning bound and holomorphy-domain
conditions is open. -/
private theorem mlb_isOpen_chartRoom {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D} {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) (c₀ : ℝ) (P : ℕ) (rA rI rP ρ Hb θ : ℝ) :
    IsOpen {y : (Fin (P + m + 2) → ℂ) × ComplexSpace n | y.2 ∈ Y.ordinaryDomain ∧
      (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2 ∈ mixedCoefficientBox S rA rI rP ∧
      ‖mixedTheta Y P y‖ < θ ∧ ‖y.1 ⟨P + 1, by omega⟩‖ < ρ ∧ ‖mixedDetuning Y c₀ y.2‖ < Hb} := by
  have hO : IsOpen Y.ordinaryDomain := mlb_isOpen_chartData_ordinaryDomain Y
  have hOs : IsOpen {y : (Fin (P + m + 2) → ℂ) × ComplexSpace n | y.2 ∈ Y.ordinaryDomain} :=
    hO.preimage continuous_snd
  have hsubB : ∀ j : Fin a, Y.ordinaryDomain ⊆ (Y.bounded j).domain := fun j w hw => by
    unfold MixedChartData.ordinaryDomain at hw
    exact Set.mem_iInter.1 hw.2 j
  have hsub0 : Y.ordinaryDomain ⊆ (Y.clock 0).domain := fun w hw => by
    unfold MixedChartData.ordinaryDomain at hw
    exact hw.1.1.2
  have hsub1 : Y.ordinaryDomain ⊆ (Y.clock 1).domain := fun w hw => by
    unfold MixedChartData.ordinaryDomain at hw
    exact hw.1.2
  have hV : ∀ j : Fin a, ContinuousOn (fun w : ComplexSpace n => (Y.bounded j).value w) Y.ordinaryDomain :=
    fun j => ((Y.bounded j).analytic.continuousOn).mono (hsubB j)
  have hC0 : ContinuousOn (fun w : ComplexSpace n => (Y.clock 0).value w) Y.ordinaryDomain :=
    ((Y.clock 0).analytic.continuousOn).mono hsub0
  have hC1 : ContinuousOn (fun w : ComplexSpace n => (Y.clock 1).value w) Y.ordinaryDomain :=
    ((Y.clock 1).analytic.continuousOn).mono hsub1
  have hLay1 : ContinuousOn (fun w : ComplexSpace n =>
      mixedComplexLayout C (fun j => (Y.bounded j).value w)) Y.ordinaryDomain := by
    unfold mixedComplexLayout
    exact continuousOn_finsetSum _ fun j _ => (hV j).smul continuousOn_const
  have hLay : ContinuousOn (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n =>
      (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2) {y | y.2 ∈ Y.ordinaryDomain} :=
    (continuous_snd.comp_continuousOn hLay1).comp continuous_snd.continuousOn (fun y hy => hy)
  have hTh : ContinuousOn (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n => mixedTheta Y P y)
      {y | y.2 ∈ Y.ordinaryDomain} := by
    unfold mixedTheta
    have hc0 : ContinuousOn (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n => (Y.clock 0).value y.2)
        {y | y.2 ∈ Y.ordinaryDomain} :=
      hC0.comp continuous_snd.continuousOn (fun y hy => hy)
    refine ContinuousOn.add (continuousOn_finsetSum _ fun l _ => ?_) (hc0.mul ?_)
    · exact continuousOn_const.mul ((continuous_apply _).comp continuous_fst).continuousOn
    · exact ((continuous_apply _).comp continuous_fst).continuousOn
  have hDe : ContinuousOn (fun y : (Fin (P + m + 2) → ℂ) × ComplexSpace n => mixedDetuning Y c₀ y.2)
      {y | y.2 ∈ Y.ordinaryDomain} := by
    unfold mixedDetuning
    exact (hC1.comp continuous_snd.continuousOn (fun y hy => hy)).sub
      (continuousOn_const.mul (hC0.comp continuous_snd.continuousOn (fun y hy => hy)))
  have hX1 : IsOpen {y : (Fin (P + m + 2) → ℂ) × ComplexSpace n | y.2 ∈ Y.ordinaryDomain ∧
      (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2 ∈ mixedCoefficientBox S rA rI rP} :=
    hLay.isOpen_inter_preimage hOs (mlb_isOpen_coefBox S rA rI rP)
  have hX2 : IsOpen {y : (Fin (P + m + 2) → ℂ) × ComplexSpace n | y.2 ∈ Y.ordinaryDomain ∧
      ‖mixedTheta Y P y‖ < θ} :=
    hTh.norm.isOpen_inter_preimage hOs isOpen_Iio
  have hX3 : IsOpen {y : (Fin (P + m + 2) → ℂ) × ComplexSpace n | y.2 ∈ Y.ordinaryDomain ∧
      ‖y.1 ⟨P + 1, by omega⟩‖ < ρ} :=
    hOs.inter (isOpen_lt (continuous_norm.comp ((continuous_apply _).comp continuous_fst))
      continuous_const)
  have hX4 : IsOpen {y : (Fin (P + m + 2) → ℂ) × ComplexSpace n | y.2 ∈ Y.ordinaryDomain ∧
      ‖mixedDetuning Y c₀ y.2‖ < Hb} :=
    hDe.norm.isOpen_inter_preimage hOs isOpen_Iio
  convert ((hX1.inter hX2).inter hX3).inter hX4 using 1
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  tauto

/-- The wide room of the charge-`ν` presentation is open. -/
private theorem mlb_isOpen_mixedWideRoom {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {E : FlagChartExtension D} (G : MixedTreeCoefficients S)
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (c₀ : ℝ) (P : ℕ) (ρ Hb : ℝ) :
    IsOpen (mixedWideRoom G Y c₀ P ρ Hb) :=
  mlb_isOpen_chartRoom Y c₀ P _ _ _ (2 * ρ) (2 * Hb) (1 / 2)

/-- The coefficient box enlarged by a factor two. -/
private theorem mlb_box_double {S : MixedSpec} {A I Pr : ℝ} {x : MixedCoefficientPoint S}
    (hx : x ∈ mixedCoefficientBox S A I Pr) : x ∈ mixedCoefficientBox S (2 * A) (2 * I) (2 * Pr) := by
  simp only [mixedCoefficientBox, Set.mem_setOf_eq] at hx ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hA : 0 ≤ A := ((norm_nonneg _).trans_lt h1).le
  have hI : 0 ≤ I := ((norm_nonneg _).trans_lt h3).le
  have hP : 0 ≤ Pr := ((norm_nonneg _).trans_lt h4).le
  exact ⟨lt_of_lt_of_le h1 (by linarith), lt_of_lt_of_le h2 (by linarith),
    lt_of_lt_of_le h3 (by linarith), lt_of_lt_of_le h4 (by linarith)⟩

/-- The base point at zero small arguments lies in the wide charge room of every radius. -/
private theorem mlb_zero_mem_wideRoom (X : MixedComparableChart G c₀ word A)
    (hC : (mixedTreeSize G).Compatible C) (P : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ((0 : Fin (P + m + 2) → ℂ), complexify b) ∈
      mixedWideRoom G X.data c₀ P ρ X.rooms.detuningBound := by
  obtain ⟨⟨hord, -⟩, hcoef, hdet⟩ := (mixedBoxRoom_open_mem X hC).2
  refine ⟨hord, mlb_box_double hcoef, ?_, ?_, ?_⟩
  · simp [mixedTheta]
  · simp only [Pi.zero_apply, norm_zero]
    linarith
  · exact lt_of_lt_of_le hdet (by linarith [X.rooms.detuningBound_pos])

/-- The complexification of the ordinary variables is continuous. -/
private theorem mlb_complexify_continuous {d : ℕ} : Continuous (complexify : Space d → ComplexSpace d) := by
  apply continuous_pi
  intro j
  exact Complex.continuous_ofReal.comp (continuous_apply j)

/-- An open set containing `(0, w₀)` contains every `(h, w)` with `h` small and `w` near `w₀`. -/
private theorem mlb_nhd_product {p : ℕ} {W : Set ((Fin p → ℂ) × ComplexSpace n)} (hW : IsOpen W)
    {w0 : ComplexSpace n} (h0 : ((0 : Fin p → ℂ), w0) ∈ W) :
    ∃ r : ℝ, 0 < r ∧ ∀ (h : Fin p → ℂ) (w : ComplexSpace n), ‖h‖ < r → dist w w0 < r → (h, w) ∈ W := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW _ h0
  refine ⟨r, hr, fun h w hh hw => hball ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq]
  refine max_lt ?_ hw
  simpa [dist_zero_right] using hh

/-- Coordinates of the small arguments are analytic at every point. -/
private theorem mlb_coord_analyticAt {P : ℕ} (t : Fin (P + m + 2))
    (y : (Fin (P + m + 2) → ℂ) × ComplexSpace n) :
    AnalyticAt ℂ (fun z : (Fin (P + m + 2) → ℂ) × ComplexSpace n => z.1 t) y :=
  ((ContinuousLinearMap.proj t : (Fin (P + m + 2) → ℂ) →L[ℂ] ℂ).analyticAt y.1).comp analyticAt_fst

/-- The theta form is analytic at every point whose ordinary part lies in the ordinary domain. -/
private theorem mlb_theta_analyticAt {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (Y : MixedChartData A E) (P : ℕ) (y : (Fin (P + m + 2) → ℂ) × ComplexSpace n)
    (hy : y.2 ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z : (Fin (P + m + 2) → ℂ) × ComplexSpace n => mixedTheta Y P z) y := by
  have hc0 : AnalyticAt ℂ (fun z : (Fin (P + m + 2) → ℂ) × ComplexSpace n => (Y.clock 0).value z.2) y :=
    ((Y.clock 0).analytic y.2 hy.1.1.2).comp analyticAt_snd
  unfold mixedTheta
  refine AnalyticAt.add ?_ (hc0.mul (mlb_coord_analyticAt _ y))
  apply Finset.analyticAt_fun_sum
  intro l _
  exact analyticAt_const.mul (mlb_coord_analyticAt _ y)

/-- The coefficient of a term of the restricted jet recipe is analytic at ordinary points of the
wide box. -/
private theorem mlb_coef_analyticAt (X : MixedComparableChart G c₀ word A) (p : ℕ) (w : ComplexSpace n)
    (hw : w ∈ X.data.ordinaryDomain)
    (hbox : (mixedComplexLayout C (fun j => (X.data.bounded j).value w)).2 ∈ cmpBox4 G) :
    AnalyticAt ℂ (fun w' => (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p
      (mixedComplexLayout C (fun j => (X.data.bounded j).value w')).2
      ((X.data.clock 0).value w') ((X.data.clock 1).value w')) w := by
  have hA := cmp_jet_coefficient_analytic G C c₀ X.ratio_pos X.rates_pos X.fast_rates word p
  have hpt : ((mixedComplexLayout C (fun j => (X.data.bounded j).value w)).2,
      ((X.data.clock 0).value w, (X.data.clock 1).value w)) ∈ cmpBox4 G ×ˢ (Set.univ : Set (ℂ × ℂ)) :=
    ⟨hbox, Set.mem_univ _⟩
  have hc0 : AnalyticAt ℂ (fun w' => (X.data.clock 0).value w') w := (X.data.clock 0).analytic w hw.1.1.2
  have hc1 : AnalyticAt ℂ (fun w' => (X.data.clock 1).value w') w := (X.data.clock 1).analytic w hw.1.2
  have hL : AnalyticAt ℂ (fun w' => (mixedComplexLayout C (fun j => (X.data.bounded j).value w')).2) w :=
    mlb_layout_analytic X C w hw
  have hz : AnalyticAt ℂ (fun x : ComplexSpace n => ((mixedComplexLayout C (fun j => (X.data.bounded j).value x)).2,
      ((X.data.clock 0).value x, (X.data.clock 1).value x))) w := hL.prod (hc0.prod hc1)
  exact AnalyticAt.comp (f := fun x : ComplexSpace n => ((mixedComplexLayout C (fun j => (X.data.bounded j).value x)).2,
      ((X.data.clock 0).value x, (X.data.clock 1).value x))) (x := w) (hA _ hpt) hz

/-- The clock part of a monomial is analytic where `1 + Θ` does not vanish. -/
private theorem mlb_clockPart_analyticAt {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (Y : MixedChartData A E) (ν : ℝ) (P : ℕ) (μ : MixedMonomial)
    (y : (Fin (P + m + 2) → ℂ) × ComplexSpace n) (hy : y.2 ∈ Y.ordinaryDomain)
    (hθ : 1 + mixedTheta Y P y ≠ 0) :
    AnalyticAt ℂ (fun z : (Fin (P + m + 2) → ℂ) × ComplexSpace n => mixedClockPart Y ν P μ z) y := by
  have hθA : AnalyticAt ℂ (fun z : (Fin (P + m + 2) → ℂ) × ComplexSpace n => 1 + mixedTheta Y P z) y :=
    analyticAt_const.add (mlb_theta_analyticAt Y P y hy)
  have hθi : AnalyticAt ℂ (fun z : (Fin (P + m + 2) → ℂ) × ComplexSpace n => (1 + mixedTheta Y P z)⁻¹) y :=
    hθA.inv hθ
  by_cases hν : ν = 0
  · have hfun : (fun z : (Fin (P + m + 2) → ℂ) × ComplexSpace n => mixedClockPart Y ν P μ z) =
        fun z => if μ.clockPower 0 ≤ μ.inversePower 0 then
          (z.1 ⟨P + 1, by omega⟩ * (1 + mixedTheta Y P z)⁻¹) ^ (μ.inversePower 0 - μ.clockPower 0)
          else 0 := by
      funext z
      unfold mixedClockPart
      simp only [hν, if_true]
    rw [hfun]
    by_cases hqp : μ.clockPower 0 ≤ μ.inversePower 0
    · simp only [if_pos hqp]
      exact ((mlb_coord_analyticAt _ y).mul hθi).pow _
    · simp only [if_neg hqp]
      exact analyticAt_const
  · by_cases hqp : μ.inversePower 0 ≤ μ.clockPower 0
    · by_cases hk : μ.clockPower 0 - μ.inversePower 0 ≤ P
      · have hfun : (fun z : (Fin (P + m + 2) → ℂ) × ComplexSpace n => mixedClockPart Y ν P μ z) =
            fun z => ((mixedLeadCoeff A : ℂ) * (1 + mixedTheta Y P z)) ^ (μ.clockPower 0 - μ.inversePower 0) *
              z.1 ⟨μ.clockPower 0 - μ.inversePower 0, by omega⟩ := by
          funext z
          unfold mixedClockPart
          simp only [hν, if_false, if_pos hqp, dif_pos hk]
        rw [hfun]
        exact ((analyticAt_const.mul hθA).pow _).mul (mlb_coord_analyticAt _ y)
      · have hfun : (fun z : (Fin (P + m + 2) → ℂ) × ComplexSpace n => mixedClockPart Y ν P μ z) =
            fun _ => 0 := by
          funext z
          unfold mixedClockPart
          simp only [hν, if_false, if_pos hqp, dif_neg hk]
        rw [hfun]
        exact analyticAt_const
    · have hfun : (fun z : (Fin (P + m + 2) → ℂ) × ComplexSpace n => mixedClockPart Y ν P μ z) =
          fun z => z.1 ⟨0, by omega⟩ * (z.1 ⟨P + 1, by omega⟩ * (1 + mixedTheta Y P z)⁻¹) ^
            (μ.inversePower 0 - μ.clockPower 0) := by
        funext z
        unfold mixedClockPart
        simp only [hν, if_false, if_neg hqp]
      rw [hfun]
      exact (mlb_coord_analyticAt _ y).mul (((mlb_coord_analyticAt _ y).mul hθi).pow _)

/-- Each charge summand is analytic at a point of the wide box (ordinary part in the domain, the
coefficient box and `1 + Θ ≠ 0`). -/
private theorem mlb_summand_analyticAt (X : MixedComparableChart G c₀ word A) (ν : ℝ) (N : ℕ) (p : ℕ)
    (y : (Fin (N + m + 2) → ℂ) × ComplexSpace n) (hy : y.2 ∈ X.data.ordinaryDomain)
    (hbox : (mixedComplexLayout C (fun j => (X.data.bounded j).value y.2)).2 ∈ cmpBox4 G)
    (hθ : 1 + mixedTheta X.data N y ≠ 0) :
    AnalyticAt ℂ (fun z : (Fin (N + m + 2) → ℂ) × ComplexSpace n => mixedChargeSummand X.data
      (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν N p z) y := by
  classical
  by_cases hcond : ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 0 +
      c₀ * ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 = ν ∧
      ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 1 = 0 ∧
      ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower 1 = 0 ∧
      ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).detuningPower = 0 ∧
      ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inverseDetuningPower = 0
  · have hfun : (fun z : (Fin (N + m + 2) → ℂ) × ComplexSpace n => mixedChargeSummand X.data
        (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν N p z) =
        fun z => (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p
            (mixedComplexLayout C (fun j => (X.data.bounded j).value z.2)).2
            ((X.data.clock 0).value z.2) ((X.data.clock 1).value z.2) *
          Complex.exp (-((((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 :
            ℝ) : ℂ) * mixedDetuning X.data c₀ z.2) *
          mixedClockPart X.data ν N ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p) z := by
      funext z
      unfold mixedChargeSummand
      rw [if_pos hcond]
    rw [hfun]
    have hc : AnalyticAt ℂ (fun z : (Fin (N + m + 2) → ℂ) × ComplexSpace n =>
        (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p
          (mixedComplexLayout C (fun j => (X.data.bounded j).value z.2)).2
          ((X.data.clock 0).value z.2) ((X.data.clock 1).value z.2)) y :=
      (mlb_coef_analyticAt X p y.2 hy hbox).comp analyticAt_snd
    have he : AnalyticAt ℂ (fun z : (Fin (N + m + 2) → ℂ) × ComplexSpace n =>
        Complex.exp (-((((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 :
          ℝ) : ℂ) * mixedDetuning X.data c₀ z.2)) y :=
      (mlb_detuning_exp_analytic X _ y.2 hy).comp analyticAt_snd
    exact (hc.mul he).mul (mlb_clockPart_analyticAt X.data ν N _ y hy hθ)
  · have hfun : (fun z : (Fin (N + m + 2) → ℂ) × ComplexSpace n => mixedChargeSummand X.data
        (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν N p z) = fun _ => 0 := by
      funext z
      unfold mixedChargeSummand
      rw [if_neg hcond]
    rw [hfun]
    exact analyticAt_const

/-- A summable majorant of the charge summands on a wide room: the termwise bound of the charge
summands (`chargeSummand_setup_local`) with the cluster constants of the contour base at the charge. -/
private theorem mlb_summand_majorant (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ W : ℕ → ℝ, Summable W ∧ (∀ q, 0 ≤ W q) ∧
      ∀ y ∈ mixedWideRoom G X.data c₀ (X.rooms.size ν) ρ X.rooms.detuningBound,
        (∀ t : Fin (X.rooms.size ν + m + 2), t.val ≤ X.rooms.size ν → ‖y.1 t‖ ≤ 1) →
        ∀ p : ℕ, ‖mixedChargeSummand X.data (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀))
          c₀ ν (X.rooms.size ν) p y‖ ≤ W p := by
  have hHb : 0 < X.rooms.detuningBound := X.rooms.detuningBound_pos
  obtain ⟨ρ0, K1, hρ0, hK1, hcl⟩ := (mixedContourBase_spec (mixedRoomData S) S rfl c₀ X.ratio_pos
    X.rates_pos X.fast_rates).2.1 ν hν (4 * X.rooms.detuningBound) (by linarith)
  obtain ⟨KB, hKB, Wc, hWc0, hWc, -, hbd⟩ := chargeSummand_setup_local G X.data word hν hHb hρ0 hK1
    X.ratio_pos X.rates_pos X.fast_rates hcl (X.rooms.size ν)
  refine ⟨ρ0 / 16, by positivity, fun p => KB * Wc (p / 11 ^ word.length), hWc.mul_left KB,
    fun p => mul_nonneg hKB (hWc0 _), ?_⟩
  intro y hy hy1 p
  have h1 := hbd 1 le_rfl y hy hy1 p
  simpa using h1

/-- Monotonicity of the coefficient box in its radii. -/
private theorem mlb_box_mono {S : MixedSpec} {A I Pr A' I' Pr' : ℝ} {x : MixedCoefficientPoint S}
    (hx : x ∈ mixedCoefficientBox S A I Pr) (hA : A ≤ A') (hI : I ≤ I') (hP : Pr ≤ Pr') :
    x ∈ mixedCoefficientBox S A' I' Pr' := by
  simp only [mixedCoefficientBox, Set.mem_setOf_eq] at hx ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hx
  exact ⟨lt_of_lt_of_le h1 (by linarith), lt_of_lt_of_le h2 (by linarith),
    lt_of_lt_of_le h3 (by linarith), lt_of_lt_of_le h4 (by linarith)⟩

/-- A germ that vanishes at an analytic representative vanishes on a neighbourhood. -/
private theorem mlb_eventually_zero_of_germ {g : Space n → ℂ} (hg : AnalyticAt ℝ g b)
    (h : ordinaryGermAt b g = 0) : g =ᶠ[nhds b] (fun _ => (0 : ℂ)) := by
  have h1 : ordinaryGermAt b g = ComplexOrdinaryGerm.ofFun g hg := by
    unfold ordinaryGermAt
    rw [dif_pos hg]
  have h2 : ordinaryGermAt b (fun _ => (0 : ℂ)) =
      ComplexOrdinaryGerm.ofFun (fun _ => (0 : ℂ)) analyticAt_const := by
    unfold ordinaryGermAt
    rw [dif_pos analyticAt_const]
  have h3 : ComplexOrdinaryGerm.ofFun g hg =
      ComplexOrdinaryGerm.ofFun (fun _ => (0 : ℂ)) analyticAt_const := by
    rw [← h1, h, ← h2, mlb_germ_zero]
  exact (ComplexOrdinaryGerm.ofFun_eq_iff hg analyticAt_const).mp h3

/-- The form `1 + Θ` does not vanish where `‖Θ‖ < 1/2`. -/
private theorem mlb_one_add_theta_ne {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    {P : ℕ} (Y : MixedChartData A E) (y : (Fin (P + m + 2) → ℂ) × ComplexSpace n)
    (h : ‖mixedTheta Y P y‖ < 1 / 2) : 1 + mixedTheta Y P y ≠ 0 := by
  intro h0
  have h1 : mixedTheta Y P y = -1 := by linear_combination h0
  rw [h1, norm_neg, norm_one] at h
  norm_num at h

/-- Uniform analyticity and a summable bound of the charge summands on a product neighbourhood of
`(0, complexify b)`: the wide room contains such a product, and on it every summand is analytic and
bounded by the summable majorant. -/
private theorem mlb_uniform_data (X : MixedComparableChart G c₀ word A) (hC : (mixedTreeSize G).Compatible C)
    (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ r : ℝ, 0 < r ∧ ∃ W : ℕ → ℝ, Summable W ∧ (∀ q, 0 ≤ W q) ∧
      (∀ z ∈ Metric.ball (0 : Fin (X.rooms.size ν + m + 2) → ℂ) r ×ˢ
          Metric.ball (complexify b : ComplexSpace n) r, z.2 ∈ X.data.ordinaryDomain) ∧
      ∀ q : ℕ, ∀ z ∈ Metric.ball (0 : Fin (X.rooms.size ν + m + 2) → ℂ) r ×ˢ
          Metric.ball (complexify b : ComplexSpace n) r,
        AnalyticAt ℂ (mixedChargeSummand X.data (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀))
          c₀ ν (X.rooms.size ν) q) z ∧
        ‖mixedChargeSummand X.data (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀))
          c₀ ν (X.rooms.size ν) q z‖ ≤ W q := by
  obtain ⟨ρ, hρ, W, hWs, hW0, hbd⟩ := mlb_summand_majorant X ν hν
  have hW : IsOpen (mixedWideRoom G X.data c₀ (X.rooms.size ν) ρ X.rooms.detuningBound) :=
    mlb_isOpen_mixedWideRoom G X.data c₀ (X.rooms.size ν) ρ X.rooms.detuningBound
  have h0 := mlb_zero_mem_wideRoom X hC (X.rooms.size ν) ρ hρ
  obtain ⟨r0, hr0, hprod⟩ := mlb_nhd_product hW h0
  have hmemW : ∀ z ∈ Metric.ball (0 : Fin (X.rooms.size ν + m + 2) → ℂ) (min r0 1) ×ˢ
      Metric.ball (complexify b : ComplexSpace n) (min r0 1),
      z ∈ mixedWideRoom G X.data c₀ (X.rooms.size ν) ρ X.rooms.detuningBound := by
    intro z hz
    rcases hz with ⟨h1, h2⟩
    have hn1 : ‖z.1‖ < min r0 1 := mem_ball_zero_iff.mp h1
    have hn2 : dist z.2 (complexify b) < min r0 1 := Metric.mem_ball.mp h2
    exact hprod z.1 z.2 (lt_of_lt_of_le hn1 (min_le_left _ _)) (lt_of_lt_of_le hn2 (min_le_left _ _))
  refine ⟨min r0 1, lt_min hr0 one_pos, W, hWs, hW0, fun z hz => (hmemW z hz).1, fun q z hz => ?_⟩
  have hzW : z ∈ mixedWideRoom G X.data c₀ (X.rooms.size ν) ρ X.rooms.detuningBound := hmemW z hz
  rcases hz with ⟨h1, h2⟩
  have hn1 : ‖z.1‖ < min r0 1 := mem_ball_zero_iff.mp h1
  rcases id hzW with ⟨hy, hbox2, hθw, -, -⟩
  have hbox : (mixedComplexLayout C (fun j => (X.data.bounded j).value z.2)).2 ∈ cmpBox4 G :=
    mlb_box_mono hbox2 (by linarith [(mixedTreeSize G).amplitude_positive])
      (by linarith [(mixedTreeSize G).input_positive]) (by linarith [(mixedTreeSize G).parameter_positive])
  have hθ : 1 + mixedTheta X.data (X.rooms.size ν) z ≠ 0 := mlb_one_add_theta_ne X.data z hθw
  refine ⟨mlb_summand_analyticAt X ν (X.rooms.size ν) q z hy hbox hθ, ?_⟩
  have hsmall : ∀ t : Fin (X.rooms.size ν + m + 2), t.val ≤ X.rooms.size ν → ‖z.1 t‖ ≤ 1 := by
    intro t _
    have := norm_le_pi_norm z.1 t
    linarith [min_le_right r0 1]
  exact hbd z hzW hsmall q

/-- The complexification of the ordinary arguments is real-analytic. -/
private theorem mlb_complexify_analyticAt (t : Space n) :
    AnalyticAt ℝ (complexify : Space n → ComplexSpace n) t := by
  rw [analyticAt_pi_iff]
  intro j
  exact (Complex.ofRealCLM.analyticAt _).comp (analyticAt_pi_iff.mp (analyticAt_id (𝕜 := ℝ)) j)

/-- The point `(0, complexify t)` depends real-analytically on `t`. -/
private theorem mlb_point_analyticAt {p : ℕ} (t : Space n) :
    AnalyticAt ℝ (fun t' : Space n => ((0 : Fin p → ℂ), complexify t')) t :=
  analyticAt_const.prod (mlb_complexify_analyticAt t)

open Classical in
/-- The germ representative of the flag evaluation of a function of the small arguments: the finite sum of
the Taylor coefficients over the matching exponents, times the ordinary factors. -/
private def mlbCoeffFun {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) (e : Space m) (g : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (t : Space n) : ℂ :=
  ∑ᶠ β : Fin P.count → ℕ, if P.Matches m le_rfl e β then
    smallTaylorCoeff g (0, complexify t) β * ∏ s, P.factor s (complexify t) ^ β s else 0

open Classical in
/-- The representative is a finite sum over the (finitely many) matching exponents. -/
private theorem mlbCoeffFun_eq_sum {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) (e : Space m) (g : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (t : Space n) :
    mlbCoeffFun P e g t = ∑ β ∈ (P.matches_finite m le_rfl e).toFinset,
      smallTaylorCoeff g (0, complexify t) β * ∏ s, P.factor s (complexify t) ^ β s := by
  unfold mlbCoeffFun
  rw [finsum_eq_sum_of_support_subset _ (s := (P.matches_finite m le_rfl e).toFinset) ?_]
  · refine Finset.sum_congr rfl fun β hβ => ?_
    have hM : P.Matches m le_rfl e β := (P.matches_finite m le_rfl e).mem_toFinset.mp hβ
    rw [if_pos hM]
  · intro β hβ
    rw [Function.mem_support] at hβ
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra hM
    exact hβ (if_neg hM)

/-- The representative of a flag evaluation is real-analytic at a point where the function is analytic
on the product neighbourhood and the ordinary part lies in the presentation's domain. -/
private theorem mlb_coeffFun_analyticAt {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) (e : Space m) (g : (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    {U : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hg : AnalyticOnNhd ℂ g U)
    (hdom : ∀ t : Space n, ((0 : Fin P.count → ℂ), complexify t) ∈ U → complexify t ∈ P.ordinaryDomain)
    (t : Space n) (ht : ((0 : Fin P.count → ℂ), complexify t) ∈ U) :
    AnalyticAt ℝ (mlbCoeffFun P e g) t := by
  have hfun : mlbCoeffFun P e g = fun t' => ∑ β ∈ (P.matches_finite m le_rfl e).toFinset,
      smallTaylorCoeff g (0, complexify t') β * ∏ s, P.factor s (complexify t') ^ β s :=
    funext fun t' => mlbCoeffFun_eq_sum P e g t'
  rw [hfun]
  apply Finset.analyticAt_fun_sum
  intro β _
  have hX : AnalyticAt ℝ (fun z : (Fin P.count → ℂ) × ComplexSpace n => smallTaylorCoeff g z β)
      ((0 : Fin P.count → ℂ), complexify t) :=
    (mlb_smallTaylor_analyticAt g hg β ht).restrictScalars (𝕜 := ℝ)
  have hsm : AnalyticAt ℝ (fun t' : Space n => smallTaylorCoeff g (0, complexify t') β) t :=
    hX.comp (f := fun t' : Space n => ((0 : Fin P.count → ℂ), complexify t')) (x := t)
      (mlb_point_analyticAt t)
  have hprod : AnalyticAt ℝ (fun t' : Space n => ∏ s, P.factor s (complexify t') ^ β s) t := by
    apply Finset.analyticAt_fun_prod
    intro s _
    exact (((P.factor_analytic s (complexify t) (hdom t ht)).restrictScalars (𝕜 := ℝ)).comp
      (mlb_complexify_analyticAt t)).pow _
  exact hsm.mul hprod

/-- The Taylor coefficients of a dominated family are summable over the family. -/
private theorem mlb_taylor_summable {p : ℕ} {c : (Fin p → ℂ) × ComplexSpace n} {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℕ → (Fin p → ℂ) × ComplexSpace n → ℂ} {W : ℕ → ℝ} (hWs : Summable W)
    (hg : ∀ (q : ℕ) (y : (Fin p → ℂ) × ComplexSpace n), y.2 = c.2 → (∀ t, ‖y.1 t - c.1 t‖ ≤ ρ) →
      AnalyticAt ℂ (g q) y ∧ ‖g q y‖ ≤ W q) (β : Fin p → ℕ) :
    Summable (fun q => smallTaylorCoeff (g q) c β) :=
  Summable.of_norm_bounded (hWs.div_const (ρ ^ (∑ t, β t)))
    (fun q => smallTaylorCoeff_norm_le_polydisc hρ (fun y h1 h2 => hg q y h1 h2) β)

open Classical in
/-- The representative of the value of a series of summands is the series of the representatives,
on the product neighbourhood of the base point (Taylor coefficients of a locally uniform series). -/
private theorem mlb_coeffFun_tsum {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    (P : FlagPresentation E) (e : Space m) (f : ℕ → (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    {U : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hUo : IsOpen U) {W : ℕ → ℝ} (hWs : Summable W)
    (hW0 : ∀ q, 0 ≤ W q) (hU : ∀ q, AnalyticOnNhd ℂ (f q) U ∧ ∀ z ∈ U, ‖f q z‖ ≤ W q)
    (t : Space n) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = complexify t →
      (∀ s, ‖y.1 s - (0 : Fin P.count → ℂ) s‖ ≤ ρ) → y ∈ U) :
    mlbCoeffFun P e (fun z => ∑' q, f q z) t = ∑' q, mlbCoeffFun P e (f q) t := by
  have hTS : AnalyticOnNhd ℂ (fun z => ∑' q, f q z) U :=
    analyticOnNhd_tsum_countable_local hUo (fun q => (hU q).1) hWs (fun q z hz => (hU q).2 z hz)
  have hT : ∀ β : Fin P.count → ℕ, smallTaylorCoeff (fun z => ∑' q, f q z) (0, complexify t) β =
      ∑' q, smallTaylorCoeff (f q) (0, complexify t) β := fun β =>
    mlb_smallTaylor_tsum (c := ((0 : Fin P.count → ℂ), complexify t)) hρ hWs hW0
      (fun q y h1 h2 => ⟨(hU q).1 y (hball y h1 h2), (hU q).2 y (hball y h1 h2)⟩)
      (fun y h1 h2 => hTS y (hball y h1 h2)) β
  have hsum : ∀ β : Fin P.count → ℕ, Summable (fun q => smallTaylorCoeff (f q) (0, complexify t) β *
      ∏ s, P.factor s (complexify t) ^ β s) := fun β =>
    (mlb_taylor_summable (c := ((0 : Fin P.count → ℂ), complexify t)) hρ hWs
      (fun q y h1 h2 => ⟨(hU q).1 y (hball y h1 h2), (hU q).2 y (hball y h1 h2)⟩) β).mul_right _
  rw [mlbCoeffFun_eq_sum]
  simp only [mlbCoeffFun_eq_sum, hT]
  rw [Summable.tsum_finsetSum (fun β _ => hsum β)]
  exact Finset.sum_congr rfl fun β _ => tsum_mul_right.symm

/-- The flag sum over the charge summands at an exponent equals the flag evaluation of the charge value
(generic charge; the statement of `mlb_flag_tsum_coeff` is its instance). -/
private theorem mlb_flag_tsum_core (X : MixedComparableChart G c₀ word A) (hC : (mixedTreeSize G).Compatible C)
    (ν : ℝ) (hν : 0 ≤ ν) (e : Space m)
    (hfin : {p : ℕ | ((X.rooms.presentation ν hν).flagEvaluation
        (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) × ComplexSpace n => mixedChargeSummand X.data
          (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν
          (X.rooms.size ν) p y)).coeff (exponentOfCoordinates m e) ≠ 0}.Finite) :
    ∑ᶠ p : ℕ, ((X.rooms.presentation ν hν).flagEvaluation
        (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) × ComplexSpace n => mixedChargeSummand X.data
          (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν
          (X.rooms.size ν) p y)).coeff (exponentOfCoordinates m e) =
      ((X.rooms.presentation ν hν).flagEvaluation (X.rooms.presentation ν hν).value).coeff
        (exponentOfCoordinates m e) := by
  classical
  obtain ⟨r, hr, W, hWs, hW0, hdat, hU⟩ := mlb_uniform_data X hC ν hν
  set U0 := Metric.ball (0 : Fin (X.rooms.size ν + m + 2) → ℂ) r ×ˢ
    Metric.ball (complexify b : ComplexSpace n) r with hU0
  have hU0open : IsOpen U0 := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hb0 : ((0 : Fin (X.rooms.size ν + m + 2) → ℂ), complexify b) ∈ U0 :=
    ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
  have hUsetO : IsOpen {t : Space n | ((0 : Fin (X.rooms.size ν + m + 2) → ℂ), complexify t) ∈ U0} :=
    hU0open.preimage (continuous_const.prodMk mlb_complexify_continuous)
  obtain ⟨R2, hR2, hballR2⟩ := Metric.isOpen_iff.mp hUsetO b hb0
  have hdom : ∀ t : Space n, ((0 : Fin (X.rooms.size ν + m + 2) → ℂ), complexify t) ∈ U0 →
      complexify t ∈ (X.rooms.presentation ν hν).ordinaryDomain := fun t ht => hdat _ ht
  have hb : complexify b ∈ (X.rooms.presentation ν hν).ordinaryDomain := hdom b hb0
  have hTS : AnalyticOnNhd ℂ (fun z => ∑' q, mixedChargeSummand X.data
      (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν (X.rooms.size ν) q z) U0 :=
    analyticOnNhd_tsum_countable_local hU0open (fun q z hz => (hU q z hz).1) hWs
      (fun q z hz => (hU q z hz).2)
  have hVfun : (X.rooms.presentation ν hν).value = fun z => ∑' q, mixedChargeSummand X.data
      (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν (X.rooms.size ν) q z := by
    funext z
    rfl
  have hSA : ∀ q : ℕ, (X.rooms.presentation ν hν).SmallAnalytic
      (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) × ComplexSpace n => mixedChargeSummand X.data
        (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν (X.rooms.size ν) q y) :=
    fun q => ⟨r, Metric.ball (complexify b : ComplexSpace n) r, hr, Metric.isOpen_ball, Metric.mem_ball_self hr,
      fun z hz => (hU q z hz).1⟩
  have hSAV : (X.rooms.presentation ν hν).SmallAnalytic (X.rooms.presentation ν hν).value := by
    rw [hVfun]
    exact ⟨r, Metric.ball (complexify b : ComplexSpace n) r, hr, Metric.isOpen_ball,
      Metric.mem_ball_self hr, hTS⟩
  have G1 : ∀ q : ℕ, ((X.rooms.presentation ν hν).flagEvaluation
      (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) × ComplexSpace n => mixedChargeSummand X.data
        (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν
        (X.rooms.size ν) q y)).coeff (exponentOfCoordinates m e) =
      ordinaryGermAt b (mlbCoeffFun (X.rooms.presentation ν hν) e (fun y => mixedChargeSummand X.data
        (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν (X.rooms.size ν) q y)) :=
    fun q => FlagPresentation.flagEvaluation_coeff _ (hSA q) hb e
  have G2 : ((X.rooms.presentation ν hν).flagEvaluation (X.rooms.presentation ν hν).value).coeff
      (exponentOfCoordinates m e) =
      ordinaryGermAt b (mlbCoeffFun (X.rooms.presentation ν hν) e (X.rooms.presentation ν hν).value) :=
    FlagPresentation.flagEvaluation_coeff _ hSAV hb e
  have hgerm0 : ∀ q ∉ hfin.toFinset,
      ordinaryGermAt b (mlbCoeffFun (X.rooms.presentation ν hν) e (fun y => mixedChargeSummand X.data
        (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν (X.rooms.size ν) q y)) = 0 := by
    intro q hq
    rw [← G1 q]
    by_contra h
    exact hq (hfin.mem_toFinset.mpr h)
  have hzero : ∀ q ∉ hfin.toFinset, ∀ t ∈ Metric.ball b R2,
      mlbCoeffFun (X.rooms.presentation ν hν) e (fun y => mixedChargeSummand X.data
        (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν (X.rooms.size ν) q y) t = 0 := by
    intro q hq t ht
    have hG : ∀ t' ∈ Metric.ball b R2, AnalyticAt ℝ (mlbCoeffFun (X.rooms.presentation ν hν) e
        (fun y => mixedChargeSummand X.data (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀))
          c₀ ν (X.rooms.size ν) q y)) t' := fun t' ht' =>
      mlb_coeffFun_analyticAt _ e _ (fun z hz => (hU q z hz).1) hdom t' (hballR2 ht')
    exact mlb_eq_zero_on_ball hR2 hG
      (mlb_eventually_zero_of_germ (mlb_coeffFun_analyticAt _ e _ (fun z hz => (hU q z hz).1) hdom b hb0)
        (hgerm0 q hq)) ht
  have hmain : ∀ t ∈ Metric.ball b R2, mlbCoeffFun (X.rooms.presentation ν hν) e
      (X.rooms.presentation ν hν).value t =
      ∑ q ∈ hfin.toFinset, mlbCoeffFun (X.rooms.presentation ν hν) e (fun y => mixedChargeSummand X.data
        (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν (X.rooms.size ν) q y) t := by
    intro t ht
    have hct : ((0 : Fin (X.rooms.size ν + m + 2) → ℂ), complexify t) ∈ U0 := hballR2 ht
    have hball : ∀ y : (Fin (X.rooms.size ν + m + 2) → ℂ) × ComplexSpace n, y.2 = complexify t →
        (∀ s, ‖y.1 s - (0 : Fin (X.rooms.size ν + m + 2) → ℂ) s‖ ≤ r / 2) → y ∈ U0 := by
      intro y hy2 hy1
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        have hn : ‖y.1‖ ≤ r / 2 := (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun s => by simpa using hy1 s
        linarith
      · rw [hy2]
        exact hct.2
    rw [hVfun]
    refine (mlb_coeffFun_tsum (X.rooms.presentation ν hν) e (fun q y => mixedChargeSummand X.data
      (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν (X.rooms.size ν) q y)
      hU0open hWs hW0 (fun q => ⟨fun z hz => (hU q z hz).1, fun z hz => (hU q z hz).2⟩) t (half_pos hr)
      hball).trans ?_
    exact tsum_eq_sum fun q hq => hzero q hq t ht
  have hL : ∑ᶠ p : ℕ, ((X.rooms.presentation ν hν).flagEvaluation
      (fun y : (Fin (X.rooms.presentation ν hν).count → ℂ) × ComplexSpace n => mixedChargeSummand X.data
        (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν
        (X.rooms.size ν) p y)).coeff (exponentOfCoordinates m e) =
      ∑ q ∈ hfin.toFinset, ordinaryGermAt b (mlbCoeffFun (X.rooms.presentation ν hν) e
        (fun y => mixedChargeSummand X.data (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀))
          c₀ ν (X.rooms.size ν) q y)) := by
    rw [finsum_congr G1]
    apply finsum_eq_sum_of_support_subset
    intro p hp
    rw [Function.mem_support] at hp
    rw [Finset.mem_coe]
    by_contra h
    exact hp (hgerm0 p h)
  have hR : ((X.rooms.presentation ν hν).flagEvaluation (X.rooms.presentation ν hν).value).coeff
      (exponentOfCoordinates m e) = ordinaryGermAt b (fun t => ∑ q ∈ hfin.toFinset,
        mlbCoeffFun (X.rooms.presentation ν hν) e (fun y => mixedChargeSummand X.data
          (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν (X.rooms.size ν) q y) t) := by
    rw [G2]
    exact mlb_germ_congr (Filter.eventually_of_mem (Metric.ball_mem_nhds b hR2) hmain)
  rw [hL, hR, mlb_germ_sum hfin.toFinset (fun q => mlbCoeffFun (X.rooms.presentation ν hν) e
    (fun y => mixedChargeSummand X.data (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀))
      c₀ ν (X.rooms.size ν) q y)) (fun q _ => mlb_coeffFun_analyticAt _ e _ (fun z hz => (hU q z hz).1) hdom b hb0)]

/-- Sums over the terms: the finite sum of the flag-evaluated charge summands at `e` is the flag
evaluation of the charge value at `e` (Taylor–tsum interchange and identity theorem). -/
private theorem mlb_flag_tsum_coeff (X : MixedComparableChart G c₀ word A)
    (hC : (mixedTreeSize G).Compatible C) (e : Space m) (hν : 0 ≤ mixedLeadCharge A e)
    (hfin : {p : ℕ | ((X.rooms.presentation _ hν).flagEvaluation
        (fun y : (Fin (X.rooms.presentation _ hν).count → ℂ) × ComplexSpace n => mixedChargeSummand X.data
          (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ (mixedLeadCharge A e)
          (X.rooms.size (mixedLeadCharge A e)) p y)).coeff (exponentOfCoordinates m e) ≠ 0}.Finite) :
    ∑ᶠ p : ℕ, ((X.rooms.presentation _ hν).flagEvaluation
        (fun y : (Fin (X.rooms.presentation _ hν).count → ℂ) × ComplexSpace n => mixedChargeSummand X.data
          (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ (mixedLeadCharge A e)
          (X.rooms.size (mixedLeadCharge A e)) p y)).coeff (exponentOfCoordinates m e) =
      ((X.rooms.presentation _ hν).flagEvaluation (X.rooms.presentation _ hν).value).coeff
        (exponentOfCoordinates m e) := by
  exact mlb_flag_tsum_core X hC (mixedLeadCharge A e) hν e hfin

/-- Sketch (b)–(e): the coefficient of the canonical terminal array at a nonnegative charge is the
coefficient of the flag evaluation of the charge value. -/
private theorem mlb_terminal_coeff_flagEvaluation (X : MixedComparableChart G c₀ word A)
    (hC : (mixedTreeSize G).Compatible C) (sign : Bool) (e : Space m) (hν : 0 ≤ mixedLeadCharge A e) :
    ((mixedTerminalArray (fun _ => (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C) A)
        sign).coeff (exponentOfCoordinates m e) =
      ((X.rooms.presentation _ hν).flagEvaluation (X.rooms.presentation _ hν).value).coeff
        (exponentOfCoordinates m e) := by
  classical
  have hratio : clockCoefficient (A.clockExpression 1) = c₀ • clockCoefficient (A.clockExpression 0) :=
    X.proportional
  have hsum := (mixedComparableRecipe_admissible G C hC word c₀ X.ratio_pos X.rates_pos X.fast_rates A
    hratio).summable sign
  simp only [mixedTerminalArray]
  rw [mlb_flagSum_coeff hsum]
  rw [finsum_congr fun p => mlb_term_coeff_flag X hC sign e hν p]
  refine mlb_flag_tsum_coeff X hC e hν ?_
  refine (hsum.2 (exponentOfCoordinates m e)).subset ?_
  intro p hp
  simp only [Set.mem_setOf_eq] at hp ⊢
  rw [mlb_term_coeff_flag X hC sign e hν p]
  exact hp

/-- Sketch (d): the canonical terminal array has zero coefficients at exponents of negative charge. -/
private theorem mlb_terminal_coeff_zero (X : MixedComparableChart G c₀ word A)
    (sign : Bool) (e : Space m) (hν : ¬ 0 ≤ mixedLeadCharge A e) :
    ((mixedTerminalArray (fun _ => (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C) A)
        sign).coeff (exponentOfCoordinates m e) = 0 := by
  set R := MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀) with hR
  set ρ : MixedRegime → MixedTerminalRecipe a := fun _ => R.restrict C with hρ
  have hc : 0 < c₀ := X.ratio_pos
  have hr : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j := X.rates_pos
  have hprop := X.proportional
  have hterm : ∀ p, (mixedTerm (ρ (mixedRegime A)) A sign p).coeff (exponentOfCoordinates m e) = 0 := by
    intro p
    refine mlb_term_coeff_zero_of_charge word c₀ hprop sign e p ?_
    have hcharge := mlb_jet_charge_nonneg C c₀ hc hr word p
    have hneg : mixedLeadCharge A e < 0 := lt_of_not_ge hν
    intro h
    linarith
  show (flagSum (mixedTerm (ρ (mixedRegime A)) A sign)).coeff (exponentOfCoordinates m e) = 0
  unfold flagSum arrayOfCoeff
  split_ifs <;> simp [hterm]

/-- The coefficient germs of the canonical terminal array are the germs of the terminal values. -/
theorem MixedComparableChart.terminalArray_coeff_eq (X : MixedComparableChart G c₀ word A)
    (hC : (mixedTreeSize G).Compatible C) (sign : Bool) (e : Space m) :
    ((mixedTerminalArray (fun _ => (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C) A)
        sign).coeff (exponentOfCoordinates m e) =
      ordinaryGermAt b (fun t => X.leafValue e (complexify t)) := by
  by_cases hν : 0 ≤ mixedLeadCharge A e
  · rw [mlb_terminal_coeff_flagEvaluation X hC sign e hν]
    have hS : (X.rooms.presentation _ hν).SmallAnalytic (X.rooms.presentation _ hν).value :=
      mlb_smallAnalytic_of_open _ (X.rooms.room_open _)
        (mlb_zero_mem_room X hC _ _ (X.rooms.radius_pos _)) (X.rooms.analytic _ hν)
    have hb : complexify b ∈ (X.rooms.presentation _ hν).ordinaryDomain :=
      (mixedBoxRoom_open_mem X hC).2.1.1
    rw [mlb_presentation_coeff _ hS hb e]
    simp only [MixedComparableChart.leafValue, dif_pos hν]
  · rw [mlb_terminal_coeff_zero X sign e hν]
    simp only [MixedComparableChart.leafValue, dif_neg hν]
    exact mlb_germ_zero.symm

end Hilbert16.MixedLayers
