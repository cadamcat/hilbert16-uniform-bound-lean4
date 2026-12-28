import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.SuffixAffine
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.Source.ParentChamberForward
import Hilbert16.LocalElimination.Source.ParentChamberRoom
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Dispersal
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.MixedRawJetFacts
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralAnalytic.ClocksMargin
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ComplexifyBall
import Hilbert16.OneRateLayers.Pending.ExpFlagLogarithms
import Hilbert16.OneRateLayers.Pending.FlagRealLogDomain
import Hilbert16.OneRateLayers.Pending.FlagRealLogValue
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ChartUniformScales
import Hilbert16.Separation.Flags
/-! # Forward free inputs of the mixed passages -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.MixedLayers
open Hilbert16.OneRateLayers Hilbert16.RawPackets Hilbert16.FlagSequences Set Filter

theorem complexClock_of_realInput {m n k r : ℕ} {F : FlagSignature m k}
    {b : Space n} {D : RealFlagCoordinates F n b} (E : FlagChartExtension D)
    {primary : Fin r → PrimaryCombination D} (c : ClockExpression D r primary)
    (o : FlagOrdinaryExtension E (clockOrdinaryPart c)) {t : Space n} {s : Space k}
    (ht : t ∈ Metric.ball b E.radius) (hs : s ∈ D.freeDomain) :
    flagComplexClock E c o (complexify (Fin.append t s)) = (c.eval (Fin.append t s) : ℂ) := by
  have room : Fin.append t s ∈ flagRealDomain E D.freeDomain := by
    exact ⟨by simpa only [Fin.append_left] using ht, by simpa only [Fin.append_right] using hs⟩
  have ordinary : complexOrdinaryPart (complexify (Fin.append t s)) = complexify t := by
    funext j
    simp [complexOrdinaryPart, complexify, Fin.append_left]
  have scales (i : Fin m) : flagScales E (complexify (Fin.append t s)) i =
      (D.scale (Fin.append t s) i : ℂ) := by
    rw [← exp_flagLogarithms E none (complexify_mem_flagLogDomain E Subset.rfl room) i,
      flagLogarithms_real E Subset.rfl room i, ← Complex.ofReal_exp,
      Real.exp_log (D.positive t (E.ball_inside (Metric.ball_subset_closedBall ht)) s hs i)]
  rw [flagComplexClock, ordinary, o.real_agreement t ht]
  simp only [scales]
  cases c <;> simp [ClockExpression.eval, PrimaryCombination.eval, clockCoefficients,
    clockOrdinaryPart, Fin.append_left, Complex.ofReal_add, Complex.ofReal_mul]

private theorem primary_on_reference_room {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {D : RealFlagCoordinates F n b} (p : PrimaryCombination D)
    {O : Set (Space n)} (ordinary : O ⊆ D.ordinaryDomain) (threshold : ℝ) :
    ∀ᶠ q in atTop, ∀ t ∈ O, threshold < p.eval (realFlagFixedFreePoint D q t) := by
  obtain ⟨lead, positive, before⟩ := p.positive_leading
  let Z := realFlagUniformFamily D O ordinary
  have bounded : ∃ B : ℝ, ∀ᶠ qt : ℕ × Space n in (atTop : Filter ℕ) ×ˢ principal O,
      |p.ordinary.value qt.2| ≤ B := ⟨p.ordinary.bound,
    eventually_prod_principal_iff.mpr (Eventually.of_forall fun _ t ht =>
      p.ordinary.bounded t (ordinary ht))⟩
  have normalized := suffix_affine_limit Z.value lead (Z.positive lead) (Z.divergent lead)
    (Z.separated lead) p.coefficient before (fun qt => p.ordinary.value qt.2) bounded
  have diverges := divergent_of_positive_ratio (Z.divergent lead) positive normalized
  have tail := eventually_prod_principal_iff.mp (diverges.eventually (eventually_gt_atTop threshold))
  refine tail.mono fun q hq t ht => ?_
  have scale (i : Fin m) : Z.value i (q, t) = D.scale (realFlagFixedFreePoint D q t) i :=
    realFlagUniformFamily_agrees D O ordinary q t ht i
  simpa only [PrimaryCombination.eval, realFlagFixedFreePoint, Fin.append_left,
    scale] using hq t ht

private theorem primary_continuousOn {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {D : RealFlagCoordinates F n b} (p : PrimaryCombination D) :
    ContinuousOn p.eval D.domain := by
  have scale : ContinuousOn D.scale D.domain := D.scale_analytic.continuousOn
  have ordinary : Continuous (fun x : Space (n + k) => fun j => x (Fin.castAdd k j)) :=
    continuous_pi fun j => continuous_apply (Fin.castAdd k j)
  unfold PrimaryCombination.eval
  exact (continuousOn_finsetSum Finset.univ fun i _ =>
    continuousOn_const.mul ((continuous_apply i).comp_continuousOn scale)).add
    (p.ordinary.analytic.continuousOn.comp ordinary.continuousOn fun _ hx => hx.1)

private theorem primaryFreeSet_of_room {I : Type} [Fintype I] {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (E : FlagChartExtension D) (chart : ForwardFreeSet F b D.freeDomain)
    (p : I → PrimaryCombination D) (lower : I → ℝ) (X : Set (ComplexSpace (n + k)))
    (room : ∀ t ∈ Metric.ball b E.radius, ∀ s ∈ D.freeDomain,
      (∀ i, lower i < (p i).eval (Fin.append t s)) → complexify (Fin.append t s) ∈ X) :
    ForwardFreeSet F b (interior {s | s ∈ D.freeDomain ∧
      ∀ t ∈ Metric.ball b E.radius, complexify (Fin.append t s) ∈ X}) := by
  let f (i : I) := (p i).eval
  have affine (i : I) : FlagAffine D (f i) :=
    ⟨_, _, (p i).primary_logs, (p i).ordinary.analytic, fun _ _ => rfl⟩
  have each (i : I) := primary_on_reference_room (p i) E.ball_inside (lower i)
  have seed : ∀ᶠ q in atTop, ∀ t ∈ Metric.closedBall b E.radius, ∀ i,
      lower i < f i (realFlagFixedFreePoint D q t) :=
    (eventually_all.mpr each).mono fun q hq t ht i => hq i t ht
  apply ForwardFreeSet.of_chamber D E.radius_positive E.ball_inside chart f lower affine seed
  let U := parentChamberFreeRoom D (Metric.closedBall b E.radius) f lower
  have openU : IsOpen U := isOpen_parentChamberFreeRoom D (isCompact_closedBall b E.radius)
    E.ball_inside f lower fun i => primary_continuousOn (p i)
  intro s hs margins
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [openU.mem_nhds (show s ∈ U from ⟨hs, margins⟩)] with v hv
  exact ⟨hv.1, fun t ht => room t ht v hv.1 (hv.2 t (Metric.ball_subset_closedBall ht))⟩

private theorem mixedPrimary_freeSet {I : Type} [Fintype I] {m n k a : ℕ}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {S : MixedSpec} {K : ScalarKernel a} {C : MixedCertificate K S}
    {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} (g : MixedUnbalancedGeometry A d)
    {ρ : ℝ} (positive : 0 < ρ) (chart : ForwardFreeSet F b D.freeDomain)
    (p : I → PrimaryCombination D) (lower : I → ℝ) (clocks : Set (ℂ × ℂ))
    (room : ∀ x, (∀ i, lower i < (p i).eval x) →
      (((A.primary (g.primaryIndex 0)).eval x : ℂ),
        ((A.primary (g.primaryIndex 1)).eval x : ℂ)) ∈ clocks) :
    ForwardFreeSet F b (interior {s | s ∈ D.freeDomain ∧
      ∀ t ∈ Metric.ball b ((fastExtension D).restrict ρ positive).radius,
        complexOrdinaryPart (complexify (Fin.append t s)) ∈ Metric.ball (complexify b) ρ ∧
        ((fastChartData A).point (complexify (Fin.append t s))).1 ∈ clocks}) := by
  let E := fastExtension D
  let r := (E.restrict ρ positive).radius
  have rE : r ≤ E.radius := min_le_left _ _
  have rρ : r < ρ := (min_le_right _ _).trans_lt (half_lt_self positive)
  apply primaryFreeSet_of_room (E.restrict ρ positive) chart p lower
    {x | complexOrdinaryPart x ∈ Metric.ball (complexify b) ρ ∧
      ((fastChartData A).point x).1 ∈ clocks}
  intro t ht v hv margins
  have htE : t ∈ Metric.ball b E.radius := Metric.ball_subset_ball rE ht
  have htρ : t ∈ Metric.ball b ρ := Metric.ball_subset_ball rρ.le ht
  have hball : complexOrdinaryPart (complexify (Fin.append t v)) ∈
      Metric.ball (complexify b) ρ := by
    have part : complexOrdinaryPart (complexify (Fin.append t v)) = complexify t := by
      funext j
      simp [complexOrdinaryPart, complexify, Fin.append_left]
    rw [part]
    exact complexify_mem_ball.mpr htρ
  refine ⟨hball, ?_⟩
  have read (i : Fin 2) : flagComplexClock E (A.clockExpression i) ((fastChartData A).clock i)
      (complexify (Fin.append t v)) = ((A.primary (g.primaryIndex i)).eval (Fin.append t v) : ℂ) := by
    rw [complexClock_of_realInput E _ _ htE hv, g.primary_eq i]
    rfl
  change (flagComplexClock E (A.clockExpression 0) ((fastChartData A).clock 0) _,
    flagComplexClock E (A.clockExpression 1) ((fastChartData A).clock 1) _) ∈ clocks
  rw [read 0, read 1]
  exact room _ margins

/-- The two actual primary clocks enter the straight fast passage on a
fixed ordinary ball after each compatible forward path enters the chart.
This supplies the narrower free set of the passage itself.
Source: 08-mixed.tex:261–305,1138–1155; 03-separation.tex:78–112. -/
theorem fastMixed_forwardFreeSet {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {K : ScalarKernel a}
    {C : MixedCertificate K S} {A : PrimitiveFlagMap (.mixed S C) D}
    (P : MixedFastPassage S) {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) (chart : ForwardFreeSet F b D.freeDomain) :
    ForwardFreeSet F b (fastFreeDomain P κ) := by
  apply mixedPrimary_freeSet g κ.radius_pos chart (fun i => A.primary (g.primaryIndex i))
    (fun _ => P.threshold) (mixedFastClocks P.threshold P.offset 1)
  intro x margins
  apply Set.mem_union_left
  have positive : 0 < (A.primary (g.primaryIndex 0)).eval x := by
    have hT : 0 < P.threshold := by linarith [P.offset_large, P.threshold_large]
    exact hT.trans (margins 0)
  simp only [mixedFastStraightClocks, Set.mem_ofPred_eq, Complex.ofReal_re, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos positive]
  exact ⟨margins 0, by linarith, margins 1⟩

private def primaryLinearCombination {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (L W : PrimaryCombination D) (c d : ℝ)
    (leading : ∃ i, 0 < c * L.coefficient i + d * W.coefficient i ∧
      ∀ j, j < i → c * L.coefficient j + d * W.coefficient j = 0) : PrimaryCombination D where
  coefficient j := c * L.coefficient j + d * W.coefficient j
  ordinary := {
    value := fun t => c * L.ordinary.value t + d * W.ordinary.value t
    analytic := (analyticOnNhd_const.mul L.ordinary.analytic).add
      (analyticOnNhd_const.mul W.ordinary.analytic)
    bound := |c| * L.ordinary.bound + |d| * W.ordinary.bound + 1
    bound_positive := add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg (abs_nonneg c) L.ordinary.bound_positive.le)
        (mul_nonneg (abs_nonneg d) W.ordinary.bound_positive.le)) zero_lt_one
    bounded := by
      intro t ht
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left (L.ordinary.bounded t ht) (abs_nonneg c))
        (mul_le_mul_of_nonneg_left (W.ordinary.bounded t ht) (abs_nonneg d))).trans
        (le_add_of_nonneg_right zero_le_one) }
  positive_leading := leading
  primary_logs := by
    intro j hj
    by_cases hL : L.coefficient j = 0
    · exact W.primary_logs j (fun hW => hj (by simp [hL, hW]))
    · exact L.primary_logs j hL
  polynomial_logs := by
    intro j hj l h
    by_cases hL : L.coefficient j = 0
    · exact W.polynomial_logs j (fun hW => hj (by simp [hL, hW])) l h
    · exact L.polynomial_logs j hL l h

private theorem primaryLinearCombination_eval {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {D : RealFlagCoordinates F n b} (L W : PrimaryCombination D) (c d : ℝ)
    (leading : ∃ i, 0 < c * L.coefficient i + d * W.coefficient i ∧
      ∀ j, j < i → c * L.coefficient j + d * W.coefficient j = 0)
    (x : Space (n + k)) : (primaryLinearCombination L W c d leading).eval x =
      c * L.eval x + d * W.eval x := by
  simp only [primaryLinearCombination, PrimaryCombination.eval, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  ring

private theorem offset_lt_eventually (K : ℝ) :
    ∀ᶠ t : ℝ in atTop, K * (Real.log t + 1) < t := by
  have inv : Tendsto (fun t : ℝ => 1 / t) atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_id
  have div : Tendsto (fun t : ℝ => K * (Real.log t / t + 1 / t)) atTop (nhds 0) := by
    simpa only [id_eq, add_zero, mul_zero] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.add inv).const_mul K
  filter_upwards [div.eventually (Iio_mem_nhds zero_lt_one), eventually_gt_atTop (0 : ℝ)]
    with t ht positive
  have ratio : K * (Real.log t + 1) / t < 1 := by
    rw [mul_div_assoc, add_div]
    exact ht
  exact (div_lt_one positive).mp ratio

/-- The small-slope passage keeps both clocks above its threshold and
the later clock below the required fraction of the earlier one. These
conditions hold on the same closed ordinary ball along each forward path.
Source: 08-mixed.tex:198–206,261–290,1138–1155; 03-separation.tex:78–112. -/
theorem smallMixed_forwardFreeSet {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {K : ScalarKernel a}
    {C : MixedCertificate K S} {A : PrimitiveFlagMap (.mixed S C) D}
    {G : MixedTreeCoefficients S} (P : MixedSmallPassage G) {g : MixedUnbalancedGeometry A 0}
    (κ : MixedSmallConstants g G) (chart : ForwardFreeSet F b D.freeDomain) :
    ForwardFreeSet F b (smallFreeDomain P κ) := by
  obtain ⟨cutoff, offset⟩ := eventually_atTop.mp (offset_lt_eventually P.offset)
  let L := A.primary (g.primaryIndex 0)
  let W := A.primary (g.primaryIndex 1)
  let σ := mixedSmallSlope S
  have order : g.leadingNode 0 < g.leadingNode 1 := by
    simpa [otherMixedClock] using g.dominant_earlier
  have gapLead : ∃ i, 0 < σ * L.coefficient i + (-1) * W.coefficient i ∧
      ∀ j, j < i → σ * L.coefficient j + (-1) * W.coefficient j = 0 := by
    refine ⟨g.leadingNode 0, ?_, fun j hj => ?_⟩
    · have hW : W.coefficient (g.leadingNode 0) = 0 := g.leading_before 1 _ order
      simpa only [hW, mul_zero, add_zero] using mul_pos (mixedSmallSlope_pos S) (g.leading_pos 0)
    · have hL : L.coefficient j = 0 := g.leading_before 0 j hj
      have hW : W.coefficient j = 0 := g.leading_before 1 j (hj.trans order)
      simp only [hL, hW, mul_zero, add_zero]
  let gap := primaryLinearCombination L W σ (-1) gapLead
  let p : Fin 3 → PrimaryCombination D := ![L, W, gap]
  let lower : Fin 3 → ℝ := ![max P.threshold cutoff, P.threshold, 0]
  apply mixedPrimary_freeSet g κ.radius_pos chart p lower (mixedSmallClocks S P.threshold P.offset 1)
  intro x margins
  let l := L.eval x
  let w := W.eval x
  have largeL : max P.threshold cutoff < l := margins 0
  have largeW : P.threshold < w := margins 1
  have log : P.offset * (Real.log l + 1) < l := offset l ((le_max_right _ _).trans largeL.le)
  have slope : w < σ * l := by
    have gapPositive : 0 < gap.eval x := margins 2
    exact sub_pos.mp (by simpa only [gap, primaryLinearCombination_eval, neg_one_mul,
      ← sub_eq_add_neg] using gapPositive)
  have threshold : 0 < P.threshold := by linarith [P.offset_large, P.threshold_large]
  have hL : P.threshold < l := (le_max_left _ _).trans_lt largeL
  have lp : 0 < l := threshold.trans hL
  have wp : 0 < w := threshold.trans largeW
  change ((l : ℂ), (w : ℂ)) ∈ mixedSmallClocks S P.threshold P.offset 1
  simp only [mixedSmallClocks, mixedFastPolygonClocks, Set.mem_ofPred_eq, Complex.ofReal_re,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos lp, abs_of_pos wp, Complex.conj_ofReal,
    ← Complex.ofReal_mul, one_mul]
  refine ⟨⟨hL, largeW, log, ?_, ?_⟩, slope, slope⟩
  · nlinarith [mul_pos wp lp]
  · linarith [mul_lt_mul_of_pos_right log wp]

private theorem comparableClocks_of_margins {S : MixedSpec} {G : MixedTreeCoefficients S} {c₀ l w : ℝ}
    (P : MixedComparablePassage G c₀) (positive : 0 < l) (threshold : P.threshold < l)
    (sector : P.slope * Real.log l < l) (detuning : |w - c₀ * l| < P.ratioRadius * l) :
    ((l : ℂ), (w : ℂ)) ∈ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [clockSector, Set.mem_ofPred_eq, Complex.ofReal_re, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos positive] using And.intro threshold sector
  · have ne : (l : ℂ) ≠ 0 := by exact_mod_cast positive.ne'
    have ratio : (w : ℂ) / (l : ℂ) - (c₀ : ℂ) = (((w - c₀ * l) / l : ℝ) : ℂ) := by
      push_cast
      rw [sub_div, mul_div_assoc, div_self ne, mul_one]
    change ‖(w : ℂ) / (l : ℂ) - (c₀ : ℂ)‖ < P.ratioRadius
    rwa [ratio, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos positive,
      div_lt_iff₀ positive]
  · change |((w : ℂ) - (c₀ : ℂ) * (l : ℂ)).re| < P.ratioRadius * (l : ℂ).re
    simpa only [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re] using detuning

private theorem comparableMixed_forwardFreeSet {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {K : ScalarKernel a}
    {C : MixedCertificate K S} {A : PrimitiveFlagMap (.mixed S C) D}
    {G : MixedTreeCoefficients S} {c₀ : ℝ} (P : MixedComparablePassage G c₀)
    {E : FlagChartExtension D} (Y : MixedChartData A E) (chart : ForwardFreeSet F b D.freeDomain)
    (seed : (mixedFreeDomain P Y).Nonempty)
    (coefficient : ∀ j ≤ mixedLeadNode A, clockCoefficients (A.clockExpression 1) j =
      c₀ * clockCoefficients (A.clockExpression 0) j) :
    ForwardFreeSet F b (mixedFreeDomain P Y) := by
  obtain ⟨s₀, hs₀⟩ := seed
  obtain ⟨jW, clockW⟩ : ∃ j, A.clockExpression 1 = .primary j := by
    have primary := A.large_clock_regime.2.1
    cases hclock : A.clockExpression 1 with
    | primary j => exact ⟨j, rfl⟩
    | ordinary o => simp only [hclock, ClockExpression.IsPrimary] at primary
  let L := mixedPrimary A
  let W := A.primary jW
  let i := mixedLeadNode A
  let δ := P.ratioRadius
  have clockL := (mixed_first_clock_primary A).choose_spec
  have matchCoeff (j : Fin m) (hj : j ≤ i) : W.coefficient j = c₀ * L.coefficient j := by
    have h := coefficient j hj
    rw [clockW, clockL] at h
    exact h
  have leading (c d : ℝ) (h : c + d * c₀ = δ) :
      ∃ q, 0 < c * L.coefficient q + d * W.coefficient q ∧
        ∀ j, j < q → c * L.coefficient j + d * W.coefficient j = 0 := by
    refine ⟨i, ?_, fun j hj => ?_⟩
    · rw [matchCoeff i le_rfl, ← mul_assoc, ← add_mul, h]
      exact mul_pos P.ratioRadius_positive (mixedLeadCoeff_pos A)
    · have zero : L.coefficient j = 0 := (mixedPrimary A).positive_leading.choose_spec.2 j hj
      rw [matchCoeff j hj.le, zero]
      simp
  let upper := primaryLinearCombination L W (c₀ + δ) (-1) (leading _ _ (by ring))
  let lowerGap := primaryLinearCombination L W (δ - c₀) 1 (leading _ _ (by ring))
  obtain ⟨cutoff, offset⟩ := eventually_atTop.mp (offset_lt_eventually P.slope)
  let p : Fin 3 → PrimaryCombination D := ![L, upper, lowerGap]
  let lower : Fin 3 → ℝ := ![max (max 0 P.threshold) cutoff, 0, 0]
  apply primaryFreeSet_of_room E chart p lower (mixedCentralDomain P Y)
  intro t ht s hs margins
  let x := Fin.append t s
  have large : max (max 0 P.threshold) cutoff < L.eval x := margins 0
  have positive : 0 < L.eval x := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt large)
  have above : P.threshold < L.eval x := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt large)
  have sector : P.slope * Real.log (L.eval x) < L.eval x := by
    have h := offset (L.eval x) ((le_max_right _ _).trans large.le)
    rw [mul_add, mul_one] at h
    linarith [P.slope_positive]
  have close : |W.eval x - c₀ * L.eval x| < δ * L.eval x := by
    have upperMargin : 0 < upper.eval x := margins 1
    have lowerMargin : 0 < lowerGap.eval x := margins 2
    rw [primaryLinearCombination_eval] at upperMargin lowerMargin
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have sameOrd : complexOrdinaryPart (complexify x) =
      complexOrdinaryPart (complexify (Fin.append t s₀)) := by
    funext j
    simp [x, complexOrdinaryPart, complexify, Fin.append_left]
  have sameCoeff : (Y.point (complexify x)).2 = (Y.point (complexify (Fin.append t s₀))).2 := by
    simp only [MixedChartData.point, sameOrd]
  have central := (interior_subset hs₀).2 t ht
  refine ⟨?_, ?_, ?_⟩
  · rw [sameOrd]
    exact central.1
  · change (flagComplexClock E (A.clockExpression 0) (Y.clock 0) _,
      flagComplexClock E (A.clockExpression 1) (Y.clock 1) _) ∈ _
    rw [complexClock_of_realInput E _ (Y.clock 0) ht hs,
      complexClock_of_realInput E _ (Y.clock 1) ht hs, clockL, clockW]
    exact comparableClocks_of_margins P positive above sector close
  · rw [sameCoeff]
    exact central.2.2

/-- Both comparable charge charts retain cancellation of the detuning
through the leading first clock. Their actual dispersal free domain
therefore covers the same forward paths after a later start.
Source: 08-mixed.tex:100–305,438–517. -/
theorem chargeMixed_forwardFreeSet {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {K : ScalarKernel a}
    {C : MixedCertificate K S} {A : PrimitiveFlagMap (.mixed S C) D}
    {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} (X : MixedChargeChart G c₀ word A)
    (chart : ForwardFreeSet F b D.freeDomain) :
    ForwardFreeSet F b (X.dispersal X.array rfl).freeDomain := by
  obtain ⟨q, hq⟩ := X.reference.exists
  apply comparableMixed_forwardFreeSet X.passage X.data chart ⟨_, hq⟩
  intro j hj
  rcases lt_or_eq_of_le hj with earlier | rfl
  · rw [X.clock_lead 1 _ earlier, X.clock_lead 0 _ earlier, mul_zero]
  · exact X.clock_ratio

#print axioms fastMixed_forwardFreeSet
#print axioms smallMixed_forwardFreeSet
#print axioms chargeMixed_forwardFreeSet

end Hilbert16.LocalElimination
