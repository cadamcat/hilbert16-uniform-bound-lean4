import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastInverseScale
import Hilbert16.MixedLayers.Weighted.Pending.FastPointMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleInverseLate
import Hilbert16.MixedLayers.Weighted.Pending.FastUnitLipschitz
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem fastBackground_lipschitz {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) (l : Fin m) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤
            L * ‖w - w'‖ := by
  let E := fastExtension D
  let s := Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius)
  have hs : IsCompact s := isCompact_closedBall _ _
  have hsub : s ⊆ E.domain := by
    intro w hw
    have hw4 : w ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) :=
      Metric.closedBall_subset_ball (by linarith [κ.radius_pos]) hw
    have h := κ.ball_inside hw4
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff] at h
    exact h.1.1.1
  have hloc : LocallyLipschitzOn s (fun w => E.background w l) := by
    intro w hw
    obtain ⟨K₀, t, ht, hK⟩ := (E.background_analytic l w (hsub hw)).contDiffAt.exists_lipschitzOnWith
    refine ⟨K₀, s ∩ t, ?_, hK.mono Set.inter_subset_right⟩
    exact inter_mem_nhdsWithin _ ht
  obtain ⟨K₀, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hloc
  refine ⟨(K₀ : ℝ) + 1, by positivity, ?_⟩
  intro w hw w' hw'
  have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hK) w hw w' hw'
  have hnorm : ‖E.background w l - E.background w' l‖ ≤ (K₀ : ℝ) * ‖w - w'‖ := by
    simpa only [dist_eq_norm] using hdist
  calc
    ‖E.background w l - E.background w' l‖ ≤ (K₀ : ℝ) * ‖w - w'‖ := hnorm
    _ ≤ ((K₀ : ℝ) + 1) * ‖w - w'‖ := by
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private theorem fastRatioMotion_unit_lipschitz {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) :
    ∃ L U : ℝ, 0 ≤ L ∧ 1 ≤ U ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ‖g.ratioUnit (fastExtension D) w‖ ≤ U ∧
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖g.ratioUnit (fastExtension D) w - g.ratioUnit (fastExtension D) w'‖ ≤
            L * ‖w - w'‖ := by
  let E := fastExtension D
  let s := Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius)
  have hs : IsCompact s := isCompact_closedBall _ _
  have hsub : s ⊆ E.domain := by
    intro w hw
    have hw4 : w ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) :=
      Metric.closedBall_subset_ball (by linarith [κ.radius_pos]) hw
    have h := κ.ball_inside hw4
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff] at h
    exact h.1.1.1
  have hana : ∀ w ∈ E.domain, AnalyticAt ℂ (g.ratioUnit E) w := by
    intro w hw
    have hlead : AnalyticAt ℂ (fun z => E.background z (g.leadingNode 1)) w :=
      E.background_analytic _ w hw
    have hother : AnalyticAt ℂ (fun z => E.background z (g.leadingNode 0)) w :=
      E.background_analytic _ w hw
    have hratio : AnalyticAt ℂ (fun z => E.background z g.ratioNode) w :=
      E.background_analytic _ w hw
    have harg : AnalyticAt ℂ
        (fun z => E.background z (g.leadingNode 1) - E.background z (g.leadingNode 0) -
          E.background z g.ratioNode) w := hlead.sub hother |>.sub hratio
    change AnalyticAt ℂ
      (fun z => ((g.leadingCoeff 1 / g.leadingCoeff 0 : ℝ) : ℂ) *
        Complex.exp (E.background z (g.leadingNode 1) - E.background z (g.leadingNode 0) -
          E.background z g.ratioNode)) w
    exact analyticAt_const.mul harg.cexp'
  have hloc : LocallyLipschitzOn s (g.ratioUnit E) := by
    intro w hw
    obtain ⟨K₀, t, ht, hK⟩ := (hana w (hsub hw)).contDiffAt.exists_lipschitzOnWith
    refine ⟨K₀, s ∩ t, ?_, hK.mono Set.inter_subset_right⟩
    exact inter_mem_nhdsWithin _ ht
  obtain ⟨K₀, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hloc
  have hcont : ContinuousOn (g.ratioUnit E) s := by
    intro w hw
    exact (hana w (hsub hw)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hcont
  refine ⟨(K₀ : ℝ) + 1, |M| + 1, by positivity, ?_, ?_⟩
  · nlinarith [abs_nonneg M]
  intro w hw
  have hnorm : ‖g.ratioUnit E w‖ ≤ M := hM w hw
  have hnorm' : ‖g.ratioUnit E w‖ ≤ |M| + 1 := by linarith [hnorm, le_abs_self M]
  refine ⟨hnorm', ?_⟩
  intro w' hw'
  have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hK) w hw w' hw'
  have hnormDiff : ‖g.ratioUnit E w - g.ratioUnit E w'‖ ≤ (K₀ : ℝ) * ‖w - w'‖ := by
    simpa only [dist_eq_norm] using hdist
  calc
    ‖g.ratioUnit E w - g.ratioUnit E w'‖ ≤ (K₀ : ℝ) * ‖w - w'‖ := hnormDiff
    _ ≤ ((K₀ : ℝ) + 1) * ‖w - w'‖ := by
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private theorem fastClock_lipschitz {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) (c : Fin 2) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖((fastChartData A).clock c).value w - ((fastChartData A).clock c).value w'‖ ≤
            L * ‖w - w'‖ := by
  let Y := fastChartData A
  let s := Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius)
  have hs : IsCompact s := isCompact_closedBall _ _
  have hsub : s ⊆ (Y.clock c).domain := by
    intro w hw
    have hw4 : w ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) :=
      Metric.closedBall_subset_ball (by linarith [κ.radius_pos]) hw
    have h := κ.ball_inside hw4
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at h
    fin_cases c
    · exact h.1.1.2
    · exact h.1.2
  have hloc : LocallyLipschitzOn s (fun w => (Y.clock c).value w) := by
    intro w hw
    obtain ⟨K₀, t, ht, hK⟩ := ((Y.clock c).analytic w (hsub hw)).contDiffAt.exists_lipschitzOnWith
    refine ⟨K₀, s ∩ t, ?_, hK.mono Set.inter_subset_right⟩
    exact inter_mem_nhdsWithin _ ht
  obtain ⟨K₀, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hloc
  refine ⟨(K₀ : ℝ) + 1, by positivity, ?_⟩
  intro w hw w' hw'
  have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hK) w hw w' hw'
  have hnorm : ‖(Y.clock c).value w - (Y.clock c).value w'‖ ≤ (K₀ : ℝ) * ‖w - w'‖ := by
    simpa only [dist_eq_norm] using hdist
  calc
    ‖(Y.clock c).value w - (Y.clock c).value w'‖ ≤ (K₀ : ℝ) * ‖w - w'‖ := hnorm
    _ ≤ ((K₀ : ℝ) + 1) * ‖w - w'‖ := by
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private theorem fastFlagExponent_zero_of_lt {q : Space m} {l : Fin m}
    (h : l.val < flagFirstIndex q) : q l = 0 := by
  classical
  by_cases hex : ∃ i : ℕ, ∃ hi : i < m, q ⟨i, hi⟩ ≠ 0
  · have hidx : flagFirstIndex q = Nat.find hex := by
      simp only [flagFirstIndex, dif_pos hex]
    by_contra hne
    have hmin : flagFirstIndex q ≤ l.val := by
      rw [hidx]
      exact Nat.find_min' hex ⟨l.isLt, hne⟩
    omega
  · simp only [flagFirstIndex, dif_neg hex] at h
    by_contra hne
    exact hex ⟨l.val, l.isLt, hne⟩

private theorem fastFlagFirstIndex_eq {q : Space m} {i : Fin m}
    (hzero : ∀ l : Fin m, l.val < i.val → q l = 0) (hne : q i ≠ 0) :
    flagFirstIndex q = i.val := by
  classical
  let hex : ∃ l : ℕ, ∃ hl : l < m, q ⟨l, hl⟩ ≠ 0 := ⟨i.val, i.isLt, hne⟩
  have hfind : flagFirstIndex q = Nat.find hex := by simp [flagFirstIndex, hex]
  have hmin_le : Nat.find hex ≤ i.val := Nat.find_min' hex ⟨i.isLt, hne⟩
  have hi_le : i.val ≤ Nat.find hex := by
    by_contra hn
    have hlt : Nat.find hex < i.val := Nat.lt_of_not_ge hn
    rcases Nat.find_spec hex with ⟨hbound, hnonzero⟩
    have hqzero := hzero ⟨Nat.find hex, hbound⟩ hlt
    exact hnonzero hqzero
  rw [hfind]
  exact Nat.le_antisymm hmin_le hi_le

private theorem fastBasePres_exponent_slot {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {E : FlagChartExtension D}
    (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν)
    (s : FastSlot m) (hs : s.Valid g) :
    (fastBasePres g Y hω ν hν).exponent (fastSlotEquiv g ⟨s, hs⟩) =
      fastSlotExponent g ω ν s := by
  let q : FastSlotIndex g := ⟨s, hs⟩
  change fastSlotExponent g ω ν
      (((fastSlotEquiv g).symm (fastSlotEquiv g q)).1) = _
  rw [(fastSlotEquiv g).symm_apply_apply]

private theorem fastBasePres_argument_slot {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {E : FlagChartExtension D}
    (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν)
    (s : FastSlot m) (hs : s.Valid g) (x : ComplexSpace (n + k)) :
    (fastBasePres g Y hω ν hν).argument (fastSlotEquiv g ⟨s, hs⟩) x =
      flagShiftFrom E 0 (fastSlotExponent g ω ν s) x *
        fastSlotFactor g Y ω ν s (complexOrdinaryPart x) := by
  let q : FastSlotIndex g := ⟨s, hs⟩
  change flagShiftFrom E 0
      ((fastBasePres g Y hω ν hν).exponent (fastSlotEquiv g q)) x *
      fastSlotFactor g Y ω ν
        (((fastSlotEquiv g).symm (fastSlotEquiv g q)).1)
        (complexOrdinaryPart x) = _
  rw [fastBasePres_exponent_slot Y hω ν hν s hs]
  rw [(fastSlotEquiv g).symm_apply_apply]

private theorem fastRatioMotion_thetaNode_argument_exp {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {E : FlagChartExtension D}
    (Y : MixedChartData A E) (ν : ℝ) (hν : 0 ≤ ν) (c : Fin 2) (l : Fin m)
    (hl : (FastSlot.thetaNode c l).Valid g) (x : ComplexSpace (n + k)) :
    (fastBasePres g Y (fastOmega_pos S) ν hν).argument
        (fastSlotEquiv g ⟨FastSlot.thetaNode c l, hl⟩) x =
      Complex.exp (-(∑ q, ((F.coefficient (g.leadingNode c) q - F.coefficient l q : ℝ) : ℂ) *
          flagScales E x q) + E.background (complexOrdinaryPart x) l -
          E.background (complexOrdinaryPart x) (g.leadingNode c)) := by
  rw [fastBasePres_argument_slot Y (fastOmega_pos S) ν hν (FastSlot.thetaNode c l) hl x]
  simp only [fastSlotExponent, fastSlotFactor]
  rw [show flagShiftFrom E 0 (F.coefficient (g.leadingNode c) - F.coefficient l) x =
      Complex.exp (-(∑ q, ((F.coefficient (g.leadingNode c) q - F.coefficient l q : ℝ) : ℂ) *
        flagScales E x q)) by simp [flagShiftFrom]]
  rw [← Complex.exp_add]
  congr 1 <;> ring

private theorem fastRatioMotion_thetaOrdinary_argument_exp {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {E : FlagChartExtension D}
    (Y : MixedChartData A E) (ν : ℝ) (hν : 0 ≤ ν) (c : Fin 2) (x : ComplexSpace (n + k)) :
    (fastBasePres g Y (fastOmega_pos S) ν hν).argument
        (fastSlotEquiv g ⟨FastSlot.thetaOrdinary c, trivial⟩) x =
      (Y.clock c).value (complexOrdinaryPart x) *
        Complex.exp (-(∑ q, (F.coefficient (g.leadingNode c) q : ℂ) * flagScales E x q) -
          E.background (complexOrdinaryPart x) (g.leadingNode c)) := by
  rw [fastBasePres_argument_slot Y (fastOmega_pos S) ν hν (FastSlot.thetaOrdinary c) trivial x]
  simp only [fastSlotExponent, fastSlotFactor]
  rw [show flagShiftFrom E 0 (F.coefficient (g.leadingNode c)) x =
      Complex.exp (-(∑ q, (F.coefficient (g.leadingNode c) q : ℂ) * flagScales E x q)) by
        simp [flagShiftFrom]]
  calc
    _ = (Y.clock c).value (complexOrdinaryPart x) *
        (Complex.exp (-(∑ q, (F.coefficient (g.leadingNode c) q : ℂ) * flagScales E x q)) *
          Complex.exp (-E.background (complexOrdinaryPart x) (g.leadingNode c))) := by ring
    _ = (Y.clock c).value (complexOrdinaryPart x) *
        Complex.exp (-(∑ q, (F.coefficient (g.leadingNode c) q : ℂ) * flagScales E x q) +
          -E.background (complexOrdinaryPart x) (g.leadingNode c)) := by rw [← Complex.exp_add]
    _ = _ := by congr 1 <;> ring

private theorem fastRatioMotion_leadInverse_argument_exp {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {E : FlagChartExtension D}
    (Y : MixedChartData A E) (ν : ℝ) (hν : 0 ≤ ν) (c : Fin 2) (x : ComplexSpace (n + k)) :
    (fastBasePres g Y (fastOmega_pos S) ν hν).argument
        (fastSlotEquiv g ⟨FastSlot.leadInverse c, trivial⟩) x =
      Complex.exp (-(∑ q, (F.coefficient (g.leadingNode c) q : ℂ) * flagScales E x q) -
        E.background (complexOrdinaryPart x) (g.leadingNode c)) := by
  rw [fastBasePres_argument_slot Y (fastOmega_pos S) ν hν (FastSlot.leadInverse c) trivial x]
  simp only [fastSlotExponent, fastSlotFactor]
  rw [show flagShiftFrom E 0 (F.coefficient (g.leadingNode c)) x =
      Complex.exp (-(∑ q, (F.coefficient (g.leadingNode c) q : ℂ) * flagScales E x q)) by
        simp [flagShiftFrom]]
  rw [← Complex.exp_add]
  congr 1 <;> ring

private theorem fastRatioMotion_inverse_late {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ)
    (hj : j ≤ g.ratioNode.val) :
    ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j
      (fastPoleRatio g (fastExtension D)).inverseSlot := by
  let B := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  let E := fastExtension D
  let Q := fastPoleRatio g E
  have hinv : Q.inverseSlot = fastSlotEquiv g ⟨FastSlot.inverse, by trivial⟩ := rfl
  have hexp : B.exponent Q.inverseSlot = F.coefficient g.ratioNode := by
    rw [hinv]
    exact fastBasePres_exponent_slot (fastChartData A) (fastOmega_pos S) ν hν
      FastSlot.inverse trivial
  have hzero : ∀ l : Fin m, l.val < g.retirementNode.val →
      F.coefficient g.ratioNode l = 0 := by
    intro l hl
    exact g.retirement_before l (Fin.lt_iff_val_lt_val.mpr hl)
  have hne : F.coefficient g.ratioNode g.retirementNode ≠ 0 :=
    ne_of_gt g.retirement_pos
  have hfirst : flagFirstIndex (B.exponent Q.inverseSlot) = g.retirementNode.val := by
    rw [hexp]
    exact fastFlagFirstIndex_eq hzero hne
  unfold FlagPresentation.Early
  rw [hfirst]
  have hlt : g.ratioNode.val < g.retirementNode.val := Fin.lt_iff_val_lt_val.mp g.ratio_lt_retirement
  omega

set_option maxHeartbeats 10000000

private theorem fastRatioMotion_flagScaleStep_iterate_stable (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
    ∀ r : ℕ, ∀ i : Fin m, m - r ≤ i.val →
      (flagScaleStep F B X)^[r + 1] 0 i = (flagScaleStep F B X)^[r] 0 i := by
  intro r
  induction r with
  | zero =>
      intro i hi
      omega
  | succ r ih =>
      intro i hi
      let T := flagScaleStep F B X
      have hleft : (T^[r + 1 + 1] 0) i = T (T^[r + 1] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T (r + 1) 0) i
      have hright : (T^[r + 1] 0) i = T (T^[r] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T r 0) i
      rw [hleft, hright]
      change flagScaleStep F B X (T^[r + 1] 0) i = flagScaleStep F B X (T^[r] 0) i
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dite_eq_right hfree]
        apply congrArg Complex.exp
        apply congrArg (fun z : ℂ => z + B i)
        apply Finset.sum_congr rfl
        intro q _
        by_cases hqi : q ≤ i
        · have hzero := F.triangular i q hqi
          simp [hzero]
        · have hiq : i < q := lt_of_not_ge hqi
          have hq : m - r ≤ q.val := by
            have hval : i.val < q.val := by simpa only [Fin.lt_def] using hiq
            omega
          rw [ih q hq]

private theorem fastRatioMotion_flagScaleVector_fixed (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  have hstable : ∀ i : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 i = (flagScaleStep F B X)^[m] 0 i := by
    intro i
    exact fastRatioMotion_flagScaleStep_iterate_stable F B X m i (by omega)
  funext i
  simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable i

private theorem fastRatioMotion_flagScaleVector_dependent (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) {i : Fin m}
    (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ q, (F.coefficient i q : ℂ) * flagScaleVector F B X q + B i) := by
  have h := congrFun (fastRatioMotion_flagScaleVector_fixed F B X) i
  change flagScaleStep F B X (flagScaleVector F B X) i = _ at h
  simp [flagScaleStep, hi] at h
  exact h.symm

private theorem fastRatioMotion_flagScaleVector_free (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) {i : Fin m}
    (hi : i ∈ Set.range F.freeNode) :
    flagScaleVector F B X i = X (Classical.choose hi) := by
  have h := congrFun (fastRatioMotion_flagScaleVector_fixed F B X) i
  change flagScaleStep F B X (flagScaleVector F B X) i = _ at h
  simp [flagScaleStep, hi] at h
  exact h.symm

private theorem fastRatioMotion_flagScaleVector_perturb (F : FlagSignature m k) (j : Fin m)
    {B B' : ComplexSpace m} {X X' : ComplexSpace k} {W δ : ℝ}
    (hW : 1 ≤ W) (hδ : 0 ≤ δ)
    (hZ : ∀ i, j ≤ i → ‖flagScaleVector F B X i‖ ≤ W)
    (hB : ∀ i, ‖B' i - B i‖ ≤ δ)
    (hX : ∀ t, j ≤ F.freeNode t → ‖X' t - X t‖ ≤ δ)
    (hsmall : δ * (4 * (1 + ∑ i, ∑ q, |F.coefficient i q|) * W) ^ m ≤ 1) :
    ∀ i, j ≤ i →
      ‖flagScaleVector F B' X' i - flagScaleVector F B X i‖ ≤
        δ * (4 * (1 + ∑ i, ∑ q, |F.coefficient i q|) * W) ^ m := by
  classical
  let Sc : ℝ := ∑ i, ∑ q, |F.coefficient i q|
  let Q : ℝ := 4 * (1 + Sc) * W
  have hSc : 0 ≤ Sc := by positivity
  have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith [hW, hSc]
  have hQSc : 1 + Sc ≤ Q := by dsimp [Q]; nlinarith [hW, hSc]
  have hfactor : 2 * W * (1 + Sc) ≤ Q := by dsimp [Q]; nlinarith [hW, hSc]
  have hsmall' : δ * Q ^ m ≤ 1 := by simpa [Q, Sc] using hsmall
  have hstep : ∀ (r : ℕ) (i : Fin m), m - r ≤ i.val → j ≤ i →
      ‖flagScaleVector F B' X' i - flagScaleVector F B X i‖ ≤ δ * Q ^ (m - i.val) := by
    intro r
    induction r with
    | zero =>
        intro i hi hji
        omega
    | succ r ih =>
        intro i hi hji
        by_cases htail : m - r ≤ i.val
        · exact ih i htail hji
        · have hnew : i.val = m - (r + 1) := by omega
          by_cases hfree : i ∈ Set.range F.freeNode
          · let t := Classical.choose hfree
            have ht : F.freeNode t = i := Classical.choose_spec hfree
            rw [fastRatioMotion_flagScaleVector_free F B' X' hfree,
              fastRatioMotion_flagScaleVector_free F B X hfree]
            have hjt : j ≤ F.freeNode t := by simpa [ht] using hji
            have hXt := hX t hjt
            have hq : 1 ≤ Q ^ (m - i.val) := one_le_pow₀ hQ
            calc
              ‖X' t - X t‖ ≤ δ := hXt
              _ ≤ δ * Q ^ (m - i.val) := by nlinarith [hδ, hq]
          · let Z' : Fin m → ℂ := flagScaleVector F B' X'
            let Z : Fin m → ℂ := flagScaleVector F B X
            let d : ℕ := m - (i.val + 1)
            have hd : d + 1 = m - i.val := by dsimp [d]; omega
            have hrec : ∀ q : Fin m, i < q → ‖Z' q - Z q‖ ≤ δ * Q ^ (m - q.val) := by
              intro q hiq
              have htailq : m - r ≤ q.val := by
                have hval : i.val < q.val := by simpa only [Fin.lt_def] using hiq
                omega
              exact ih q htailq (le_trans hji (le_of_lt hiq))
            have hdep' := fastRatioMotion_flagScaleVector_dependent F B' X' hfree
            have hdep := fastRatioMotion_flagScaleVector_dependent F B X hfree
            let U' : ℂ := ∑ q, (F.coefficient i q : ℂ) * Z' q + B' i
            let U : ℂ := ∑ q, (F.coefficient i q : ℂ) * Z q + B i
            let Δ : ℂ := U' - U
            have hU' : Z' i = Complex.exp U' := by simpa [Z', U'] using hdep'
            have hU : Z i = Complex.exp U := by simpa [Z, U] using hdep
            have hΔeq : Δ =
                (∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)) + (B' i - B i) := by
              dsimp [Δ, U', U]
              have hsplit :
                  (∑ q, (F.coefficient i q : ℂ) * Z' q) + B' i -
                    ((∑ q, (F.coefficient i q : ℂ) * Z q) + B i) =
                    ((∑ q, (F.coefficient i q : ℂ) * Z' q) -
                      (∑ q, (F.coefficient i q : ℂ) * Z q)) + (B' i - B i) := by abel
              rw [hsplit, ← Finset.sum_sub_distrib]
              congr 1
              apply Finset.sum_congr rfl
              intro q _
              ring
            have hrowSum : ∑ q, |F.coefficient i q| ≤ Sc := by
              dsimp [Sc]
              exact Finset.single_le_sum
                (f := fun a : Fin m => ∑ q, |F.coefficient a q|)
                (fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
                (Finset.mem_univ i)
            have hDeltaSum :
                ‖∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)‖ ≤ Sc * (δ * Q ^ d) := by
              calc
                ‖∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)‖ ≤
                    ∑ q, ‖(F.coefficient i q : ℂ) * (Z' q - Z q)‖ := norm_sum_le _ _
                _ ≤ ∑ q, |F.coefficient i q| * (δ * Q ^ d) := by
                    apply Finset.sum_le_sum
                    intro q _
                    by_cases hiq : i < q
                    · have hpow : m - q.val ≤ d := by
                        dsimp [d]
                        have hval : i.val < q.val := by simpa only [Fin.lt_def] using hiq
                        omega
                      have hbound := hrec q hiq
                      calc
                        ‖(F.coefficient i q : ℂ) * (Z' q - Z q)‖ =
                            |F.coefficient i q| * ‖Z' q - Z q‖ := by
                              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                        _ ≤ |F.coefficient i q| * (δ * Q ^ (m - q.val)) :=
                              mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
                        _ ≤ |F.coefficient i q| * (δ * Q ^ d) := by gcongr
                    · have hqi : q ≤ i := le_of_not_gt hiq
                      have hzero := F.triangular i q hqi
                      simp [hzero]
                _ = (∑ q, |F.coefficient i q|) * (δ * Q ^ d) := by rw [← Finset.sum_mul]
                _ ≤ Sc * (δ * Q ^ d) :=
                    mul_le_mul_of_nonneg_right hrowSum (by positivity)
            have hQpow : 1 ≤ Q ^ d := one_le_pow₀ hQ
            have hDeltabound : ‖Δ‖ ≤ (1 + Sc) * (δ * Q ^ d) := by
              rw [hΔeq]
              calc
                ‖(∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)) + (B' i - B i)‖ ≤
                    ‖∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)‖ + ‖B' i - B i‖ := norm_add_le _ _
                _ ≤ Sc * (δ * Q ^ d) + δ := add_le_add hDeltaSum (hB i)
                _ ≤ (1 + Sc) * (δ * Q ^ d) := by nlinarith [hδ, hSc, hQpow]
            have hdle : d + 1 ≤ m := by dsimp [d]; omega
            have hDeltaLeOne : ‖Δ‖ ≤ 1 := by
              calc
                ‖Δ‖ ≤ (1 + Sc) * (δ * Q ^ d) := hDeltabound
                _ ≤ Q * (δ * Q ^ d) :=
                    mul_le_mul_of_nonneg_right hQSc (by positivity)
                _ = δ * Q ^ (d + 1) := by rw [pow_succ]; ring
                _ ≤ δ * Q ^ m := by
                    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ hdle) hδ
                _ ≤ 1 := hsmall'
            have hdiff : Z' i - Z i = Z i * (Complex.exp Δ - 1) := by
              rw [hU', hU]
              have hUadd : U' = U + Δ := by dsimp [Δ]; ring
              rw [hUadd, Complex.exp_add]
              ring
            have hnormExp := Complex.norm_exp_sub_one_le hDeltaLeOne
            have hZi : ‖Z i‖ ≤ W := by simpa [Z] using hZ i hji
            calc
              ‖Z' i - Z i‖ = ‖Z i‖ * ‖Complex.exp Δ - 1‖ := by rw [hdiff, norm_mul]
              _ ≤ W * (2 * ‖Δ‖) := mul_le_mul hZi hnormExp (norm_nonneg _) (by positivity)
              _ ≤ W * (2 * ((1 + Sc) * (δ * Q ^ d))) := by gcongr
              _ = (2 * W * (1 + Sc)) * (δ * Q ^ d) := by ring
              _ ≤ Q * (δ * Q ^ d) := mul_le_mul_of_nonneg_right hfactor (by positivity)
              _ = δ * Q ^ (d + 1) := by rw [pow_succ]; ring
              _ = δ * Q ^ (m - i.val) := by rw [hd]
  intro i hji
  have h := hstep m i (by omega) hji
  have hpow : m - i.val ≤ m := by omega
  calc
    ‖flagScaleVector F B' X' i - flagScaleVector F B X i‖ ≤ δ * Q ^ (m - i.val) := h
    _ ≤ δ * Q ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ hpow) hδ

private theorem fastRatioMotion_inverse_product {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ν : ℝ) (hν : 0 ≤ ν)
    (x : ComplexSpace (n + k)) :
    (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
        (fastPoleRatio g (fastExtension D)).inverseSlot x *
      flagScales (fastExtension D) x g.ratioNode = 1 := by
  classical
  let E : FlagChartExtension D := fastExtension D
  let i : Fin m := g.ratioNode
  let Z : Fin m → ℂ := flagScales E x
  have hfixed : flagScaleStep F (E.background (complexOrdinaryPart x))
      (complexFreePart x) Z = Z := by
    simpa [Z, flagScales] using
      fastRatioMotion_flagScaleVector_fixed F (E.background (complexOrdinaryPart x))
        (complexFreePart x)
  have hi := congrFun hfixed i
  have hdep : i ∉ Set.range F.freeNode := g.ratio_dependent
  have hi' : Z i = Complex.exp
      (∑ l, (F.coefficient i l : ℂ) * Z l + E.background (complexOrdinaryPart x) i) := by
    simpa [flagScaleStep, hdep, Z] using hi.symm
  have hinv : (fastSlotEquiv g).symm ((fastPoleRatio g E).inverseSlot) =
      (⟨FastSlot.inverse, trivial⟩ : FastSlotIndex g) := by
    change (fastSlotEquiv g).symm
      ((fastSlotEquiv g) (⟨FastSlot.inverse, trivial⟩ : FastSlotIndex g)) = _
    exact Equiv.symm_apply_apply (fastSlotEquiv g) _
  have harg :
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
          (fastPoleRatio g E).inverseSlot x =
        Complex.exp (-∑ l, (F.coefficient i l : ℂ) * Z l) *
          Complex.exp (-E.background (complexOrdinaryPart x) i) := by
    change flagShiftFrom E 0
        (fastSlotExponent g (fastOmega S) ν
          ((fastSlotEquiv g).symm ((fastPoleRatio g E).inverseSlot)).1) x *
      fastSlotFactor g (fastChartData A) (fastOmega S) ν
        ((fastSlotEquiv g).symm ((fastPoleRatio g E).inverseSlot)).1
        (complexOrdinaryPart x) = _
    rw [hinv]
    simp [flagShiftFrom, fastSlotExponent, fastSlotFactor, E, i, Z]
  rw [harg]
  change Complex.exp (-∑ l, (F.coefficient i l : ℂ) * Z l) *
      Complex.exp (-E.background (complexOrdinaryPart x) i) * Z i = 1
  rw [hi']
  let T : ℂ := ∑ l, (F.coefficient i l : ℂ) * Z l
  let B : ℂ := E.background (complexOrdinaryPart x) i
  have hcancel : Complex.exp (-T) * Complex.exp (-B) * Complex.exp (T + B) = 1 := by
    calc
      Complex.exp (-T) * Complex.exp (-B) * Complex.exp (T + B) =
          Complex.exp ((-T) + (-B)) * Complex.exp (T + B) := by
            rw [← Complex.exp_add]
      _ = Complex.exp (-(T + B)) * Complex.exp (T + B) := by
            rw [show (-T) + (-B) = -(T + B) by ring]
      _ = Complex.exp (-(T + B) + (T + B)) := by
            rw [← Complex.exp_add]
      _ = 1 := by simp
  simpa [T, B, mul_assoc] using hcancel

/- Proof sketch. On the closed doubled chart ball, the background, clock remainder and ratio unit are Lipschitz. Apply the
triangular scale perturbation estimate to control the scales at nodes from `j` on. Every retained theta slot has an
exponential formula whose exponent uses only those later scales when the slot is not extracted; its relative change is
therefore bounded by the scale and background motions. For the ordinary theta slot, use the center bound on the
corresponding lead-inverse slot. The `slot_small` inequality bounds both correction sums at the center, and their motion
keeps the denominator correction away from zero throughout the ball. The inverse slot stays late through the ratio node,
and its product with that node's scale is one. Telescope the ratio unit, ratio-node scale and correction quotient. -/
/-- On complex balls of radius `ε (C₀ W)^{-(m+1)}` about a point of the `κ.radius` ball whose scales from node `j ≤ k` on
are bounded by `W` with real parts at most `s` and whose small arguments at band `j` lie in the slot polydisc, the
retained ratio at band `j` moves by at most `ε κ₂ W exp (c₂ s)`. Source: `08-mixed.tex:105–127,1170–1175`. -/
theorem fastRatio_motion {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ C₀ κ₂ c₂ : ℝ, 1 ≤ C₀ ∧ 0 ≤ κ₂ ∧ 0 ≤ c₂ ∧
      ∀ (j : ℕ) (W s ε : ℝ), j ≤ g.ratioNode.val → 1 ≤ W → 0 ≤ s → 0 < ε → ε ≤ 1 →
      ∀ x₀ x : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius →
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
        (∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x₀ l).re| ≤ s) →
        (∀ t, ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x₀).1 t‖ ≤ κ.slot) →
        ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) →
        ‖(fastPoleRatio g (fastExtension D)).value
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x) -
          (fastPoleRatio g (fastExtension D)).value
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x₀)‖ ≤
          ε * κ₂ * W * Real.exp (c₂ * s) := by
  classical
  let Y := fastChartData A
  let E := fastExtension D
  let B := fastBasePres g Y (fastOmega_pos S) ν hν
  let Q := fastPoleRatio g E
  obtain ⟨Lunit, U, hLunit, hU, hunit⟩ := fastRatioMotion_unit_lipschitz κ
  have hBgExists : ∀ l : Fin m, ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖E.background w l - E.background w' l‖ ≤ L * ‖w - w'‖ := by
    intro l
    exact fastBackground_lipschitz κ l
  choose Lbg hLbg using hBgExists
  have hClockExists : ∀ c : Fin 2, ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖(Y.clock c).value w - (Y.clock c).value w'‖ ≤ L * ‖w - w'‖ := by
    intro c
    simpa [Y] using fastClock_lipschitz κ c
  choose Lclock hLclock using hClockExists
  let Lb : ℝ := ∑ l, Lbg l
  let Lc : ℝ := ∑ c : Fin 2, Lclock c
  let Sc : ℝ := ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|
  let T : ℝ := 4 * (1 + Sc)
  let Mexp : ℝ := 2 * Sc * (Lb + 1) + 2 * Lb
  let Karg : ℝ := κ.slot * (2 * Mexp + Real.exp 1 * Lc)
  let Rrad : ℝ := 2 / κ.radius
  let C₀ : ℝ := max Rrad (max T (max (Lb + 1) (max Mexp (Karg / κ.slot))))
  let κ₂ : ℝ := 4 * (Lunit + U) + 4
  let c₂ : ℝ := 0
  have hLbgNonneg : ∀ l : Fin m, 0 ≤ Lbg l := fun l => (hLbg l).1
  have hLclockNonneg : ∀ c : Fin 2, 0 ≤ Lclock c := fun c => (hLclock c).1
  have hLbNonneg : 0 ≤ Lb := by
    dsimp [Lb]
    exact Finset.sum_nonneg fun l _ => hLbgNonneg l
  have hLcNonneg : 0 ≤ Lc := by
    dsimp [Lc]
    exact Finset.sum_nonneg fun c _ => hLclockNonneg c
  have hScNonneg : 0 ≤ Sc := by
    dsimp [Sc]
    positivity
  have hTOne : 1 ≤ T := by
    dsimp [T]
    nlinarith [hScNonneg]
  have hMexpNonneg : 0 ≤ Mexp := by
    dsimp [Mexp]
    positivity
  have hKargNonneg : 0 ≤ Karg := by
    dsimp [Karg]
    exact mul_nonneg κ.slot_pos.le
      (add_nonneg (mul_nonneg (by norm_num) hMexpNonneg)
        (mul_nonneg (Real.exp_pos 1).le hLcNonneg))
  have hC₀rad : Rrad ≤ C₀ := le_max_left _ _
  have hC₀T : T ≤ C₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC₀Lb : Lb + 1 ≤ C₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC₀Mexp : Mexp ≤ C₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hC₀Karg : Karg / κ.slot ≤ C₀ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hC₀ : 1 ≤ C₀ := le_trans hTOne hC₀T
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) hC₀
  refine ⟨C₀, κ₂, c₂, hC₀, ?_, le_rfl, ?_⟩
  · dsimp [κ₂]
    positivity
  · intro j W s ε hj hW hs hε hεle x₀ x hx₀ hscales hreal hslot hclose
    let w₀ := complexOrdinaryPart x₀
    let w := complexOrdinaryPart x
    let jF : Fin m := ⟨j, by omega⟩
    let d : ℝ := ‖x - x₀‖
    have hCW : 1 ≤ C₀ * W := one_le_mul_of_one_le_of_one_le hC₀ hW
    have hC₀Wpos : 0 < C₀ * W := lt_of_lt_of_le (by norm_num) hCW
    have hC₀Wpow : C₀ * W ≤ (C₀ * W) ^ (m + 1) :=
      le_self_pow₀ hCW (by omega)
    have hd : d < ε / (C₀ * W) ^ (m + 1) := hclose
    have hdEpsDiv : d ≤ ε / (C₀ * W) := by
      have hfrac : ε / (C₀ * W) ^ (m + 1) ≤ ε / (C₀ * W) :=
        div_le_div_of_nonneg_left hε.le hC₀Wpos hC₀Wpow
      exact (le_of_lt hd).trans hfrac
    have hdEps : d ≤ ε := by
      calc
        d ≤ ε / (C₀ * W) := hdEpsDiv
        _ ≤ ε := by
          rw [div_le_iff₀ hC₀Wpos]
          nlinarith [hCW, hε.le]
    have hwDiff : ‖w - w₀‖ ≤ d := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro q
      simpa [w, w₀, complexOrdinaryPart, d] using
        (norm_le_pi_norm (x - x₀) (Fin.castAdd k q))
    have hfreeDiff : ∀ q : Fin k, ‖complexFreePart x q - complexFreePart x₀ q‖ ≤ d := by
      intro q
      simpa [d, complexFreePart] using (norm_le_pi_norm (x - x₀) (Fin.natAdd n q))
    have hfracOrd : ε / (C₀ * W) ≤ ε / C₀ := by
      apply div_le_div_of_nonneg_left hε.le hC₀pos
      nlinarith [hW, hC₀pos]
    have hfrac : ε / (C₀ * W) ^ (m + 1) ≤ ε / (C₀ * W) :=
      div_le_div_of_nonneg_left hε.le hC₀Wpos hC₀Wpow
    have hdEpsDivLt : d < ε / (C₀ * W) := lt_of_lt_of_le hd hfrac
    have hdOrdLt : d < ε / C₀ := lt_of_lt_of_le hdEpsDivLt hfracOrd
    have hC₀radius : 1 / C₀ ≤ κ.radius / 2 := by
      have hmul : 2 ≤ C₀ * κ.radius := by
        apply (div_le_iff₀ κ.radius_pos).1
        simpa [Rrad] using hC₀rad
      rw [div_le_iff₀ hC₀pos]
      nlinarith [hmul]
    have hdRadius : d < κ.radius / 2 := by
      have hεratio : ε / C₀ ≤ 1 / C₀ := div_le_div_of_nonneg_right hεle hC₀pos.le
      exact lt_of_lt_of_le hdOrdLt (hεratio.trans hC₀radius)
    have hw₀Center : dist (fun i => (b i : ℂ)) w₀ < κ.radius := by
      rw [dist_comm]
      exact Metric.mem_ball.mp hx₀
    have hw₀w : dist w w₀ < κ.radius / 2 := by
      calc
        dist w w₀ = ‖w - w₀‖ := dist_eq_norm w w₀
        _ ≤ d := hwDiff
        _ < κ.radius / 2 := hdRadius
    have hw₀Center' : dist w₀ (fun i => (b i : ℂ)) < κ.radius := by
      simpa [dist_comm] using hw₀Center
    have hOrdBall : w ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * κ.radius) := by
      apply Metric.mem_ball.mpr
      calc
        dist w (fun i => (b i : ℂ)) ≤ dist w w₀ + dist w₀ (fun i => (b i : ℂ)) := dist_triangle _ _ _
        _ < κ.radius / 2 + κ.radius := add_lt_add hw₀w hw₀Center'
        _ = 3 / 2 * κ.radius := by ring
    have hOrdDomain : w ∈ Y.ordinaryDomain := by
      apply κ.ball_inside
      exact Metric.ball_subset_ball (by nlinarith [κ.radius_pos]) hOrdBall
    have hw₀Ball : w₀ ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) := by
      exact Metric.closedBall_subset_closedBall (by nlinarith [κ.radius_pos])
        (Metric.ball_subset_closedBall hx₀)
    have hwBall : w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) := by
      exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by nlinarith [κ.radius_pos]) hOrdBall)
    have hLbCoord : ∀ l : Fin m, Lbg l ≤ Lb := by
      intro l
      dsimp [Lb]
      exact Finset.single_le_sum (f := Lbg) (fun q _ => hLbgNonneg q) (Finset.mem_univ l)
    have hLcCoord : ∀ c : Fin 2, Lclock c ≤ Lc := by
      intro c
      dsimp [Lc]
      exact Finset.single_le_sum (f := Lclock) (fun q _ => hLclockNonneg q) (Finset.mem_univ c)
    have hBgMotion : ∀ l : Fin m, ‖E.background w l - E.background w₀ l‖ ≤ Lb * d := by
      intro l
      calc
        ‖E.background w l - E.background w₀ l‖ ≤ Lbg l * ‖w - w₀‖ :=
          (hLbg l).2 w hwBall w₀ hw₀Ball
        _ ≤ Lbg l * d := mul_le_mul_of_nonneg_left hwDiff (hLbg l).1
        _ ≤ Lb * d := mul_le_mul_of_nonneg_right (hLbCoord l) (norm_nonneg _)
    have hClockMotion : ∀ c : Fin 2,
        ‖(Y.clock c).value w - (Y.clock c).value w₀‖ ≤ Lc * d := by
      intro c
      calc
        ‖(Y.clock c).value w - (Y.clock c).value w₀‖ ≤ Lclock c * ‖w - w₀‖ :=
          (hLclock c).2 w hwBall w₀ hw₀Ball
        _ ≤ Lclock c * d := mul_le_mul_of_nonneg_left hwDiff (hLclock c).1
        _ ≤ Lc * d := mul_le_mul_of_nonneg_right (hLcCoord c) (norm_nonneg _)
    let δ : ℝ := (Lb + 1) * d
    let η : ℝ := ε * (Lb + 1) / (C₀ * W)
    have hδNonneg : 0 ≤ δ := by dsimp [δ]; positivity
    have hEtaNonneg : 0 ≤ η := by dsimp [η]; positivity
    have hδle : δ ≤ (Lb + 1) * (ε / (C₀ * W) ^ (m + 1)) := by
      dsimp [δ]
      exact mul_le_mul_of_nonneg_left (le_of_lt hd) (by linarith [hLbNonneg])
    have hTW : T * W ≤ C₀ * W :=
      mul_le_mul_of_nonneg_right hC₀T (by linarith [hW])
    have hpowTW : (T * W) ^ m ≤ (C₀ * W) ^ m := pow_le_pow_left₀ (by positivity) hTW _
    have hscaleBudget : δ * (T * W) ^ m ≤ η := by
      have hcancel : ε / (C₀ * W) ^ (m + 1) * (C₀ * W) ^ m = ε / (C₀ * W) := by
        rw [pow_succ]
        field_simp [ne_of_gt hC₀Wpos]
      calc
        δ * (T * W) ^ m ≤ (Lb + 1) * (ε / (C₀ * W) ^ (m + 1)) * (C₀ * W) ^ m := by
          calc
            δ * (T * W) ^ m ≤ ((Lb + 1) * (ε / (C₀ * W) ^ (m + 1))) * (T * W) ^ m := by
              gcongr
            _ ≤ ((Lb + 1) * (ε / (C₀ * W) ^ (m + 1))) * (C₀ * W) ^ m := by gcongr
        _ = (Lb + 1) * (ε / (C₀ * W) ^ (m + 1) * (C₀ * W) ^ m) := by ring
        _ = (Lb + 1) * (ε / (C₀ * W)) := by rw [hcancel]
        _ = η := by dsimp [η]; ring
    have hEtaLeEps : η ≤ ε := by
      dsimp [η]
      rw [div_le_iff₀ hC₀Wpos]
      have hLbC0 : Lb + 1 ≤ C₀ := hC₀Lb
      have hC0base : C₀ ≤ C₀ * W := by
        have h := mul_le_mul_of_nonneg_left hW hC₀pos.le
        simpa using h
      exact mul_le_mul_of_nonneg_left (hLbC0.trans hC0base) hε.le
    have hsmall : δ * (T * W) ^ m ≤ 1 := by linarith [hscaleBudget, hEtaLeEps, hεle]
    have hZcenter : ∀ l : Fin m, jF ≤ l →
        ‖flagScaleVector F (E.background w₀) (complexFreePart x₀) l‖ ≤ W := by
      intro l hl
      have hjl : j ≤ l.val := Fin.le_iff_val_le_val.mp hl
      simpa [flagScales, E, w₀] using hscales l hjl
    have hBpert : ∀ l : Fin m, ‖E.background w l - E.background w₀ l‖ ≤ δ := by
      intro l
      calc
        ‖E.background w l - E.background w₀ l‖ ≤ Lb * d := hBgMotion l
        _ ≤ δ := by dsimp [δ]; nlinarith [hLbNonneg, norm_nonneg (x - x₀)]
    have hXpert : ∀ q : Fin k, jF ≤ F.freeNode q →
        ‖complexFreePart x q - complexFreePart x₀ q‖ ≤ δ := by
      intro q _
      calc
        ‖complexFreePart x q - complexFreePart x₀ q‖ ≤ d := hfreeDiff q
        _ ≤ δ := by dsimp [δ]; nlinarith [hLbNonneg, norm_nonneg (x - x₀)]
    have hscalePert := fastRatioMotion_flagScaleVector_perturb F jF hW (by linarith [hδNonneg])
      hZcenter hBpert hXpert (by simpa [T, Sc] using hsmall)
    have hScaleMotion : ∀ l : Fin m, jF ≤ l →
        ‖flagScales E x l - flagScales E x₀ l‖ ≤ η := by
      intro l hl
      have h := hscalePert l hl
      simpa [flagScales, E, w, w₀] using h.trans hscaleBudget
    have hEtaC0 : η ≤ ε * (Lb + 1) / C₀ := by
      dsimp [η]
      have hden : C₀ ≤ C₀ * W := by nlinarith [hW, hC₀pos]
      exact div_le_div_of_nonneg_left (mul_nonneg hε.le (by linarith [hLbNonneg])) hC₀pos hden
    have hdecrease : d ≤ ε / C₀ := by
      calc
        d ≤ ε / (C₀ * W) := hdEpsDiv
        _ ≤ ε / C₀ := by
          apply div_le_div_of_nonneg_left hε.le hC₀pos
          nlinarith [hW, hC₀pos]
    have hArgBudget : Karg * ε / C₀ ≤ κ.slot := by
      have hC : Karg / κ.slot ≤ C₀ := hC₀Karg
      have hslot : 0 < κ.slot := κ.slot_pos
      rw [div_le_iff₀ hC₀pos]
      rw [div_le_iff₀ hslot] at hC
      nlinarith [mul_nonneg hε.le hslot.le]
    have hMexpEps : Mexp * ε / C₀ ≤ ε := by
      rw [div_le_iff₀ hC₀pos]
      nlinarith [hC₀Mexp, hεle]
    have hrowSumBound (i : Fin m) : ∑ q, |F.coefficient i q| ≤ Sc := by
      dsimp [Sc]
      exact Finset.single_le_sum
        (f := fun a : Fin m => ∑ q, |F.coefficient a q|)
        (fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
    have hrowDiffBound (i l : Fin m) :
        ∑ q, |F.coefficient i q - F.coefficient l q| ≤ 2 * Sc := by
      calc
        ∑ q, |F.coefficient i q - F.coefficient l q| ≤
            ∑ q, (|F.coefficient i q| + |F.coefficient l q|) := by
              apply Finset.sum_le_sum
              intro q _
              simpa only [sub_zero, zero_sub, abs_neg] using
                (abs_sub_le (F.coefficient i q) 0 (F.coefficient l q))
        _ = (∑ q, |F.coefficient i q|) + ∑ q, |F.coefficient l q| := by
              rw [Finset.sum_add_distrib]
        _ ≤ Sc + Sc := add_le_add (hrowSumBound i) (hrowSumBound l)
        _ = 2 * Sc := by ring
    have hExpRowMotion : ∀ v : Space m, j ≤ flagFirstIndex v →
        (∑ q, |v q|) ≤ 2 * Sc →
        ‖(∑ q, (v q : ℂ) * flagScales E x q) -
            (∑ q, (v q : ℂ) * flagScales E x₀ q)‖ ≤ 2 * Sc * η := by
      intro v hfirst hrow
      have hsumEq :
          (∑ q, (v q : ℂ) * flagScales E x q) -
              (∑ q, (v q : ℂ) * flagScales E x₀ q) =
            ∑ q, (v q : ℂ) * (flagScales E x q - flagScales E x₀ q) := by
        calc
          _ = ∑ q, ((v q : ℂ) * flagScales E x q -
              (v q : ℂ) * flagScales E x₀ q) := by rw [← Finset.sum_sub_distrib]
          _ = _ := by
            apply Finset.sum_congr rfl
            intro q _
            ring
      rw [hsumEq]
      calc
        ‖∑ q, (v q : ℂ) * (flagScales E x q - flagScales E x₀ q)‖ ≤
            ∑ q, ‖(v q : ℂ) * (flagScales E x q - flagScales E x₀ q)‖ := norm_sum_le _ _
        _ ≤ ∑ q, |v q| * η := by
          apply Finset.sum_le_sum
          intro q _
          by_cases hq : q.val < j
          · have hzero : v q = 0 := fastFlagExponent_zero_of_lt (lt_of_lt_of_le hq hfirst)
            simp [hzero]
          · have hjq : j ≤ q.val := by omega
            have hscale := hScaleMotion q (Fin.le_iff_val_le_val.mpr hjq)
            calc
              ‖(v q : ℂ) * (flagScales E x q - flagScales E x₀ q)‖ =
                  |v q| * ‖flagScales E x q - flagScales E x₀ q‖ := by
                    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              _ ≤ |v q| * η := mul_le_mul_of_nonneg_left hscale (abs_nonneg _)
        _ = (∑ q, |v q|) * η := by rw [← Finset.sum_mul]
        _ ≤ (2 * Sc) * η := mul_le_mul_of_nonneg_right hrow hEtaNonneg
    have hKargC₀ : Karg / C₀ ≤ κ.slot := by
      have hC : Karg / κ.slot ≤ C₀ := hC₀Karg
      rw [div_le_iff₀ hC₀pos]
      rw [div_le_iff₀ κ.slot_pos] at hC
      nlinarith [hC]
    have hKargEpsNonneg : 0 ≤ Karg * ε / C₀ :=
      div_nonneg (mul_nonneg hKargNonneg hε.le) hC₀pos.le
    let e : FastSlotIndex g ≃ Fin B.count := fastSlotEquiv g
    let y := B.pointAt j x
    let y₀ := B.pointAt j x₀
    let numCoeff : Fin B.count → ℂ := fun t => fastThetaCoeff g 1 (e.symm t).1
    let denCoeff : Fin B.count → ℂ := fun t => fastThetaCoeff g 0 (e.symm t).1
    let Stheta : ℝ := ∑ q : FastSlotIndex g,
      (‖fastThetaCoeff g 0 q.1‖ + ‖fastThetaCoeff g 1 q.1‖)
    have hStheta : κ.slot * Stheta ≤ 1 / 8 := by
      have hsml : κ.slot * (1 + Stheta) ≤ 1 / 8 := by
        simpa [Stheta, add_comm] using κ.slot_small
      nlinarith [κ.slot_pos]
    have hSthetaBound : Stheta ≤ 1 / (8 * κ.slot) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) κ.slot_pos)]
      nlinarith [hStheta]
    have hNumCoeffSum : ∑ t, ‖numCoeff t‖ ≤ Stheta := by
      calc
        ∑ t, ‖numCoeff t‖ = ∑ q : FastSlotIndex g, ‖fastThetaCoeff g 1 q.1‖ := by
          simpa [numCoeff] using
            (e.symm.sum_comp (fun q : FastSlotIndex g => ‖fastThetaCoeff g 1 q.1‖))
        _ ≤ Stheta := by
          dsimp [Stheta]
          apply Finset.sum_le_sum
          intro q _
          exact le_add_of_nonneg_left (norm_nonneg _)
    have hDenCoeffSum : ∑ t, ‖denCoeff t‖ ≤ Stheta := by
      calc
        ∑ t, ‖denCoeff t‖ = ∑ q : FastSlotIndex g, ‖fastThetaCoeff g 0 q.1‖ := by
          simpa [denCoeff] using
            (e.symm.sum_comp (fun q : FastSlotIndex g => ‖fastThetaCoeff g 0 q.1‖))
        _ ≤ Stheta := by
          dsimp [Stheta]
          apply Finset.sum_le_sum
          intro q _
          exact le_add_of_nonneg_right (norm_nonneg _)
    have hslotWeighted : ∀ q : FastSlotIndex g,
        ‖fastThetaCoeff g 1 q.1‖ *
            ‖y.1 (e q) - y₀.1 (e q)‖ +
          ‖fastThetaCoeff g 0 q.1‖ *
            ‖y.1 (e q) - y₀.1 (e q)‖ ≤
          (‖fastThetaCoeff g 1 q.1‖ + ‖fastThetaCoeff g 0 q.1‖) *
            (Karg * ε / C₀) := by
      intro q
      rcases q with ⟨slot, hvalid⟩
      cases slot with
      | thetaNode c l =>
          have harg := fastRatioMotion_thetaNode_argument_exp Y ν hν c l hvalid
          have hmove : ‖y.1 (e ⟨FastSlot.thetaNode c l, hvalid⟩) -
              y₀.1 (e ⟨FastSlot.thetaNode c l, hvalid⟩)‖ ≤ Karg * ε / C₀ := by
            by_cases hLate : ¬ B.Early j (e ⟨FastSlot.thetaNode c l, hvalid⟩)
            · have hfirst : j ≤ flagFirstIndex
                (B.exponent (e ⟨FastSlot.thetaNode c l, hvalid⟩)) := by
                  unfold FlagPresentation.Early at hLate
                  omega
              have hv : j ≤ flagFirstIndex (fastSlotExponent g (fastOmega S : ℝ) ν
                  (FastSlot.thetaNode c l)) := by
                rw [← fastBasePres_exponent_slot Y (fastOmega_pos S) ν hν
                  (FastSlot.thetaNode c l) hvalid]
                exact hfirst
              have hrow := hrowDiffBound (g.leadingNode c) l
              have hrowMove := hExpRowMotion
                (F.coefficient (g.leadingNode c) - F.coefficient l) hv (by
                  simpa using hrow)
              let gx : ℂ := -(∑ q, ((F.coefficient (g.leadingNode c) q - F.coefficient l q : ℝ) : ℂ) *
                  flagScales E x q) + E.background w l - E.background w (g.leadingNode c)
              let gx₀ : ℂ := -(∑ q, ((F.coefficient (g.leadingNode c) q - F.coefficient l q : ℝ) : ℂ) *
                  flagScales E x₀ q) + E.background w₀ l - E.background w₀ (g.leadingNode c)
              let Δ : ℂ := gx - gx₀
              have hbg : ‖(E.background w l - E.background w (g.leadingNode c)) -
                  (E.background w₀ l - E.background w₀ (g.leadingNode c))‖ ≤ 2 * Lb * d := by
                have hbgEq : (E.background w l - E.background w (g.leadingNode c)) -
                    (E.background w₀ l - E.background w₀ (g.leadingNode c)) =
                    (E.background w l - E.background w₀ l) -
                      (E.background w (g.leadingNode c) - E.background w₀ (g.leadingNode c)) := by ring
                rw [hbgEq]
                calc
                  _ ≤ ‖E.background w l - E.background w₀ l‖ +
                      ‖E.background w (g.leadingNode c) - E.background w₀ (g.leadingNode c)‖ := norm_sub_le _ _
                  _ ≤ Lb * d + Lb * d := add_le_add (hBgMotion l) (hBgMotion (g.leadingNode c))
                  _ = 2 * Lb * d := by ring
              have hΔ : ‖Δ‖ ≤ Mexp * ε / C₀ := by
                have hdecomp : Δ = -((∑ q, ((F.coefficient (g.leadingNode c) q - F.coefficient l q : ℝ) : ℂ) *
                    flagScales E x q) -
                    ∑ q, ((F.coefficient (g.leadingNode c) q - F.coefficient l q : ℝ) : ℂ) *
                      flagScales E x₀ q) +
                    ((E.background w l - E.background w (g.leadingNode c)) -
                      (E.background w₀ l - E.background w₀ (g.leadingNode c))) := by
                  dsimp [Δ, gx, gx₀]
                  ring
                rw [hdecomp]
                calc
                  ‖-((∑ q, ((F.coefficient (g.leadingNode c) q - F.coefficient l q : ℝ) : ℂ) *
                      flagScales E x q) -
                      ∑ q, ((F.coefficient (g.leadingNode c) q - F.coefficient l q : ℝ) : ℂ) *
                        flagScales E x₀ q) +
                    ((E.background w l - E.background w (g.leadingNode c)) -
                      (E.background w₀ l - E.background w₀ (g.leadingNode c)))‖ ≤
                      2 * Sc * η + 2 * Lb * d := by
                    calc
                      _ ≤ ‖-((∑ q, ((F.coefficient (g.leadingNode c) q - F.coefficient l q : ℝ) : ℂ) *
                          flagScales E x q) -
                          ∑ q, ((F.coefficient (g.leadingNode c) q - F.coefficient l q : ℝ) : ℂ) *
                            flagScales E x₀ q)‖ +
                          ‖(E.background w l - E.background w (g.leadingNode c)) -
                            (E.background w₀ l - E.background w₀ (g.leadingNode c))‖ := norm_add_le _ _
                      _ = ‖(∑ q, ((F.coefficient (g.leadingNode c) q - F.coefficient l q : ℝ) : ℂ) *
                          flagScales E x q) -
                          ∑ q, ((F.coefficient (g.leadingNode c) q - F.coefficient l q : ℝ) : ℂ) *
                            flagScales E x₀ q‖ +
                          ‖(E.background w l - E.background w (g.leadingNode c)) -
                            (E.background w₀ l - E.background w₀ (g.leadingNode c))‖ := by
                              rw [norm_neg]
                      _ ≤ 2 * Sc * η + 2 * Lb * d := add_le_add hrowMove hbg
                  _ ≤ 2 * Sc * (ε * (Lb + 1) / C₀) + 2 * Lb * (ε / C₀) := by
                    exact add_le_add
                      (mul_le_mul_of_nonneg_left hEtaC0 (by positivity))
                      (mul_le_mul_of_nonneg_left hdecrease (by positivity))
                  _ = Mexp * ε / C₀ := by dsimp [Mexp]; ring
              have hΔone : ‖Δ‖ ≤ 1 := by
                calc ‖Δ‖ ≤ Mexp * ε / C₀ := hΔ
                  _ ≤ ε := hMexpEps
                  _ ≤ 1 := hεle
              have hExpSub := Complex.norm_exp_sub_one_le hΔone
              have hformulaX : B.argument (e ⟨FastSlot.thetaNode c l, hvalid⟩) x = Complex.exp gx := by
                change (fastBasePres g Y (fastOmega_pos S) ν hν).argument
                    (fastSlotEquiv g ⟨FastSlot.thetaNode c l, hvalid⟩) x =
                  Complex.exp (-(∑ q, ((F.coefficient (g.leadingNode c) q - F.coefficient l q : ℝ) : ℂ) *
                    flagScales E x q) + E.background w l - E.background w (g.leadingNode c))
                simpa [w] using harg x
              have hformulaX₀ : B.argument (e ⟨FastSlot.thetaNode c l, hvalid⟩) x₀ = Complex.exp gx₀ := by
                change (fastBasePres g Y (fastOmega_pos S) ν hν).argument
                    (fastSlotEquiv g ⟨FastSlot.thetaNode c l, hvalid⟩) x₀ =
                  Complex.exp (-(∑ q, ((F.coefficient (g.leadingNode c) q - F.coefficient l q : ℝ) : ℂ) *
                    flagScales E x₀ q) + E.background w₀ l - E.background w₀ (g.leadingNode c))
                simpa [w₀] using harg x₀
              have hLateX : y.1 (e ⟨FastSlot.thetaNode c l, hvalid⟩) =
                  B.argument (e ⟨FastSlot.thetaNode c l, hvalid⟩) x := by
                simp [y, FlagPresentation.pointAt, hLate]
              have hLateX₀ : y₀.1 (e ⟨FastSlot.thetaNode c l, hvalid⟩) =
                  B.argument (e ⟨FastSlot.thetaNode c l, hvalid⟩) x₀ := by
                simp [y₀, FlagPresentation.pointAt, hLate]
              have hGadd : gx = gx₀ + Δ := by dsimp [Δ]; ring
              have hfactor : Complex.exp gx = Complex.exp gx₀ * Complex.exp Δ := by
                rw [hGadd, Complex.exp_add]
              calc
                ‖y.1 (e ⟨FastSlot.thetaNode c l, hvalid⟩) -
                    y₀.1 (e ⟨FastSlot.thetaNode c l, hvalid⟩)‖ =
                    ‖Complex.exp gx₀ * (Complex.exp Δ - 1)‖ := by
                      rw [hLateX, hLateX₀, hformulaX, hformulaX₀, hfactor]
                      congr 1
                      ring
                _ = ‖Complex.exp gx₀‖ * ‖Complex.exp Δ - 1‖ := norm_mul _ _
                _ ≤ κ.slot * (2 * ‖Δ‖) := by
                  apply mul_le_mul
                  · calc
                      ‖Complex.exp gx₀‖ = ‖B.argument (e ⟨FastSlot.thetaNode c l, hvalid⟩) x₀‖ := by
                        rw [← hformulaX₀]
                      _ = ‖y₀.1 (e ⟨FastSlot.thetaNode c l, hvalid⟩)‖ := by rw [← hLateX₀]
                      _ ≤ κ.slot := hslot _
                  · exact hExpSub
                  · exact norm_nonneg _
                  · exact κ.slot_pos.le
                _ ≤ Karg * ε / C₀ := by
                  calc
                    _ ≤ κ.slot * (2 * (Mexp * ε / C₀)) := by
                      exact mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left hΔ (by norm_num)) κ.slot_pos.le
                    _ ≤ κ.slot * (2 * (Mexp * ε / C₀) +
                        Real.exp 1 * Lc * ε / C₀) := by
                          apply mul_le_mul_of_nonneg_left
                          · exact le_add_of_nonneg_right (by positivity)
                          · exact κ.slot_pos.le
                    _ = Karg * ε / C₀ := by dsimp [Karg]; ring
            · have hEarly : B.Early j (e ⟨FastSlot.thetaNode c l, hvalid⟩) := not_not.mp hLate
              simp [y, y₀, FlagPresentation.pointAt, hEarly, hKargEpsNonneg]
          calc
            _ = (‖fastThetaCoeff g 1 (FastSlot.thetaNode c l)‖ +
                ‖fastThetaCoeff g 0 (FastSlot.thetaNode c l)‖) *
                ‖y.1 (e ⟨FastSlot.thetaNode c l, hvalid⟩) -
                  y₀.1 (e ⟨FastSlot.thetaNode c l, hvalid⟩)‖ := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hmove
              (add_nonneg (norm_nonneg _) (norm_nonneg _))
      | thetaOrdinary c =>
          have hmove : ‖y.1 (e ⟨FastSlot.thetaOrdinary c, trivial⟩) -
              y₀.1 (e ⟨FastSlot.thetaOrdinary c, trivial⟩)‖ ≤ Karg * ε / C₀ := by
            by_cases hLate : ¬ B.Early j (e ⟨FastSlot.thetaOrdinary c, trivial⟩)
            · have hfirst : j ≤ flagFirstIndex
                (B.exponent (e ⟨FastSlot.thetaOrdinary c, trivial⟩)) := by
                  unfold FlagPresentation.Early at hLate
                  omega
              have hv : j ≤ flagFirstIndex (fastSlotExponent g (fastOmega S : ℝ) ν
                  (FastSlot.thetaOrdinary c)) := by
                rw [← fastBasePres_exponent_slot Y (fastOmega_pos S) ν hν
                  (FastSlot.thetaOrdinary c) trivial]
                exact hfirst
              have hrow : ∑ q, |F.coefficient (g.leadingNode c) q| ≤ 2 * Sc := by
                exact (hrowSumBound (g.leadingNode c)).trans (by linarith [hScNonneg])
              have hrowMove := hExpRowMotion (F.coefficient (g.leadingNode c)) hv (by
                simpa using hrow)
              let gx : ℂ := -(∑ q, (F.coefficient (g.leadingNode c) q : ℂ) * flagScales E x q) -
                E.background w (g.leadingNode c)
              let gx₀ : ℂ := -(∑ q, (F.coefficient (g.leadingNode c) q : ℂ) * flagScales E x₀ q) -
                E.background w₀ (g.leadingNode c)
              let Δ : ℂ := gx - gx₀
              have hΔ : ‖Δ‖ ≤ Mexp * ε / C₀ := by
                have hdecomp : Δ = -((∑ q, (F.coefficient (g.leadingNode c) q : ℂ) *
                    flagScales E x q) -
                    ∑ q, (F.coefficient (g.leadingNode c) q : ℂ) * flagScales E x₀ q) -
                    (E.background w (g.leadingNode c) - E.background w₀ (g.leadingNode c)) := by
                  dsimp [Δ, gx, gx₀]
                  ring
                rw [hdecomp]
                calc
                  ‖-((∑ q, (F.coefficient (g.leadingNode c) q : ℂ) * flagScales E x q) -
                      ∑ q, (F.coefficient (g.leadingNode c) q : ℂ) * flagScales E x₀ q) -
                    (E.background w (g.leadingNode c) - E.background w₀ (g.leadingNode c))‖ ≤
                      2 * Sc * η + Lb * d := by
                    calc
                      _ ≤ ‖-((∑ q, (F.coefficient (g.leadingNode c) q : ℂ) * flagScales E x q) -
                          ∑ q, (F.coefficient (g.leadingNode c) q : ℂ) * flagScales E x₀ q)‖ +
                          ‖E.background w (g.leadingNode c) - E.background w₀ (g.leadingNode c)‖ := norm_sub_le _ _
                      _ = ‖(∑ q, (F.coefficient (g.leadingNode c) q : ℂ) * flagScales E x q) -
                          ∑ q, (F.coefficient (g.leadingNode c) q : ℂ) * flagScales E x₀ q‖ +
                          ‖E.background w (g.leadingNode c) - E.background w₀ (g.leadingNode c)‖ := by
                            rw [norm_neg]
                      _ ≤ 2 * Sc * η + Lb * d := add_le_add hrowMove (hBgMotion (g.leadingNode c))
                  _ ≤ 2 * Sc * (ε * (Lb + 1) / C₀) + 2 * Lb * (ε / C₀) := by
                    apply add_le_add
                    · exact mul_le_mul_of_nonneg_left hEtaC0 (by positivity)
                    · calc
                        Lb * d ≤ Lb * (ε / C₀) := mul_le_mul_of_nonneg_left hdecrease hLbNonneg
                        _ ≤ 2 * Lb * (ε / C₀) := by
                          have hpos : 0 ≤ ε / C₀ := div_nonneg hε.le hC₀pos.le
                          have hLb2 : Lb ≤ 2 * Lb := by nlinarith [hLbNonneg]
                          exact mul_le_mul_of_nonneg_right hLb2 hpos
                  _ = Mexp * ε / C₀ := by dsimp [Mexp]; ring
              have hΔone : ‖Δ‖ ≤ 1 := by
                calc ‖Δ‖ ≤ Mexp * ε / C₀ := hΔ
                  _ ≤ ε := hMexpEps
                  _ ≤ 1 := hεle
              have hExpSub := Complex.norm_exp_sub_one_le hΔone
              have hExpNorm : ‖Complex.exp Δ‖ ≤ Real.exp 1 := by
                rw [Complex.norm_exp]
                apply Real.exp_le_exp.mpr
                calc
                  Δ.re ≤ |Δ.re| := le_abs_self _
                  _ ≤ ‖Δ‖ := Complex.abs_re_le_norm Δ
                  _ ≤ 1 := hΔone
              have hformulaX : B.argument (e ⟨FastSlot.thetaOrdinary c, trivial⟩) x =
                  (Y.clock c).value w * Complex.exp gx := by
                change (fastBasePres g Y (fastOmega_pos S) ν hν).argument
                    (fastSlotEquiv g ⟨FastSlot.thetaOrdinary c, trivial⟩) x =
                  (Y.clock c).value (complexOrdinaryPart x) *
                    Complex.exp (-(∑ q, (F.coefficient (g.leadingNode c) q : ℂ) * flagScales E x q) -
                      E.background (complexOrdinaryPart x) (g.leadingNode c))
                exact fastRatioMotion_thetaOrdinary_argument_exp Y ν hν c x
              have hformulaX₀ : B.argument (e ⟨FastSlot.thetaOrdinary c, trivial⟩) x₀ =
                  (Y.clock c).value w₀ * Complex.exp gx₀ := by
                change (fastBasePres g Y (fastOmega_pos S) ν hν).argument
                    (fastSlotEquiv g ⟨FastSlot.thetaOrdinary c, trivial⟩) x₀ =
                  (Y.clock c).value (complexOrdinaryPart x₀) *
                    Complex.exp (-(∑ q, (F.coefficient (g.leadingNode c) q : ℂ) * flagScales E x₀ q) -
                      E.background (complexOrdinaryPart x₀) (g.leadingNode c))
                exact fastRatioMotion_thetaOrdinary_argument_exp Y ν hν c x₀
              have hOrdLate : ¬ B.Early j (e ⟨FastSlot.leadInverse c, trivial⟩) := by
                have hexp : B.exponent (e ⟨FastSlot.thetaOrdinary c, trivial⟩) =
                    B.exponent (e ⟨FastSlot.leadInverse c, trivial⟩) := by
                  calc
                    B.exponent (e ⟨FastSlot.thetaOrdinary c, trivial⟩) =
                        fastSlotExponent g (fastOmega S) ν (FastSlot.thetaOrdinary c) := by
                          change (fastBasePres g Y (fastOmega_pos S) ν hν).exponent
                            (fastSlotEquiv g ⟨FastSlot.thetaOrdinary c, trivial⟩) = _
                          exact fastBasePres_exponent_slot Y (fastOmega_pos S) ν hν
                            (FastSlot.thetaOrdinary c) trivial
                    _ = fastSlotExponent g (fastOmega S) ν (FastSlot.leadInverse c) := rfl
                    _ = B.exponent (e ⟨FastSlot.leadInverse c, trivial⟩) := by
                          change fastSlotExponent g (fastOmega S) ν (FastSlot.leadInverse c) =
                            (fastBasePres g Y (fastOmega_pos S) ν hν).exponent
                              (fastSlotEquiv g ⟨FastSlot.leadInverse c, trivial⟩)
                          exact (fastBasePres_exponent_slot Y (fastOmega_pos S) ν hν
                            (FastSlot.leadInverse c) trivial).symm
                unfold FlagPresentation.Early at hLate ⊢
                rw [← hexp]
                exact hLate
              have hq0pt : y₀.1 (e ⟨FastSlot.leadInverse c, trivial⟩) =
                  B.argument (e ⟨FastSlot.leadInverse c, trivial⟩) x₀ := by
                simp [y₀, FlagPresentation.pointAt, hOrdLate]
              have hq0 : ‖B.argument (e ⟨FastSlot.leadInverse c, trivial⟩) x₀‖ ≤ κ.slot := by
                rw [← hq0pt]
                exact hslot _
              have hq0formula : B.argument (e ⟨FastSlot.leadInverse c, trivial⟩) x₀ = Complex.exp gx₀ := by
                change (fastBasePres g Y (fastOmega_pos S) ν hν).argument
                    (fastSlotEquiv g ⟨FastSlot.leadInverse c, trivial⟩) x₀ =
                  Complex.exp (-(∑ q, (F.coefficient (g.leadingNode c) q : ℂ) * flagScales E x₀ q) -
                    E.background (complexOrdinaryPart x₀) (g.leadingNode c))
                exact fastRatioMotion_leadInverse_argument_exp Y ν hν c x₀
              have hfactor : Complex.exp gx = Complex.exp gx₀ * Complex.exp Δ := by
                have hGadd : gx = gx₀ + Δ := by dsimp [Δ]; ring
                rw [hGadd, Complex.exp_add]
              have hLateX : y.1 (e ⟨FastSlot.thetaOrdinary c, trivial⟩) =
                  B.argument (e ⟨FastSlot.thetaOrdinary c, trivial⟩) x := by
                change (if B.Early j (e ⟨FastSlot.thetaOrdinary c, trivial⟩) then 0 else
                  B.argument (e ⟨FastSlot.thetaOrdinary c, trivial⟩) x) = _
                rw [if_neg hLate]
              have hLateX₀ : y₀.1 (e ⟨FastSlot.thetaOrdinary c, trivial⟩) =
                  B.argument (e ⟨FastSlot.thetaOrdinary c, trivial⟩) x₀ := by
                change (if B.Early j (e ⟨FastSlot.thetaOrdinary c, trivial⟩) then 0 else
                  B.argument (e ⟨FastSlot.thetaOrdinary c, trivial⟩) x₀) = _
                rw [if_neg hLate]
              have hRdiff : ‖(Y.clock c).value w - (Y.clock c).value w₀‖ ≤ Lc * d := hClockMotion c
              have hslotExp₀ : ‖Complex.exp gx₀‖ ≤ κ.slot := by
                calc
                  ‖Complex.exp gx₀‖ =
                      ‖B.argument (e ⟨FastSlot.leadInverse c, trivial⟩) x₀‖ := by rw [← hq0formula]
                  _ = ‖y₀.1 (e ⟨FastSlot.leadInverse c, trivial⟩)‖ := by rw [← hq0pt]
                  _ ≤ κ.slot := hslot _
              have hdecomp :
                  y.1 (e ⟨FastSlot.thetaOrdinary c, trivial⟩) -
                    y₀.1 (e ⟨FastSlot.thetaOrdinary c, trivial⟩) =
                  y₀.1 (e ⟨FastSlot.thetaOrdinary c, trivial⟩) *
                      (Complex.exp Δ - 1) +
                    ((Y.clock c).value w - (Y.clock c).value w₀) *
                      B.argument (e ⟨FastSlot.leadInverse c, trivial⟩) x₀ * Complex.exp Δ := by
                rw [hLateX, hLateX₀, hformulaX, hformulaX₀, hq0formula, hfactor]
                ring
              calc
                ‖y.1 (e ⟨FastSlot.thetaOrdinary c, trivial⟩) -
                    y₀.1 (e ⟨FastSlot.thetaOrdinary c, trivial⟩)‖ ≤
                  ‖y₀.1 (e ⟨FastSlot.thetaOrdinary c, trivial⟩) *
                      (Complex.exp Δ - 1)‖ +
                    ‖((Y.clock c).value w - (Y.clock c).value w₀) *
                      B.argument (e ⟨FastSlot.leadInverse c, trivial⟩) x₀ * Complex.exp Δ‖ := by
                    rw [hdecomp]
                    exact norm_add_le _ _
                _ ≤ κ.slot * (2 * ‖Δ‖) + (Lc * d) * κ.slot * Real.exp 1 := by
                    have hterm₁ : ‖y₀.1 (e ⟨FastSlot.thetaOrdinary c, trivial⟩) *
                        (Complex.exp Δ - 1)‖ ≤ κ.slot * (2 * ‖Δ‖) := by
                      rw [norm_mul]
                      calc
                        _ ≤ κ.slot * ‖Complex.exp Δ - 1‖ :=
                          mul_le_mul_of_nonneg_right (hslot _) (norm_nonneg _)
                        _ ≤ κ.slot * (2 * ‖Δ‖) :=
                          mul_le_mul_of_nonneg_left hExpSub κ.slot_pos.le
                    have hterm₂ : ‖((Y.clock c).value w - (Y.clock c).value w₀) *
                        B.argument (e ⟨FastSlot.leadInverse c, trivial⟩) x₀ * Complex.exp Δ‖ ≤
                        (Lc * d) * κ.slot * Real.exp 1 := by
                      have hLcd : 0 ≤ Lc * d := mul_nonneg hLcNonneg (norm_nonneg (x - x₀))
                      have hslotExp : κ.slot * ‖Complex.exp Δ‖ ≤ κ.slot * Real.exp 1 :=
                        mul_le_mul_of_nonneg_left hExpNorm κ.slot_pos.le
                      rw [norm_mul, norm_mul]
                      calc
                        _ = ‖(Y.clock c).value w - (Y.clock c).value w₀‖ *
                            (‖B.argument (e ⟨FastSlot.leadInverse c, trivial⟩) x₀‖ *
                              ‖Complex.exp Δ‖) := by ring
                        _ ≤ (Lc * d) *
                            (‖B.argument (e ⟨FastSlot.leadInverse c, trivial⟩) x₀‖ *
                              ‖Complex.exp Δ‖) :=
                              mul_le_mul_of_nonneg_right hRdiff
                                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                        _ ≤ (Lc * d) * (κ.slot * ‖Complex.exp Δ‖) :=
                              mul_le_mul_of_nonneg_left
                                (mul_le_mul_of_nonneg_right hq0 (norm_nonneg _))
                                hLcd
                        _ ≤ (Lc * d) * (κ.slot * Real.exp 1) :=
                              mul_le_mul_of_nonneg_left hslotExp hLcd
                        _ = (Lc * d) * κ.slot * Real.exp 1 := by ring
                    exact add_le_add hterm₁ hterm₂
                _ ≤ Karg * ε / C₀ := by
                    calc
                      _ ≤ κ.slot * (2 * (Mexp * ε / C₀)) + (Lc * (ε / C₀)) * κ.slot * Real.exp 1 := by
                        apply add_le_add
                        · exact mul_le_mul_of_nonneg_left
                            (mul_le_mul_of_nonneg_left hΔ (by norm_num)) κ.slot_pos.le
                        · calc
                            (Lc * d) * κ.slot * Real.exp 1 =
                                (Lc * d) * (κ.slot * Real.exp 1) := by ring
                            _ ≤ (Lc * (ε / C₀)) * (κ.slot * Real.exp 1) :=
                              mul_le_mul_of_nonneg_right
                                (mul_le_mul_of_nonneg_left hdecrease hLcNonneg)
                                (mul_nonneg κ.slot_pos.le (Real.exp_pos 1).le)
                            _ = (Lc * (ε / C₀)) * κ.slot * Real.exp 1 := by ring
                      _ = Karg * ε / C₀ := by dsimp [Karg]; ring
            · have hEarly : B.Early j (e ⟨FastSlot.thetaOrdinary c, trivial⟩) := not_not.mp hLate
              simp [y, y₀, FlagPresentation.pointAt, hEarly, hKargEpsNonneg]
          calc
            _ = (‖fastThetaCoeff g 1 (FastSlot.thetaOrdinary c)‖ +
                ‖fastThetaCoeff g 0 (FastSlot.thetaOrdinary c)‖) *
                ‖y.1 (e ⟨FastSlot.thetaOrdinary c, trivial⟩) -
                  y₀.1 (e ⟨FastSlot.thetaOrdinary c, trivial⟩)‖ := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hmove
              (add_nonneg (norm_nonneg _) (norm_nonneg _))
      | charge => simp [fastThetaCoeff]
      | shift => simp [fastThetaCoeff]
      | shiftNode l => simp [fastThetaCoeff]
      | shiftOrdinary => simp [fastThetaCoeff]
      | inverse => simp [fastThetaCoeff]
      | leadInverse c => simp [fastThetaCoeff]
    let dy : Fin B.count → ℝ := fun t =>
      ‖y.1 t - y₀.1 t‖
    have hCoeffSum : ∑ t, (‖numCoeff t‖ + ‖denCoeff t‖) = Stheta := by
      calc
        ∑ t, (‖numCoeff t‖ + ‖denCoeff t‖) =
            ∑ q : FastSlotIndex g,
              (‖fastThetaCoeff g 1 q.1‖ + ‖fastThetaCoeff g 0 q.1‖) := by
          simpa only [numCoeff, denCoeff] using
            (e.symm.sum_comp (fun q : FastSlotIndex g =>
              ‖fastThetaCoeff g 1 q.1‖ + ‖fastThetaCoeff g 0 q.1‖))
        _ = Stheta := by
          dsimp [Stheta]
          apply Finset.sum_congr rfl
          intro q _
          ring
    have hWeightedSum :
        ∑ t, (‖numCoeff t‖ + ‖denCoeff t‖) * dy t ≤ Karg * ε / C₀ * Stheta := by
      calc
        ∑ t, (‖numCoeff t‖ + ‖denCoeff t‖) * dy t =
            ∑ q : FastSlotIndex g,
              (‖fastThetaCoeff g 1 q.1‖ + ‖fastThetaCoeff g 0 q.1‖) * dy (e q) := by
          simpa only [numCoeff, denCoeff, Equiv.apply_symm_apply] using
            (e.symm.sum_comp (fun q : FastSlotIndex g =>
              (‖fastThetaCoeff g 1 q.1‖ + ‖fastThetaCoeff g 0 q.1‖) * dy (e q)))
        _ ≤ ∑ q : FastSlotIndex g,
              (‖fastThetaCoeff g 1 q.1‖ + ‖fastThetaCoeff g 0 q.1‖) * (Karg * ε / C₀) := by
          apply Finset.sum_le_sum
          intro q _
          calc
            _ = ‖fastThetaCoeff g 1 q.1‖ * dy (e q) +
                ‖fastThetaCoeff g 0 q.1‖ * dy (e q) := by ring
            _ ≤ _ := by simpa only [dy] using hslotWeighted q
        _ = Stheta * (Karg * ε / C₀) := by
          dsimp [Stheta]
          rw [← Finset.sum_mul]
          have hsum : (∑ q : FastSlotIndex g,
              (‖fastThetaCoeff g 1 q.1‖ + ‖fastThetaCoeff g 0 q.1‖)) = Stheta := by
            dsimp [Stheta]
            apply Finset.sum_congr rfl
            intro q _
            ring
          rw [hsum]
        _ = Karg * ε / C₀ * Stheta := by ring
    have hCoefBudget : Karg * ε / C₀ * Stheta ≤ ε / 8 := by
      calc
        Karg * ε / C₀ * Stheta = (Karg / C₀) * ε * Stheta := by ring
        _ ≤ κ.slot * ε * Stheta := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hKargC₀ hε.le) (by positivity)
        _ = ε * (κ.slot * Stheta) := by ring
        _ ≤ ε * (1 / 8) := mul_le_mul_of_nonneg_left hStheta hε.le
        _ = ε / 8 := by ring
    let Nx : ℂ := ∑ t, numCoeff t * y.1 t
    let Nx₀ : ℂ := ∑ t, numCoeff t * y₀.1 t
    let Dx : ℂ := ∑ t, denCoeff t * y.1 t
    let Dx₀ : ℂ := ∑ t, denCoeff t * y₀.1 t
    have hNxSub : Nx - Nx₀ = ∑ t, numCoeff t * (y.1 t - y₀.1 t) := by
      dsimp [Nx, Nx₀]
      calc
        _ = ∑ t, (numCoeff t * y.1 t - numCoeff t * y₀.1 t) := by
          rw [← Finset.sum_sub_distrib]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro t _
          ring
    have hDxSub : Dx - Dx₀ = ∑ t, denCoeff t * (y.1 t - y₀.1 t) := by
      dsimp [Dx, Dx₀]
      calc
        _ = ∑ t, (denCoeff t * y.1 t - denCoeff t * y₀.1 t) := by
          rw [← Finset.sum_sub_distrib]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro t _
          ring
    have hNxDiff : ‖Nx - Nx₀‖ ≤ ε / 8 := by
      rw [hNxSub]
      calc
        ‖∑ t, numCoeff t * (y.1 t - y₀.1 t)‖ ≤
            ∑ t, ‖numCoeff t * (y.1 t - y₀.1 t)‖ := norm_sum_le _ _
        _ = ∑ t, ‖numCoeff t‖ * dy t := by
          apply Finset.sum_congr rfl
          intro t _
          simp [dy, norm_mul]
        _ ≤ ∑ t, (‖numCoeff t‖ + ‖denCoeff t‖) * dy t := by
          apply Finset.sum_le_sum
          intro t _
          exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (denCoeff t)]) (norm_nonneg _)
        _ ≤ Karg * ε / C₀ * Stheta := hWeightedSum
        _ ≤ ε / 8 := hCoefBudget
    have hDxDiff : ‖Dx - Dx₀‖ ≤ ε / 8 := by
      rw [hDxSub]
      calc
        ‖∑ t, denCoeff t * (y.1 t - y₀.1 t)‖ ≤
            ∑ t, ‖denCoeff t * (y.1 t - y₀.1 t)‖ := norm_sum_le _ _
        _ = ∑ t, ‖denCoeff t‖ * dy t := by
          apply Finset.sum_congr rfl
          intro t _
          simp [dy, norm_mul]
        _ ≤ ∑ t, (‖numCoeff t‖ + ‖denCoeff t‖) * dy t := by
          apply Finset.sum_le_sum
          intro t _
          exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (numCoeff t)]) (norm_nonneg _)
        _ ≤ Karg * ε / C₀ * Stheta := hWeightedSum
        _ ≤ ε / 8 := hCoefBudget
    have hNx₀ : ‖Nx₀‖ ≤ 1 / 8 := by
      calc
        ‖∑ t, numCoeff t * y₀.1 t‖ ≤ ∑ t, ‖numCoeff t * y₀.1 t‖ := norm_sum_le _ _
        _ = ∑ t, ‖numCoeff t‖ * ‖y₀.1 t‖ := by
          apply Finset.sum_congr rfl
          intro t _
          rw [norm_mul]
        _ ≤ ∑ t, ‖numCoeff t‖ * κ.slot := by
          apply Finset.sum_le_sum
          intro t _
          exact mul_le_mul_of_nonneg_left (hslot t) (norm_nonneg _)
        _ = (∑ t, ‖numCoeff t‖) * κ.slot := by rw [← Finset.sum_mul]
        _ ≤ Stheta * κ.slot := mul_le_mul_of_nonneg_right hNumCoeffSum κ.slot_pos.le
        _ ≤ 1 / 8 := by simpa [mul_comm] using hStheta
    have hDx₀ : ‖Dx₀‖ ≤ 1 / 8 := by
      calc
        ‖∑ t, denCoeff t * y₀.1 t‖ ≤ ∑ t, ‖denCoeff t * y₀.1 t‖ := norm_sum_le _ _
        _ = ∑ t, ‖denCoeff t‖ * ‖y₀.1 t‖ := by
          apply Finset.sum_congr rfl
          intro t _
          rw [norm_mul]
        _ ≤ ∑ t, ‖denCoeff t‖ * κ.slot := by
          apply Finset.sum_le_sum
          intro t _
          exact mul_le_mul_of_nonneg_left (hslot t) (norm_nonneg _)
        _ = (∑ t, ‖denCoeff t‖) * κ.slot := by rw [← Finset.sum_mul]
        _ ≤ Stheta * κ.slot := mul_le_mul_of_nonneg_right hDenCoeffSum κ.slot_pos.le
        _ ≤ 1 / 8 := by simpa [mul_comm] using hStheta
    have hNx : ‖Nx‖ ≤ 1 / 4 := by
      have h := norm_add_le Nx₀ (Nx - Nx₀)
      have hEq : Nx₀ + (Nx - Nx₀) = Nx := by abel
      rw [hEq] at h
      nlinarith [hNxDiff, hNx₀]
    have hDx : ‖Dx‖ ≤ 1 / 4 := by
      have h := norm_add_le Dx₀ (Dx - Dx₀)
      have hEq : Dx₀ + (Dx - Dx₀) = Dx := by abel
      rw [hEq] at h
      nlinarith [hDxDiff, hDx₀]
    have hBxLower : 3 / 4 ≤ ‖(1 : ℂ) + Dx‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-Dx)
      rw [norm_one, norm_neg, sub_neg_eq_add] at h
      nlinarith [hDx]
    have hB₀Lower : 3 / 4 ≤ ‖(1 : ℂ) + Dx₀‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-Dx₀)
      rw [norm_one, norm_neg, sub_neg_eq_add] at h
      nlinarith [hDx₀]
    have hAxUpper : ‖(1 : ℂ) + Nx‖ ≤ 5 / 4 := by
      have h := norm_add_le (1 : ℂ) Nx
      rw [norm_one] at h
      nlinarith [hNx]
    have hA₀Upper : ‖(1 : ℂ) + Nx₀‖ ≤ 9 / 8 := by
      have h := norm_add_le (1 : ℂ) Nx₀
      rw [norm_one] at h
      nlinarith [hNx₀]
    have hBxNe : (1 : ℂ) + Dx ≠ 0 := by
      intro hzero
      rw [hzero, norm_zero] at hBxLower
      norm_num at hBxLower
    have hB₀Ne : (1 : ℂ) + Dx₀ ≠ 0 := by
      intro hzero
      rw [hzero, norm_zero] at hB₀Lower
      norm_num at hB₀Lower
    have hTdiff :
        ‖((1 : ℂ) + Nx) / ((1 : ℂ) + Dx) - ((1 : ℂ) + Nx₀) / ((1 : ℂ) + Dx₀)‖ ≤ ε := by
      have hdecomp :
          ((1 : ℂ) + Nx) / ((1 : ℂ) + Dx) - ((1 : ℂ) + Nx₀) / ((1 : ℂ) + Dx₀) =
            (Nx - Nx₀) / ((1 : ℂ) + Dx) +
              (((1 : ℂ) + Nx₀) / ((1 : ℂ) + Dx₀)) * (Dx₀ - Dx) / ((1 : ℂ) + Dx) := by
        field_simp [hBxNe, hB₀Ne]
        <;> ring
      rw [hdecomp]
      have hInvBx : 1 / ‖(1 : ℂ) + Dx‖ ≤ 4 / 3 := by
        have hpos : 0 < ‖(1 : ℂ) + Dx‖ := lt_of_lt_of_le (by norm_num) hBxLower
        rw [div_le_iff₀ hpos]
        nlinarith [hBxLower]
      have hInvBx' : (‖(1 : ℂ) + Dx‖)⁻¹ ≤ 4 / 3 := by
        simpa [div_eq_mul_inv] using hInvBx
      have hRatio₀ : ‖((1 : ℂ) + Nx₀) / ((1 : ℂ) + Dx₀)‖ ≤ 3 / 2 := by
        rw [norm_div]
        apply (div_le_iff₀ (by linarith [hB₀Lower])).2
        calc
          ‖(1 : ℂ) + Nx₀‖ ≤ 9 / 8 := hA₀Upper
          _ ≤ 3 / 2 * ‖(1 : ℂ) + Dx₀‖ := by nlinarith [hB₀Lower]
      have hDenPos : 0 < ‖(1 : ℂ) + Dx‖ := lt_of_lt_of_le (by norm_num) hBxLower
      have hInvNonneg : 0 ≤ 1 / ‖(1 : ℂ) + Dx‖ := div_nonneg (by norm_num) hDenPos.le
      have hInvNonneg' : 0 ≤ (‖(1 : ℂ) + Dx‖)⁻¹ := inv_nonneg.mpr hDenPos.le
      have hRatioDiff : ‖Dx₀ - Dx‖ ≤ ε / 8 := by
        have hrev : Dx₀ - Dx = -(Dx - Dx₀) := by ring
        rw [hrev, norm_neg]
        exact hDxDiff
      calc
        ‖(Nx - Nx₀) / ((1 : ℂ) + Dx) +
            (((1 : ℂ) + Nx₀) / ((1 : ℂ) + Dx₀)) * (Dx₀ - Dx) / ((1 : ℂ) + Dx)‖ ≤
            ‖(Nx - Nx₀) / ((1 : ℂ) + Dx)‖ +
              ‖(((1 : ℂ) + Nx₀) / ((1 : ℂ) + Dx₀)) * (Dx₀ - Dx) / ((1 : ℂ) + Dx)‖ := norm_add_le _ _
        _ = ‖Nx - Nx₀‖ / ‖(1 : ℂ) + Dx‖ +
              ‖((1 : ℂ) + Nx₀) / ((1 : ℂ) + Dx₀)‖ * ‖Dx₀ - Dx‖ / ‖(1 : ℂ) + Dx‖ := by
            rw [norm_div, norm_div, norm_mul, norm_div]
        _ ≤ (ε / 8) * (4 / 3) + (3 / 2) * (ε / 8) * (4 / 3) := by
            apply add_le_add
            · rw [div_eq_mul_inv]
              exact mul_le_mul hNxDiff hInvBx' hInvNonneg' (by positivity)
            · rw [div_eq_mul_inv]
              have hbase :
                  ‖((1 : ℂ) + Nx₀) / ((1 : ℂ) + Dx₀)‖ * ‖Dx₀ - Dx‖ ≤
                    (3 / 2) * (ε / 8) := by
                exact mul_le_mul hRatio₀ hRatioDiff (norm_nonneg _) (by norm_num)
              exact mul_le_mul hbase hInvBx' hInvNonneg' (by positivity)
        _ ≤ ε := by norm_num; nlinarith [hε.le]
    have hLateInv : ¬ B.Early j Q.inverseSlot := fastRatioMotion_inverse_late g ν hν j hj
    have hInvPtX : y.1 Q.inverseSlot = B.argument Q.inverseSlot x := by
      simp [y, FlagPresentation.pointAt, hLateInv]
    have hInvPt₀ : y₀.1 Q.inverseSlot = B.argument Q.inverseSlot x₀ := by
      simp [y₀, FlagPresentation.pointAt, hLateInv]
    have hProdX : B.argument Q.inverseSlot x * flagScales E x g.ratioNode = 1 := by
      simpa [B, Q, Y, E] using fastRatioMotion_inverse_product g ν hν x
    have hProd₀ : B.argument Q.inverseSlot x₀ * flagScales E x₀ g.ratioNode = 1 := by
      simpa [B, Q, Y, E] using fastRatioMotion_inverse_product g ν hν x₀
    have hInvProdX : y.1 Q.inverseSlot * flagScales E x g.ratioNode = 1 := by
      rw [hInvPtX]
      exact hProdX
    have hInvProd₀ : y₀.1 Q.inverseSlot * flagScales E x₀ g.ratioNode = 1 := by
      rw [hInvPt₀]
      exact hProd₀
    have hZneX : flagScales E x g.ratioNode ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hInvProdX
      norm_num at hInvProdX
    have hZne₀ : flagScales E x₀ g.ratioNode ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hInvProd₀
      norm_num at hInvProd₀
    have hInvEqX : y.1 Q.inverseSlot = (flagScales E x g.ratioNode)⁻¹ := by
      calc
        y.1 Q.inverseSlot = y.1 Q.inverseSlot * 1 := by simp
        _ = y.1 Q.inverseSlot * (flagScales E x g.ratioNode * (flagScales E x g.ratioNode)⁻¹) := by
          rw [mul_inv_cancel₀ hZneX, mul_one]
        _ = (y.1 Q.inverseSlot * flagScales E x g.ratioNode) *
            (flagScales E x g.ratioNode)⁻¹ := by ring
        _ = (flagScales E x g.ratioNode)⁻¹ := by rw [hInvProdX]; simp
    have hInvEq₀ : y₀.1 Q.inverseSlot = (flagScales E x₀ g.ratioNode)⁻¹ := by
      calc
        y₀.1 Q.inverseSlot = y₀.1 Q.inverseSlot * 1 := by simp
        _ = y₀.1 Q.inverseSlot * (flagScales E x₀ g.ratioNode * (flagScales E x₀ g.ratioNode)⁻¹) := by
          rw [mul_inv_cancel₀ hZne₀, mul_one]
        _ = (y₀.1 Q.inverseSlot * flagScales E x₀ g.ratioNode) *
            (flagScales E x₀ g.ratioNode)⁻¹ := by ring
        _ = (flagScales E x₀ g.ratioNode)⁻¹ := by rw [hInvProd₀]; simp
    have hNxDef :
        ∑ t, fastThetaCoeff g 1 (e.symm t).1 * y.1 t = Nx := by
      rfl
    have hDxDef :
        ∑ t, fastThetaCoeff g 0 (e.symm t).1 * y.1 t = Dx := by
      rfl
    have hNx₀Def :
        ∑ t, fastThetaCoeff g 1 (e.symm t).1 * y₀.1 t = Nx₀ := by
      rfl
    have hDx₀Def :
        ∑ t, fastThetaCoeff g 0 (e.symm t).1 * y₀.1 t = Dx₀ := by
      rfl
    have hvalueX : Q.value y =
        g.ratioUnit E w * flagScales E x g.ratioNode *
          ((1 + Nx) / (1 + Dx)) := by
      change g.ratioUnit E y.2 *
          (1 + ∑ t, fastThetaCoeff g 1 (e.symm t).1 * y.1 t) /
          (y.1 Q.inverseSlot *
            (1 + ∑ t, fastThetaCoeff g 0 (e.symm t).1 * y.1 t)) = _
      rw [show y.2 = w by rfl, hInvEqX, hNxDef, hDxDef]
      field_simp [hZneX, hBxNe]
      <;> ring
    have hvalue₀ : Q.value y₀ =
        g.ratioUnit E w₀ * flagScales E x₀ g.ratioNode *
          ((1 + Nx₀) / (1 + Dx₀)) := by
      change g.ratioUnit E y₀.2 *
          (1 + ∑ t, fastThetaCoeff g 1 (e.symm t).1 * y₀.1 t) /
          (y₀.1 Q.inverseSlot *
            (1 + ∑ t, fastThetaCoeff g 0 (e.symm t).1 * y₀.1 t)) = _
      rw [show y₀.2 = w₀ by rfl, hInvEq₀, hNx₀Def, hDx₀Def]
      field_simp [hZne₀, hB₀Ne]
      <;> ring
    have hUnitX : ‖g.ratioUnit E w‖ ≤ U := (hunit w hwBall).1
    have hUnit₀ : ‖g.ratioUnit E w₀‖ ≤ U := (hunit w₀ hw₀Ball).1
    have hUnitDiff : ‖g.ratioUnit E w - g.ratioUnit E w₀‖ ≤ Lunit * d := by
      calc
        ‖g.ratioUnit E w - g.ratioUnit E w₀‖ ≤ Lunit * ‖w - w₀‖ := (hunit w hwBall).2 w₀ hw₀Ball
        _ ≤ Lunit * d := mul_le_mul_of_nonneg_left hwDiff hLunit
    have hZ₀bound : ‖flagScales E x₀ g.ratioNode‖ ≤ W := hscales g.ratioNode hj
    have hZdiff : ‖flagScales E x g.ratioNode - flagScales E x₀ g.ratioNode‖ ≤ η := by
      apply hScaleMotion
      exact Fin.le_iff_val_le_val.mpr hj
    have hZxBound : ‖flagScales E x g.ratioNode‖ ≤ 2 * W := by
      calc
        ‖flagScales E x g.ratioNode‖ ≤
            ‖flagScales E x₀ g.ratioNode‖ +
              ‖flagScales E x g.ratioNode - flagScales E x₀ g.ratioNode‖ := by
                have h := norm_add_le (flagScales E x₀ g.ratioNode)
                  (flagScales E x g.ratioNode - flagScales E x₀ g.ratioNode)
                have heq : flagScales E x₀ g.ratioNode +
                    (flagScales E x g.ratioNode - flagScales E x₀ g.ratioNode) =
                      flagScales E x g.ratioNode := by abel
                rw [heq] at h
                exact h
        _ ≤ W + 1 := add_le_add hZ₀bound (le_trans hZdiff (le_trans hEtaLeEps hεle))
        _ ≤ 2 * W := by nlinarith [hW]
    have hTbound : ‖((1 : ℂ) + Nx) / ((1 : ℂ) + Dx)‖ ≤ 2 := by
      rw [norm_div]
      apply (div_le_iff₀ (by linarith [hBxLower])).2
      calc
        ‖(1 : ℂ) + Nx‖ ≤ 5 / 4 := hAxUpper
        _ ≤ 2 * ‖(1 : ℂ) + Dx‖ := by nlinarith [hBxLower]
    have hfinal :
        ‖Q.value y - Q.value y₀‖ ≤ ε * κ₂ * W := by
      have hdecomp :
          (g.ratioUnit E w * flagScales E x g.ratioNode) *
              ((1 + Nx) / (1 + Dx)) -
            (g.ratioUnit E w₀ * flagScales E x₀ g.ratioNode) *
              ((1 + Nx₀) / (1 + Dx₀)) =
          ((g.ratioUnit E w - g.ratioUnit E w₀) * flagScales E x g.ratioNode) *
              ((1 + Nx) / (1 + Dx)) +
            (g.ratioUnit E w₀ *
                (flagScales E x g.ratioNode - flagScales E x₀ g.ratioNode)) *
              ((1 + Nx) / (1 + Dx)) +
            (g.ratioUnit E w₀ * flagScales E x₀ g.ratioNode) *
              (((1 + Nx) / (1 + Dx)) - ((1 + Nx₀) / (1 + Dx₀)) ) := by ring
      have hterm1 :
          ‖((g.ratioUnit E w - g.ratioUnit E w₀) * flagScales E x g.ratioNode) *
              ((1 + Nx) / (1 + Dx))‖ ≤ (Lunit * ε) * (2 * W) * 2 := by
        rw [norm_mul, norm_mul]
        calc
          ‖g.ratioUnit E w - g.ratioUnit E w₀‖ * ‖flagScales E x g.ratioNode‖ *
              ‖(1 + Nx) / (1 + Dx)‖ ≤ (Lunit * d) * (2 * W) * 2 := by
                gcongr
          _ ≤ (Lunit * ε) * (2 * W) * 2 := by gcongr
      have hterm2 :
          ‖(g.ratioUnit E w₀ *
              (flagScales E x g.ratioNode - flagScales E x₀ g.ratioNode)) *
              ((1 + Nx) / (1 + Dx))‖ ≤ U * ε * 2 := by
        rw [norm_mul, norm_mul]
        calc
          ‖g.ratioUnit E w₀‖ * ‖flagScales E x g.ratioNode - flagScales E x₀ g.ratioNode‖ *
              ‖(1 + Nx) / (1 + Dx)‖ ≤ U * η * 2 := by
                gcongr
          _ ≤ U * ε * 2 := by gcongr
      have hterm3 :
          ‖(g.ratioUnit E w₀ * flagScales E x₀ g.ratioNode) *
              (((1 + Nx) / (1 + Dx)) - ((1 + Nx₀) / (1 + Dx₀)))‖ ≤
            U * W * ε := by
        rw [norm_mul, norm_mul]
        have hunitScale : ‖g.ratioUnit E w₀‖ * ‖flagScales E x₀ g.ratioNode‖ ≤ U * W :=
          mul_le_mul hUnit₀ hZ₀bound (norm_nonneg _) (le_trans (by norm_num) hU)
        exact mul_le_mul hunitScale hTdiff (norm_nonneg _)
          (mul_nonneg (by linarith [hU]) (by linarith [hW]))
      calc
        ‖Q.value y - Q.value y₀‖ =
            ‖((g.ratioUnit E w - g.ratioUnit E w₀) * flagScales E x g.ratioNode) *
                ((1 + Nx) / (1 + Dx)) +
              (g.ratioUnit E w₀ *
                (flagScales E x g.ratioNode - flagScales E x₀ g.ratioNode)) *
                ((1 + Nx) / (1 + Dx)) +
              (g.ratioUnit E w₀ * flagScales E x₀ g.ratioNode) *
                (((1 + Nx) / (1 + Dx)) - ((1 + Nx₀) / (1 + Dx₀)))‖ := by
                  rw [hvalueX, hvalue₀, hdecomp]
        _ ≤
            ‖((g.ratioUnit E w - g.ratioUnit E w₀) * flagScales E x g.ratioNode) *
                ((1 + Nx) / (1 + Dx))‖ +
            ‖(g.ratioUnit E w₀ *
                (flagScales E x g.ratioNode - flagScales E x₀ g.ratioNode)) *
                ((1 + Nx) / (1 + Dx))‖ +
            ‖(g.ratioUnit E w₀ * flagScales E x₀ g.ratioNode) *
                (((1 + Nx) / (1 + Dx)) - ((1 + Nx₀) / (1 + Dx₀)))‖ := by
                  calc
                    _ ≤ ‖((g.ratioUnit E w - g.ratioUnit E w₀) * flagScales E x g.ratioNode) *
                        ((1 + Nx) / (1 + Dx)) +
                        (g.ratioUnit E w₀ *
                          (flagScales E x g.ratioNode - flagScales E x₀ g.ratioNode)) *
                          ((1 + Nx) / (1 + Dx))‖ +
                        ‖(g.ratioUnit E w₀ * flagScales E x₀ g.ratioNode) *
                            (((1 + Nx) / (1 + Dx)) - ((1 + Nx₀) / (1 + Dx₀)))‖ := norm_add_le _ _
                    _ ≤ _ := by
                      have hAB :
                          ‖((g.ratioUnit E w - g.ratioUnit E w₀) * flagScales E x g.ratioNode) *
                              ((1 + Nx) / (1 + Dx)) +
                            (g.ratioUnit E w₀ *
                              (flagScales E x g.ratioNode - flagScales E x₀ g.ratioNode)) *
                              ((1 + Nx) / (1 + Dx))‖ ≤
                            ‖((g.ratioUnit E w - g.ratioUnit E w₀) * flagScales E x g.ratioNode) *
                                ((1 + Nx) / (1 + Dx))‖ +
                              ‖(g.ratioUnit E w₀ *
                                (flagScales E x g.ratioNode - flagScales E x₀ g.ratioNode)) *
                                ((1 + Nx) / (1 + Dx))‖ := norm_add_le _ _
                      linarith [hAB]
        _ ≤ (Lunit * ε) * (2 * W) * 2 + U * ε * 2 + U * W * ε := by
              exact add_le_add (add_le_add hterm1 hterm2) hterm3
        _ ≤ ε * κ₂ * W := by
              dsimp [κ₂]
              have hsecond : U * ε * 2 ≤ U * ε * 2 * W := by
                calc
                  U * ε * 2 = (U * ε * 2) * 1 := by ring
                  _ ≤ (U * ε * 2) * W := mul_le_mul_of_nonneg_left hW (by positivity)
                  _ = U * ε * 2 * W := by ring
              have hLhs : (Lunit * ε) * (2 * W) * 2 + U * ε * 2 + U * W * ε ≤
                  ε * W * (4 * Lunit + 3 * U) := by
                calc
                  _ ≤ (Lunit * ε) * (2 * W) * 2 + U * ε * 2 * W + U * W * ε :=
                    add_le_add (add_le_add (le_refl _) hsecond) (le_refl _)
                  _ = ε * W * (4 * Lunit + 3 * U) := by ring
              have hcoef : 4 * Lunit + 3 * U ≤ 4 * (Lunit + U) + 4 := by nlinarith [hU]
              have hp : 0 ≤ ε * W := mul_nonneg hε.le (by linarith [hW])
              calc
                _ ≤ ε * W * (4 * Lunit + 3 * U) := hLhs
                _ ≤ ε * (4 * (Lunit + U) + 4) * W := by
                  have hgap : 0 ≤ ε * W * ((4 * (Lunit + U) + 4) - (4 * Lunit + 3 * U)) :=
                    mul_nonneg hp (sub_nonneg.mpr hcoef)
                  nlinarith [hgap]
    simpa [c₂, Real.exp_zero, mul_assoc, mul_left_comm, mul_comm] using hfinal

end Hilbert16.MixedLayers
