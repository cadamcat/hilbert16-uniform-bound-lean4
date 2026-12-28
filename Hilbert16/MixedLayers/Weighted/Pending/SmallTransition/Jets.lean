import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallCentralPassage.Expansion
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastJetCauchy
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ChargeLattice
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ShiftedDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-!
# The word jets of the leading small-slope transition
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem analyticOnNhd_mixedOutputJet_on
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))} (hU : IsOpen U)
    (f : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (word : List (Fin a)) :
    AnalyticOnNhd ℂ (mixedOutputJet C f word) U := by
  induction word with
  | nil => exact hf
  | cons j rest ih =>
      have hrest : AnalyticOnNhd ℂ (mixedOutputJet C f rest) U := ih
      have hderiv := hrest.fderiv_of_isOpen hU
      let e := mixedDirection (C.layout (Pi.single j 1))
      have happly := (ContinuousLinearMap.apply ℂ ℂ e).comp_analyticOnNhd hderiv
      have heq : (ContinuousLinearMap.apply ℂ ℂ e) ∘ (fderiv ℂ (mixedOutputJet C f rest)) =
          (fun x => fderiv ℂ (mixedOutputJet C f rest) x e) := rfl
      rw [heq] at happly
      simpa [mixedOutputJet, e] using happly

private theorem analyticOnNhd_finset_sum_on
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))}
    (f : ι → ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    (hf : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) U) :
    AnalyticOnNhd ℂ (fun x => ∑ i ∈ s, f i x) U := by
  classical
  have hsumEq : (∑ i ∈ s, f i) = (fun x => ∑ i ∈ s, f i x) := Finset.sum_fn s f
  rw [← hsumEq]
  exact Finset.analyticOnNhd_sum s hf

private theorem mixedOutputJet_translate
    (G : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    (q : (ℂ × ℂ) × MixedCoefficientPoint S) (word : List (Fin a))
    (v : (ℂ × ℂ) × MixedCoefficientPoint S) :
    mixedOutputJet C (fun w => G (q + w)) word v = mixedOutputJet C G word (q + v) := by
  revert v
  induction word with
  | nil => intro v; rfl
  | cons j rest ih =>
      intro v
      let e := mixedDirection (C.layout (Pi.single j 1))
      change fderiv ℂ (mixedOutputJet C (fun w => G (q + w)) rest) v e =
        fderiv ℂ (mixedOutputJet C G rest) (q + v) e
      have hfun : mixedOutputJet C (fun z => G (q + z)) rest =
          (fun w => mixedOutputJet C G rest (q + w)) := by
        funext w
        exact ih w
      rw [hfun, fderiv_comp_add_left q]

private theorem mixedOutputJet_sub_on
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))} (hU : IsOpen U)
    (f g : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (word : List (Fin a)) :
    ∀ x ∈ U, mixedOutputJet C (fun y => f y - g y) word x =
      mixedOutputJet C f word x - mixedOutputJet C g word x := by
  induction word with
  | nil => intro x hx; rfl
  | cons j rest ih =>
      have hF : AnalyticOnNhd ℂ (mixedOutputJet C (fun y => f y - g y) rest) U :=
        analyticOnNhd_mixedOutputJet_on hU _ (hf.sub hg) rest
      have hG : AnalyticOnNhd ℂ (mixedOutputJet C f rest) U :=
        analyticOnNhd_mixedOutputJet_on hU f hf rest
      have hH : AnalyticOnNhd ℂ (mixedOutputJet C g rest) U :=
        analyticOnNhd_mixedOutputJet_on hU g hg rest
      intro x hx
      let F := mixedOutputJet C (fun y => f y - g y) rest
      let G := mixedOutputJet C f rest
      let H := mixedOutputJet C g rest
      have hnear : F =ᶠ[nhds x] (fun y => G y - H y) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih y hy
      have hright : HasFDerivAt (fun y => G y - H y)
          (fderiv ℂ G x - fderiv ℂ H x) x :=
        ((hG x hx).differentiableAt.hasFDerivAt).sub (hH x hx).differentiableAt.hasFDerivAt
      have hleft := hright.congr_of_eventuallyEq hnear
      have hderiv : fderiv ℂ F x = fderiv ℂ G x - fderiv ℂ H x := hleft.fderiv
      let e := mixedDirection (C.layout (Pi.single j 1))
      change fderiv ℂ F x e = fderiv ℂ G x e - fderiv ℂ H x e
      rw [hderiv]
      simp

private theorem mixedOutputJet_finset_sum_on
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))} (hU : IsOpen U)
    (f : ι → ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    (hf : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) U)
    (word : List (Fin a)) :
    ∀ x ∈ U, mixedOutputJet C (fun y => ∑ i ∈ s, f i y) word x =
      ∑ i ∈ s, mixedOutputJet C (f i) word x := by
  classical
  induction word with
  | nil => intro x hx; rfl
  | cons j rest ih =>
      let F := fun y => ∑ i ∈ s, f i y
      let G := fun y => ∑ i ∈ s, mixedOutputJet C (f i) rest y
      have hF : AnalyticOnNhd ℂ F U := analyticOnNhd_finset_sum_on s f hf
      have hG : AnalyticOnNhd ℂ G U := by
        apply analyticOnNhd_finset_sum_on s (fun i y => mixedOutputJet C (f i) rest y)
        intro i hi
        exact analyticOnNhd_mixedOutputJet_on hU (f i) (hf i hi) rest
      have hleft : AnalyticOnNhd ℂ (mixedOutputJet C F rest) U :=
        analyticOnNhd_mixedOutputJet_on hU F hF rest
      intro x hx
      have hnear : (mixedOutputJet C F rest) =ᶠ[nhds x] G := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih y hy
      have hright : HasFDerivAt G
          (∑ i ∈ s, fderiv ℂ (mixedOutputJet C (f i) rest) x) x := by
        change HasFDerivAt (fun y => ∑ i ∈ s, mixedOutputJet C (f i) rest y)
          (∑ i ∈ s, fderiv ℂ (mixedOutputJet C (f i) rest) x) x
        apply HasFDerivAt.fun_sum
        intro i hi
        exact (analyticOnNhd_mixedOutputJet_on hU (f i) (hf i hi) rest x hx).differentiableAt.hasFDerivAt
      have hleft' := hright.congr_of_eventuallyEq hnear
      have hderiv : fderiv ℂ (mixedOutputJet C F rest) x =
          ∑ i ∈ s, fderiv ℂ (mixedOutputJet C (f i) rest) x := hleft'.fderiv
      let e := mixedDirection (C.layout (Pi.single j 1))
      change fderiv ℂ (mixedOutputJet C F rest) x e =
        ∑ i ∈ s, fderiv ℂ (mixedOutputJet C (f i) rest) x e
      rw [hderiv]
      simp

/-- Every charge of the small-damping presentations is a nonnegative integer multiple of `1 / q`, where `q` is the
rate denominator. Source: `08-mixed.tex:349–358,529–531,536–553`. -/
private theorem smallShifted_chargeSet_natDiv {G : MixedTreeCoefficients S} (I : MixedSmallInputs G) {ν : ℝ}
    (hν : ν ∈ smallChargeSet S) : ∃ k : ℕ, ν = (k : ℝ) / (mixedRateDenominator S : ℝ) := by
  by_cases hzero : ν = 0
  · exact ⟨0, by simp [hzero]⟩
  · have htree : ν ∈ mixedTreeChargeSet S 0 := by
      simpa [smallChargeSet, hzero] using hν
    rcases htree with ⟨T, hT⟩
    rcases Finset.mem_image.mp hT with ⟨j, -, hEq⟩
    have hnonneg : 0 ≤ ν := by
      have hmain := I.costs.main_nonnegative T j
      rw [hEq] at hmain
      exact hmain
    obtain ⟨z, hz⟩ := (I.costs.lattice T j).1
    have hq : (0 : ℝ) < (mixedRateDenominator S : ℝ) := by
      exact_mod_cast I.costs.denominator_positive
    have hνeq : ν = (z : ℝ) / (mixedRateDenominator S : ℝ) := by
      rw [← hEq]
      simp [mixedMainCost, hz]
    have hz0 : (0 : ℝ) ≤ (z : ℝ) := by
      have h := mul_nonneg hnonneg hq.le
      rwa [hνeq, div_mul_cancel₀ _ hq.ne'] at h
    have hzpos : 0 ≤ z := by exact_mod_cast hz0
    refine ⟨z.toNat, ?_⟩
    rw [hνeq]
    congr 1
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hzpos]

private theorem smallShifted_chargeSet_nonneg {G : MixedTreeCoefficients S} (I : MixedSmallInputs G) {ν : ℝ}
    (hν : ν ∈ smallChargeSet S) : 0 ≤ ν := by
  obtain ⟨k, hk⟩ := smallShifted_chargeSet_natDiv I hν
  rw [hk]
  positivity

private theorem finite_smallShifted_chargeTruncation {G : MixedTreeCoefficients S} (I : MixedSmallInputs G)
    (N : ℝ) : {ν : ℝ | ν ∈ smallChargeSet S ∧ ν < N}.Finite := by
  have hq : (0 : ℝ) < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast I.costs.denominator_positive
  apply ((Finset.range ⌈(mixedRateDenominator S : ℝ) * N⌉₊).finite_toSet.image
    (fun k : ℕ => (k : ℝ) / (mixedRateDenominator S : ℝ))).subset
  rintro ν ⟨hνc, hνN⟩
  obtain ⟨k, hk⟩ := smallShifted_chargeSet_natDiv I hνc
  refine ⟨k, ?_, hk.symm⟩
  rw [Finset.mem_coe, Finset.mem_range]
  apply Nat.lt_ceil.mpr
  rw [hk, div_lt_iff₀ hq] at hνN
  linarith

/-- The transition at shifted points gives the transition of every word jet. Source: `08-mixed.tex:1130–1135`. -/
theorem smallTransitionBalls_of_shifted {G : MixedTreeCoefficients S} (P : MixedSmallPassage G)
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) (N ε K₁ ρ : ℝ) (hρ : 0 < ρ)
    (hT : SmallShiftedTransitionBalls P g I κ N ε K₁ ρ) :
    ∃ K₂ : ℝ, SmallTransitionBalls P g I κ word N ε K₂ := by
  classical
  obtain ⟨K₀, -, hjetBound⟩ := norm_mixedOutputJet_le C word
  let K₂ := K₀ * max K₁ 0 / ρ ^ word.length
  rcases hT with ⟨C₀, ε₀, hC₀, hε₀, hmain⟩
  refine ⟨K₂, ?_⟩
  refine ⟨C₀, ε₀, hC₀, hε₀, ?_⟩
  intro W hW M pw εm
  obtain ⟨H, hHcomp, hballs⟩ := hmain W hW M pw εm
  refine ⟨H, hHcomp, ?_⟩
  intro T hordinary hrooms hconstant hbuffer hpoly herror sign z hz hready p Wb hWb hbin hscales x hx
  obtain ⟨hxbase, hshift⟩ :=
    hballs T hordinary hrooms hconstant hbuffer hpoly herror sign z hz hready p Wb hWb hbin hscales x hx
  have hxbaseWord : x ∈ smallExpansionBase P g I κ word N p := by
    unfold smallExpansionBase at hxbase ⊢
    rcases hxbase with ⟨hcentral, hrest⟩
    rcases hrest with ⟨hbin', hcharges⟩
    refine ⟨hcentral, hbin', ?_⟩
    intro ν hν hνcharge hνlt
    have hsource := hcharges ν hν hνcharge hνlt
    let B := smallBasePres g (fastChartData A) ν hν
    let R := smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p
    let hR := smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p
    let f₀ := smallValue g (fastChartData A) [] κ.cutoff κ.gevrey ν false p
    let hf₀ := AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ [] ν false p)
      (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false p)
    let fw := smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p
    let hfw := AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν false p)
      (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false p)
    have hdomain : (B.withRoomValue R hR f₀ hf₀).extractDomain 0 =
        (B.withRoomValue R hR fw hfw).extractDomain 0 := by
      ext y
      simp [FlagPresentation.extractDomain, FlagPresentation.withRoomValue,
        FlagPresentation.pointAt, FlagPresentation.argument, FlagPresentation.Early]
      intro hy
      rfl
    rw [← hdomain]
    exact hsource
  let V := ((ℂ × ℂ) × MixedCoefficientPoint S)
  let U : Set V := Metric.ball (0 : V) ρ
  let q : V := (fastChartData A).point x
  let charges : Set ℝ := {ν : ℝ | ν ∈ smallChargeSet S ∧ ν < N}
  have hcharges : charges.Finite := finite_smallShifted_chargeTruncation I N
  let chargesFin : Finset ℝ := hcharges.toFinset
  let term : ℝ → V → ℂ := fun ν v =>
    if hν : 0 ≤ ν then
      smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν false p
        ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x) v
    else 0
  have hU : IsOpen U := by
    dsimp [U]
    exact Metric.isOpen_ball
  have hzeroU : (0 : V) ∈ U := by
    simpa [U, Metric.mem_ball] using hρ
  have hvnorm {v : V} (hv : v ∈ U) : ‖v‖ < ρ := by
    simpa [U, Metric.mem_ball] using hv
  have hshiftSum : ∀ v : V,
      (∑ᶠ (ν : ℝ) (_ : ν ∈ charges), term ν v) = ∑ ν ∈ chargesFin, term ν v := by
    intro v
    change (∑ᶠ (ν : ℝ) (_ : ν ∈ charges), term ν v) = _
    rw [finsum_mem_eq_finite_toFinset_sum _ hcharges]
  have hpassMapAnal : AnalyticOnNhd ℂ (fun v : V => q + v) U := by
    intro v hv
    exact analyticAt_const.add analyticAt_id
  have hpassMapsTo : MapsTo (fun v : V => q + v) U
      (mixedSmallClocks S (P.threshold / 2) (P.offset / 2) 17 ×ˢ mixedSmallOuterBox G) := by
    intro v hv
    exact (hshift v (hvnorm hv)).1
  have hpassAnal : AnalyticOnNhd ℂ (fun v : V => Function.uncurry (mixedSmallTreeOutput G) (q + v)) U :=
    P.analytic.comp hpassMapAnal hpassMapsTo
  have htermAnal : ∀ ν ∈ chargesFin, AnalyticOnNhd ℂ (term ν) U := by
    intro ν hνFin
    have hνcharges := hcharges.mem_toFinset.mp hνFin
    have hνcharge : ν ∈ smallChargeSet S := hνcharges.1
    have hνlt : ν < N := hνcharges.2
    have hνpos : 0 ≤ ν := smallShifted_chargeSet_nonneg I hνcharge
    let y := (smallBasePres g (fastChartData A) ν hνpos).pointAt 0 x
    have hjoint := smallBaseValueAt_analyticOnNhd_joint G g I κ (fastChartData A) ν false p
    have hmem : ∀ v ∈ U, ((smallSlotShift g ν v.1 y.1, y.2),
        fastCoefficientPoint (fastChartData A) y.2 + v.2) ∈
          smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p := by
      intro v hv
      exact (hshift v (hvnorm hv)).2.1 ν hνpos hνcharge hνlt
    have hordAt : ∀ v ∈ U, y.2 ∈ (fastChartData A).ordinaryDomain := by
      intro v hv
      exact (hmem v hv).1
    have hvalueAnal : AnalyticOnNhd ℂ
        (fun v : V => smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν false p y v) U := by
      intro v hv
      have hA : AnalyticAt ℂ (fun v' : V => ((smallSlotShift g ν v'.1 y.1, y.2),
          fastCoefficientPoint (fastChartData A) y.2 + v'.2)) v :=
        (smallValue_shiftPoint_analyticAt g (fastChartData A) ν (q := (y, v)) (hordAt v hv)).comp
          (analyticAt_const.prod analyticAt_id)
      exact AnalyticAt.comp (f := fun v' : V => ((smallSlotShift g ν v'.1 y.1, y.2),
          fastCoefficientPoint (fastChartData A) y.2 + v'.2)) (hjoint _ (hmem v hv)) hA
    simpa [term, hνpos, y] using hvalueAnal
  have hsumAnal : AnalyticOnNhd ℂ (fun v : V => ∑ ν ∈ chargesFin, term ν v) U :=
    analyticOnNhd_finset_sum_on chargesFin term htermAnal
  let exponent : ℝ := -((N - ε) * g.leadingCoeff 0 * (flagScales (fastExtension D) x (g.leadingNode 0)).re)
  let E : ℝ := Real.exp exponent
  have hFAnal : AnalyticOnNhd ℂ (fun v : V => Function.uncurry (mixedSmallTreeOutput G) (q + v) -
      ∑ ν ∈ chargesFin, term ν v) U :=
    hpassAnal.sub hsumAnal
  have hFbound : ∀ v ∈ U, ‖Function.uncurry (mixedSmallTreeOutput G) (q + v) -
      ∑ ν ∈ chargesFin, term ν v‖ ≤ max K₁ 0 * E := by
    intro v hv
    have hdata := hshift v (hvnorm hv)
    calc
      _ = ‖Function.uncurry (mixedSmallTreeOutput G) (q + v) -
          (∑ᶠ (ν : ℝ) (_ : ν ∈ charges), term ν v)‖ := by
        rw [hshiftSum v]
      _ ≤ K₁ * E := by
        simpa [q, E, exponent, term, charges] using hdata.2.2
      _ ≤ max K₁ 0 * E :=
        mul_le_mul_of_nonneg_right (le_max_left K₁ 0) (Real.exp_pos exponent).le
  have htrans : mixedOutputJet C (fun v : V => Function.uncurry (mixedSmallTreeOutput G) (q + v)) word 0 =
      smallCentralValue G A word x := by
    simpa [smallCentralValue, q] using
      mixedOutputJet_translate (C := C) (Function.uncurry (mixedSmallTreeOutput G)) q word (0 : V)
  have hsumJet := mixedOutputJet_finset_sum_on (C := C) chargesFin hU term htermAnal word 0 hzeroU
  have hexpansion : smallExpansionSum g I κ word N p x =
      ∑ ν ∈ chargesFin, mixedOutputJet C (term ν) word 0 := by
    unfold smallExpansionSum
    rw [finsum_mem_eq_finite_toFinset_sum _ hcharges]
    apply Finset.sum_congr rfl
    intro ν hνFin
    have hνcharges := hcharges.mem_toFinset.mp hνFin
    have hνcharge : ν ∈ smallChargeSet S := hνcharges.1
    have hνpos : 0 ≤ ν := smallShifted_chargeSet_nonneg I hνcharge
    simp [term, hνpos, smallValue, FlagPresentation.chargePart, FlagPresentation.withRoomValue]
    rfl
  have hjet : mixedOutputJet C (fun v : V => Function.uncurry (mixedSmallTreeOutput G) (q + v) -
      ∑ ν ∈ chargesFin, term ν v) word 0 =
      smallCentralValue G A word x - smallExpansionSum g I κ word N p x := by
    have hsub := mixedOutputJet_sub_on (C := C) hU (fun v : V => Function.uncurry (mixedSmallTreeOutput G) (q + v))
      (fun v : V => ∑ ν ∈ chargesFin, term ν v) hpassAnal hsumAnal word 0 hzeroU
    calc
      _ = mixedOutputJet C (fun v : V => Function.uncurry (mixedSmallTreeOutput G) (q + v)) word 0 -
            mixedOutputJet C (fun v : V => ∑ ν ∈ chargesFin, term ν v) word 0 := hsub
      _ = smallCentralValue G A word x - ∑ ν ∈ chargesFin, mixedOutputJet C (term ν) word 0 := by
              rw [htrans, hsumJet]
      _ = smallCentralValue G A word x - smallExpansionSum g I κ word N p x := by
              rw [hexpansion]
  have hjetEstimate := hjetBound (fun v : V => Function.uncurry (mixedSmallTreeOutput G) (q + v) -
      ∑ ν ∈ chargesFin, term ν v) ρ (max K₁ 0 * E) hρ hFAnal hFbound
  have hdesired : ‖smallCentralValue G A word x - smallExpansionSum g I κ word N p x‖ ≤ K₂ * E := by
    calc
      _ = ‖mixedOutputJet C (fun v : V => Function.uncurry (mixedSmallTreeOutput G) (q + v) -
            ∑ ν ∈ chargesFin, term ν v) word 0‖ := by rw [hjet]
      _ ≤ K₀ * (max K₁ 0 * E) / ρ ^ word.length := hjetEstimate
      _ = K₂ * E := by
        dsimp [K₂]
        ring
  refine ⟨hxbaseWord, ?_⟩
  simpa [K₂, E, exponent] using hdesired

end Hilbert16.MixedLayers
