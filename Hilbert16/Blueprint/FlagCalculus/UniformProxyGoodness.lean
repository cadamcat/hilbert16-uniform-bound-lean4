import Hilbert16.Separation.FixedCutEstimate
/-!
# Uniform proxy cut regularity, narrowing start, and two-sided graph frontier

Under `ControlledPacketTests.UniformForwardThresholds`, the proxy barrier cut
regularity `DiffContOnCl ℂ (B.barrier i) (B.domain i ∩ {w | left < w.re})`
holds on a uniform tail `∀ᶠ i in atTop` for every cut `left` in the fixed
backstep window `(A.test i).workingAnchor - backstep ≤ left`. Moreover:
1. Backstep eligibility immediately forces `(B.narrowing i).geometry.commonStart`
   strictly before one unit past `(A.test i).workingAnchor - R.backstep` (and hence,
   with a backstep of at least one, before `(A.test i).workingAnchor`).
2. Along both lateral outer sides `atHeight sign u ((room sign p).side u)` past
   `commonStart`, `B.x i` vanishes identically by `B.side_defining` and
   `side_equation`.
3. Whenever the narrowed full domain lies between its two outer side graphs
   (`TwoSidedGraphDomain`, which holds in particular for every root-clipped
   inward narrowing), every cut frontier point past `commonStart` either lies
   on the vertical cut `z.re = left` or satisfies `B.x i z = 0`.

Source: 03-separation.tex:321–433,807–848,888–898.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

namespace CoupledProxyFamily

/-- Backstep eligibility places the narrowed common start strictly before one
unit past the start `(A.test i).workingAnchor - R.backstep` of the backstep window.
See 03-separation.tex:321–362,1380–1392. -/
theorem commonStart_lt_of_backstepEligible (B : CoupledProxyFamily G) (i : ι)
    (helig : (A.test i).BackstepEligible B.far.threshold)
    (hmargin : 0 < p.val →
      (A.test i).geometry.commonStart + 1 ≤ (A.test i).workingAnchor - R.backstep + 1) :
    (B.narrowing i).geometry.commonStart < (A.test i).workingAnchor - R.backstep + 1 := by
  have hmem := B.full_forward_of_eligible i helig ((A.test i).workingAnchor - R.backstep + 1) le_rfl hmargin
  rcases hmem with ⟨sign, j, _, hdom, _⟩
  have hstart : ((B.narrowing i).geometry.room sign j).start <
      (A.test i).workingAnchor - R.backstep + 1 := by
    simpa only [Complex.ofReal_re] using hdom.1
  rwa [(B.narrowing i).geometry.common_start sign j] at hstart

/-- Backstep eligibility places the narrowed common start strictly before the
working anchor when the backstep is at least one.
See 03-separation.tex:321–362,1380–1392. -/
theorem commonStart_lt_workingAnchor_of_backstepEligible (B : CoupledProxyFamily G) (i : ι)
    (helig : (A.test i).BackstepEligible B.far.threshold)
    (hmargin : 0 < p.val →
      (A.test i).geometry.commonStart + 1 ≤ (A.test i).workingAnchor - R.backstep + 1)
    (hB : 1 ≤ R.backstep) :
    (B.narrowing i).geometry.commonStart < (A.test i).workingAnchor := by
  have hlt := B.commonStart_lt_of_backstepEligible i helig hmargin
  linarith

/-- Under uniform forward thresholds, proxy barrier cut regularity holds on a
single tail `∀ᶠ i in atTop` for all cuts `left` at or after
`(A.test i).workingAnchor - backstep`, for a backstep within the request's
prescribed backstep plus one. -/
theorem eventually_barrier_regular
    {A : ControlledPacketTests F b R ℕ} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (B : CoupledProxyFamily G) (forward : A.UniformForwardThresholds) (backstep : ℝ)
    (hbackstep : backstep ≤ R.backstep + 1) :
    ∀ᶠ i in atTop, ∀ left : ℝ, (A.test i).workingAnchor - backstep ≤ left →
      DiffContOnCl ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}) := by
  obtain ⟨far, _, hpositive⟩ :=
    Hilbert16.Separation.exists_proxy_logarithm_positive_threshold G B
  filter_upwards [eventually_atTop.mpr (forward far.threshold far.expressions backstep hbackstep)]
    with i hstart left hleft
  apply Hilbert16.Separation.diffContOnCl_proxy_barrier_cut_of_mem_slitPlane
  intro z hz
  have hzB : z ∈ closure (B.domain i) := closure_mono inter_subset_left hz
  have hcont : ContinuousAt (fun w => (B.logarithm i p w).re) z :=
    Complex.continuous_re.continuousAt.comp
      (B.logarithm_holomorphic i p (Or.inl le_rfl) z hzB).continuousAt
  have hge : (1 : ℝ) ≤ (B.logarithm i p z).re :=
    ContinuousWithinAt.closure_le hz continuousWithinAt_const hcont.continuousWithinAt
      (fun w hw => hpositive i p w le_rfl hw.1
        (hstart w.re (hleft.trans hw.2.le)))
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (zero_lt_one.trans_le hge))

/-- Every outer side point past `commonStart` lies in the closure of its
lateral coupled domain. -/
theorem atHeight_side_mem_closure (B : CoupledProxyFamily G) (i : ι)
    (sign : Bool) {u : ℝ} (hu : (B.narrowing i).geometry.commonStart < u) :
    atHeight sign u (((B.narrowing i).geometry.room sign p).side u) ∈
      closure (coupledDomain (B.narrowing i).geometry sign p) := by
  let Q := (B.narrowing i).geometry
  let s := (Q.room sign p).side u
  have hroom : (Q.room sign p).start < u := by rwa [Q.common_start]
  have hgood : 0 < (Q.room sign p).good u := ((Q.room sign p).collar_small u hroom).1
  have hcollar : 0 < (Q.room sign p).collarWidth u := (Q.room sign p).collar_positive u hroom
  have hsidew : 0 < (Q.room sign p).sideWidth u := (Q.room sign p).side_positive u hroom
  have horder := ((Q.room sign p).ordered u hroom).2.1
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hcont : Continuous (fun h : ℝ => atHeight sign u h) := by
    unfold atHeight
    fun_prop
  have hsub : (fun h : ℝ => atHeight sign u h) '' Ioo 0 s ⊆ coupledDomain Q sign p := by
    rintro _ ⟨h, ⟨hh0, hhs⟩, rfl⟩
    exact Hilbert16.Separation.mem_coupledDomain_of_nonneg_below_outer_side Q sign p
      (by simpa only [Hilbert16.Separation.atHeight_re] using hu)
      (by simpa only [Hilbert16.Separation.signedHeight_atHeight] using hh0.le)
      (by simpa only [Hilbert16.Separation.signedHeight_atHeight,
        Hilbert16.Separation.atHeight_re] using hhs)
  have hs_cl : s ∈ closure (Ioo 0 s) := by
    rw [closure_Ioo hs_pos.ne]
    exact ⟨hs_pos.le, le_rfl⟩
  exact closure_mono hsub (image_closure_subset_closure_image hcont ⟨s, hs_cl, rfl⟩)

/-- Along both outer sides past `commonStart`, the real proxy coordinate `B.x`
vanishes identically. -/
theorem x_atHeight_side_eq_zero (B : CoupledProxyFamily G) (i : ι)
    (sign : Bool) {u : ℝ} (hu : (B.narrowing i).geometry.commonStart < u) :
    B.x i (atHeight sign u (((B.narrowing i).geometry.room sign p).side u)) = 0 := by
  let Q := (B.narrowing i).geometry
  have hroom : (Q.room sign p).start < u := by rwa [Q.common_start]
  have hcl := B.atHeight_side_mem_closure i sign hu
  have hdef := B.side_defining i sign _ hcl
  have heq := Q.side_equation sign p u hroom
  unfold CoupledProxyFamily.x CoupledProxyFamily.barrier
  rw [← hdef]
  exact heq

/-- The narrowed full domain lies strictly between its two lateral outer side
graphs. Combined with `mem_coupledDomain_of_nonneg_below_outer_side`, this is
equivalent to `B.domain i = {z | commonStart < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re}`. -/
def TwoSidedGraphDomain (B : CoupledProxyFamily G) (i : ι) : Prop :=
  ∀ z ∈ B.domain i, ∀ sign,
    signedHeight sign z < ((B.narrowing i).geometry.room sign p).side z.re

/-- On a two-sided graph domain, every cut frontier point past `commonStart`
either lies on the vertical cut `z.re = left` or satisfies `B.x i z = 0`. -/
theorem TwoSidedGraphDomain.cut_frontier {B : CoupledProxyFamily G} {i : ι}
    (hgraph : B.TwoSidedGraphDomain i) {left : ℝ}
    (hleft : (B.narrowing i).geometry.commonStart ≤ left) {z : ℂ}
    (hz : z ∈ frontier (B.domain i ∩ {w : ℂ | left < w.re})) :
    z.re = left ∨ B.x i z = 0 := by
  by_cases hre : z.re = left
  · exact Or.inl hre
  · right
    let Q := (B.narrowing i).geometry
    have hzcl : z ∈ closure (B.domain i ∩ {w : ℂ | left < w.re}) :=
      frontier_subset_closure hz
    have hleft_lt : left < z.re :=
      lt_of_le_of_ne (Hilbert16.Separation.left_le_re_of_mem_proxy_cut_closure B hzcl)
        (Ne.symm hre)
    have hstart_lt : Q.commonStart < z.re := hleft.trans_lt hleft_lt
    have hzfront : z ∈ frontier (B.domain i) :=
      Hilbert16.Separation.mem_proxy_frontier_of_mem_cut_frontier B hz hre
    have hznot : z ∉ B.domain i := by
      have hopen : IsOpen (B.domain i) := B.domain_open i
      simpa only [frontier, hopen.interior_eq, Set.mem_sdiff] using hzfront |>.2
    have hside_le : ∀ sign, signedHeight sign z ≤ (Q.room sign p).side z.re := by
      intro sign
      have hcont_h : Continuous (signedHeight sign) :=
        continuous_const.mul Complex.continuous_im
      have hcont_s : Continuous (fun w : ℂ => (Q.room sign p).side w.re) :=
        (Q.room sign p).continuous_side.comp Complex.continuous_re
      exact closure_minimal (fun w hw => (hgraph w hw sign).le)
        (isClosed_le hcont_h hcont_s) hzfront.1
    have hexists : ∃ sign, ¬ signedHeight sign z < (Q.room sign p).side z.re := by
      by_contra! hall
      apply hznot
      by_cases him : 0 ≤ z.im
      · exact ⟨true, Hilbert16.Separation.mem_coupledDomain_of_nonneg_below_outer_side
          Q true p hstart_lt (by simpa [signedHeight, lateralSign] using him) (hall true)⟩
      · exact ⟨false, Hilbert16.Separation.mem_coupledDomain_of_nonneg_below_outer_side
          Q false p hstart_lt
          (by simpa [signedHeight, lateralSign] using neg_nonneg.mpr (lt_of_not_ge him).le)
          (hall false)⟩
    rcases hexists with ⟨sign, hnot_lt⟩
    have hside_eq : signedHeight sign z = (Q.room sign p).side z.re :=
      le_antisymm (hside_le sign) (le_of_not_gt hnot_lt)
    have hat : atHeight sign z.re ((Q.room sign p).side z.re) = z := by
      rw [← hside_eq]
      cases sign <;>
        · simp [atHeight, signedHeight, lateralSign]
          rw [mul_comm Complex.I]
          exact Complex.re_add_im z
    rw [← hat]
    exact B.x_atHeight_side_eq_zero i sign hstart_lt

/-- Backstep-eligible version of `TwoSidedGraphDomain.cut_frontier`: any cut
`left ≥ (A.test i).workingAnchor - R.backstep + 1` automatically lies past
`(B.narrowing i).geometry.commonStart`.
See 03-separation.tex:321–362,1380–1392. -/
theorem TwoSidedGraphDomain.cut_frontier_of_backstepEligible
    {B : CoupledProxyFamily G} {i : ι}
    (hgraph : B.TwoSidedGraphDomain i)
    (helig : (A.test i).BackstepEligible B.far.threshold)
    (hmargin : 0 < p.val →
      (A.test i).geometry.commonStart + 1 ≤ (A.test i).workingAnchor - R.backstep + 1) {left : ℝ}
    (hback : (A.test i).workingAnchor - R.backstep + 1 ≤ left) {z : ℂ}
    (hz : z ∈ frontier (B.domain i ∩ {w : ℂ | left < w.re})) :
    z.re = left ∨ B.x i z = 0 :=
  hgraph.cut_frontier ((B.commonStart_lt_of_backstepEligible i helig hmargin).le.trans hback) hz

/-- Column-agnostic fractional proxy height bound at late central anchors:
without requiring a pre-constructed `CoupledLeftColumns` record, any column
`col ≥ (A.test q).workingAnchor - R.backstep + 1` satisfying the factor-four
reference-logarithm inequality has its left-column height supremum bounded by
`ρ * B.x q ((A.test q).workingAnchor)` on a uniform tail `∀ᶠ q in atTop`.
See 03-separation.tex:807–817,888–898,1380–1407. -/
theorem eventually_column_height_fraction
    {A : ControlledPacketTests F b R ℕ} {E : ∀ q, PacketEvaluation C (A.test q)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (B : CoupledProxyFamily G) (ratios : CoupledSourceRatios G B)
    (forward : A.UniformForwardThresholds)
    (central : ∀ᶠ q : ℕ in atTop,
      (((A.test q).workingAnchor : ℝ) : ℂ) ∈ centralCoupledTargets B q)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ q : ℕ in atTop,
      0 < B.x q (((A.test q).workingAnchor : ℝ) : ℂ) ∧
      ((A.test q).BackstepEligible B.far.threshold →
        ∀ col : ℝ,
          (A.test q).workingAnchor - R.backstep + 1 ≤ col →
          (0 < p.val → (A.test q).geometry.commonStart + 1 ≤ col) →
          4 * (A.test q).path.referenceLog p col ≤
            (A.test q).path.referenceLog p (A.test q).workingAnchor →
          sSup (leftProxyHeights B q col) ≤
            ρ * B.x q (((A.test q).workingAnchor : ℝ) : ℂ)) := by
  let c := ρ / (B.comparison * ratios.comparison)
  have hc : 0 < c := div_pos hρ (mul_pos B.comparison_positive ratios.comparison_positive)
  obtain ⟨T, hT1, hT⟩ :=
    Hilbert16.Separation.exists_exp_half_le_scaled_exp_div_of_polylog 1 c 0 zero_lt_one hc
  let far := Hilbert16.Separation.enlargeCoupledFarThreshold ratios.far T
  have hready : ∀ᶠ q : ℕ in atTop,
      far.threshold.Ready (A.test q).path (A.test q).workingAnchor := by
    filter_upwards [eventually_atTop.mpr (forward far.threshold far.expressions 0
      (by linarith [R.backstep_nonnegative]))] with q hq
    exact hq (A.test q).workingAnchor (by linarith)
  filter_upwards [central, hready] with q hcent hread
  let a : ℂ := (((A.test q).workingAnchor : ℝ) : ℂ)
  refine ⟨B.positive q a hcent.1, fun helig col hback hmargin href4 => ?_⟩
  have hdom : (col : ℂ) ∈ B.domain q := B.full_forward_of_eligible q helig col hback hmargin
  have hne : (leftProxyHeights B q col).Nonempty :=
    ⟨B.x q (col : ℂ), (col : ℂ), subset_closure hdom, by simp, rfl⟩
  have hsup_scale : sSup (leftProxyHeights B q col) ≤
      B.comparison * (A.test q).path.scale p col := by
    refine csSup_le hne ?_
    rintro v ⟨z, hz, hre, rfl⟩
    have hb := B.barrier_bound q z hz
    rwa [hre] at hb
  have hquarter : sSup (leftProxyHeights B q col) ≤
      B.comparison * Real.exp ((A.test q).path.referenceLog p (A.test q).workingAnchor / 4) := by
    refine hsup_scale.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) B.comparison_positive.le)
    linarith
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
  have hfT := Hilbert16.Separation.raiseComparisonThreshold_level hread he
  rw [hexpr] at hfT
  change T ≤ (A.test q).path.referenceLog p (A.test q).workingAnchor at hfT
  let f := (A.test q).path.referenceLog p (A.test q).workingAnchor
  have hf1 : 1 ≤ f := hT1.trans hfT
  have hexp : Real.exp (f / 4) ≤ c * Real.exp f := by
    calc
      _ ≤ Real.exp (f / 2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := by
        simpa only [mul_one, pow_zero, div_one] using
          (hT f 1 hfT zero_lt_one (by simpa using hf1))
  have hcomparison := (ratios.central_comparison q a hcent
    (Hilbert16.Separation.raiseComparisonThreshold_ready_base hread)).1
  have hcomparison' :
      (A.test q).path.scale p (A.test q).workingAnchor / ratios.comparison ≤ B.x q a := by
    simpa only [a, Complex.ofReal_re] using hcomparison
  calc
    sSup (leftProxyHeights B q col) ≤ B.comparison * Real.exp (f / 4) := hquarter
    _ ≤ B.comparison * (c * Real.exp f) :=
      mul_le_mul_of_nonneg_left hexp B.comparison_positive.le
    _ = ρ * ((A.test q).path.scale p (A.test q).workingAnchor / ratios.comparison) := by
      dsimp only [c, f, FreePath.scale]
      field_simp [ne_of_gt B.comparison_positive, ne_of_gt ratios.comparison_positive]
    _ ≤ ρ * B.x q a := mul_le_mul_of_nonneg_left hcomparison' hρ.le

end CoupledProxyFamily

namespace ControlledPacketTests

/-- `UniformForwardThresholds` transfers along any strictly monotone index map
preserving the threshold comparison list, path, and working anchor (such as
request-metadata changes on a shifted tail) to a request whose backstep is
at most the old one. -/
theorem UniformForwardThresholds.of_subsequence
    {R' : PacketRequest m n k b}
    {A : ControlledPacketTests F b R ℕ} {A' : ControlledPacketTests F b R' ℕ}
    (forward : A.UniformForwardThresholds) (sub : ℕ → ℕ) (hsub : StrictMono sub)
    (hthresh : A'.threshold = A.threshold)
    (hpath : ∀ q, (A'.test q).path = (A.test (sub q)).path)
    (hanchor : ∀ q, (A'.test q).workingAnchor = (A.test (sub q)).workingAnchor)
    (hbackstep : R'.backstep ≤ R.backstep) :
    A'.UniformForwardThresholds := by
  intro H hH backstep hb
  have hH' : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    rwa [← hthresh]
  obtain ⟨N, hN⟩ := forward H hH' backstep (by linarith)
  refine ⟨N, fun q hq u hu => ?_⟩
  rw [hpath q]
  rw [hanchor q] at hu
  exact hN (sub q) (hq.trans (hsub.id_le q)) u hu

end ControlledPacketTests

end Hilbert16.Blueprint
