import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumberTubeGeometry
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CoupledSlices
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.FiniteRectangles
import Hilbert16.Separation.FreeScaleTaylor
import Hilbert16.Separation.FringeTransfer
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.OuterPacket
import Hilbert16.Separation.PrecedingTubeAdmissible
import Hilbert16.Separation.RectangleComponent
import Hilbert16.Separation.RectangleFrontier
import Hilbert16.Separation.SlackTransfer
import Hilbert16.Separation.StripWeight
/-! # Rectangle transfer with the slope cutoffs displayed and heights below `π`

The closure frontier, the finite rectangles and the slack transfer of the preceding tube rectangles with their slope
cutoffs displayed (`admissibleTubeSlope`), and the component and raw transfer at preceding-fringe targets for every
width `W > π + 1`: the targets above the good contour and collar of a geometry with error at most `1/2` have
`|Im z| Λ < π` (`AngularGeometry.abs_im_mul_rate_lt_pi`), so neither the width nor the angle bound of the strip weight
reads the members' common bound. Source: `03-separation.tex:959–1058`. -/

set_option autoImplicit false

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

namespace Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Closed real-column guards place the dependent rectangle closure in
the actual domain, exclude both angular tube walls, and classify all frontier pieces
of every selected component under one common threshold and slope cutoff. -/
theorem exists_dependent_preceding_rectangle_closure_frontier_displayed (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), M = admissibleTubeSlope m W ε ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (columns : Set ℝ) (X₀ B₁ : ℝ),
        IsOpen columns → PrecedingTubeAdmissible A p i hp →
        (∀ u ∈ closure columns, (B.narrowing i).geometry.commonStart < u ∧
          far.threshold.Ready (A.test i).path u ∧
          (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
          M ≤ precedingSlope (A.test i).path p hp u) →
        (closure (precedingTubeRectangle B i hp columns X₀ B₁ W) ⊆ centralCoupledTargets B i) ∧
        (∀ z ∈ closure (precedingTubeRectangle B i hp columns X₀ B₁ W),
          |z.im| < 2 * W / (A.test i).path.rate (previousLevel p hp) z.re) ∧
        ∀ a z, z ∈ frontier
          (connectedComponentIn (precedingTubeRectangle B i hp columns X₀ B₁ W) a) →
          z.re ∈ frontier columns ∨
            (B.logarithm i (previousLevel p hp) z).re = X₀ - 1 ∨
            (B.logarithm i (previousLevel p hp) z).re = B₁ * X₀ ∨
            |(B.logarithm i (previousLevel p hp) z).im| = W := by
  obtain ⟨far, M, hMEq, hM, hM64, hbase, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible_displayed B Q base hW hε hεW
  refine ⟨far, M, hMEq, hM, hM64, hbase, ?_⟩
  intro i hp columns X₀ B₁ hcolumns hdep hguards
  have hclosed : ∀ z ∈ closure (precedingTubeRectangle B i hp columns X₀ B₁ W),
      z ∈ centralCoupledTargets B i ∧
      |z.im| < 2 * W / (A.test i).path.rate (previousLevel p hp) z.re := by
    intro z hz
    obtain ⟨hcol, hproduct, _, _, hphase⟩ := closure_precedingTubeRectangle_bounds B hp hz
    obtain ⟨hstart, hready, hmargin, hslope⟩ := hguards z.re hcol
    have hrate := (B.narrowing i).geometry.rates_positive true (previousLevel p hp) z.re
      (by rwa [(B.narrowing i).geometry.common_start])
    have hheight := (le_div_iff₀ hrate).mpr hproduct
    have h := hgeometry i hp z hdep hstart hready hmargin hslope hheight
    refine ⟨h.2.2.2.1, ?_⟩
    by_contra hnot
    have heq := le_antisymm hheight (le_of_not_gt hnot)
    exact (not_lt_of_ge hphase) (h.2.2.2.2 heq)
  refine ⟨fun z hz => (hclosed z hz).1, fun z hz => (hclosed z hz).2, ?_⟩
  intro a z hz
  exact frontier_precedingTubeRectangle_component_edges B hp hcolumns
    (fun w hw => (hclosed w hw).1.1) (fun w hw => (hclosed w hw).2) a hz

/-- One common threshold and slope cutoff give the full finite-column
domain geometry for admissible preceding coordinates. Closed-column guards
remain explicit; every selected component has only five possible frontier
equations, with both angular tube walls excluded. -/
theorem exists_dependent_finite_rectangle_geometry_displayed (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), M = admissibleTubeSlope m W ε ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (left right X₀ B₁ : ℝ), left < right →
        PrecedingTubeAdmissible A p i hp →
        (∀ u ∈ Icc left right, (B.narrowing i).geometry.commonStart < u ∧
          far.threshold.Ready (A.test i).path u ∧
          (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
          M ≤ precedingSlope (A.test i).path p hp u) →
        IsOpen (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) ∧
        Bornology.IsBounded (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) ∧
        (closure (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) ⊆
          centralCoupledTargets B i) ∧
        (∀ z ∈ closure (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W),
          |z.im| < 2 * W / (A.test i).path.rate (previousLevel p hp) z.re) ∧
        ∀ a : ℂ,
          IsOpen (connectedComponentIn
            (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) a) ∧
          IsCompact (closure (connectedComponentIn
            (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) a)) ∧
          ∀ z, z ∈ frontier (connectedComponentIn
            (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) a) →
            z.re = left ∨ z.re = right ∨
              (B.logarithm i (previousLevel p hp) z).re = X₀ - 1 ∨
              (B.logarithm i (previousLevel p hp) z).re = B₁ * X₀ ∨
              |(B.logarithm i (previousLevel p hp) z).im| = W := by
  obtain ⟨far, M, hMEq, hM, hM64, hbase, hgeometry⟩ :=
    exists_dependent_preceding_rectangle_closure_frontier_displayed B Q base hW hε hεW
  refine ⟨far, M, hMEq, hM, hM64, hbase, ?_⟩
  intro i hp left right X₀ B₁ hlr hdep hguards
  have h := hgeometry i hp (Ioo left right) X₀ B₁ isOpen_Ioo hdep
    (fun u hu => hguards u (by rwa [closure_Ioo hlr.ne] at hu))
  have hopen : IsOpen (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) :=
    isOpen_precedingTubeRectangle B i hp isOpen_Ioo X₀ B₁ W
  refine ⟨hopen, isBounded_precedingTubeRectangle B i hp left right X₀ B₁ W,
    h.1, h.2.1, ?_⟩
  intro a
  refine ⟨hopen.connectedComponentIn,
    isCompact_closure_precedingTubeRectangle_component B i hp left right X₀ B₁ W a, ?_⟩
  intro z hz
  rcases h.2.2 a z hz with hcolumn | hedge
  · simp only [frontier_Ioo hlr, mem_insert_iff, mem_singleton_iff] at hcolumn
    rcases hcolumn with hleft | hright
    · exact Or.inl hleft
    · exact Or.inr (Or.inl hright)
  · exact Or.inr (Or.inr hedge)

/-- Actual finite components have all the domain geometry needed by
positive-slack transfer. Only source payment and weighted bounds on the
five classified frontier alternatives remain as analytic inputs. -/
theorem exists_dependent_finite_rectangle_slack_transfer_displayed (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ K : ℝ, 0 < K ∧ ∃ (far : CoupledFarThreshold G) (M : ℝ), M = admissibleTubeSlope m W ε ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (left right X₀ B₁ : ℝ) (a : ℂ), left < right →
        PrecedingTubeAdmissible A p i hp →
        (∀ u ∈ Icc left right, (B.narrowing i).geometry.commonStart < u ∧
          far.threshold.Ready (A.test i).path u ∧
          (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
          M ≤ precedingSlope (A.test i).path p hp u) →
        (A.test i).workingAnchor - R.backstep ≤ left →
        let U := connectedComponentIn
          (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) a
        ∀ κ amplitude θ δ sourceBound boundary : ℝ,
          0 < κ → 0 ≤ amplitude → θ < Real.pi / 2 → 0 < δ →
          0 ≤ sourceBound → 0 ≤ boundary →
          (∀ sign z, z ∈ U → z ∈ coupledDomain (B.narrowing i).geometry sign p →
            ∀ q : Fin (G.packet i sign).sourceCount,
              ‖Complex.exp (stripWeight κ (X₀ - 1) amplitude
                  (B.logarithm i (previousLevel p hp) z)) *
                ((G.packet i sign).source q).value z‖ ≤ sourceBound) →
          (∀ z ∈ closure U,
            (z.re = left ∨ z.re = right ∨
              (B.logarithm i (previousLevel p hp) z).re = X₀ - 1 ∨
              (B.logarithm i (previousLevel p hp) z).re = B₁ * X₀ ∨
              |(B.logarithm i (previousLevel p hp) z).im| = W) →
            ‖B.value i z‖ * Real.exp (stripWeight κ (X₀ - 1) amplitude
              (B.logarithm i (previousLevel p hp) z)).re ≤ boundary) →
          ∀ z ∈ closure U, X₀ - 1 + δ ≤ (B.logarithm i (previousLevel p hp) z).re →
            |κ * (B.logarithm i (previousLevel p hp) z).im| ≤ θ →
            ‖B.value i z‖ ≤ (boundary + K * sourceBound) *
              Real.exp (-(amplitude * Real.sinh (κ * δ) * Real.cos θ)) := by
  obtain ⟨K, hK, htransfer⟩ := exists_bounded_proxy_rectangle_slack_transfer Q B
  obtain ⟨far, M, hMEq, hM, hM64, hbase, hgeometry⟩ :=
    exists_dependent_finite_rectangle_geometry_displayed B Q (combineCoupledFarThreshold base B.far)
      hW hε hεW
  refine ⟨K, hK, far, M, hMEq, hM, hM64,
    fun i u h => (combineCoupledFarThreshold_ready (hbase i u h)).1, ?_⟩
  intro i hp left right X₀ B₁ a hlr hdep hguards hwin
  dsimp only
  intro κ amplitude θ δ sourceBound boundary hκ hA hθ hδ hsourceBound hboundary
    hsource hfrontier z hz hx hy
  have hgeometryData := hgeometry i hp left right X₀ B₁ hlr hdep hguards
  obtain ⟨hopen, hcompact, hedges⟩ := hgeometryData.2.2.2.2 a
  let U := connectedComponentIn (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) a
  have hdomain : U ⊆ B.domain i := fun w hw => (connectedComponentIn_subset _ a hw).1
  have hadmit : U ⊆ B.domain i ∩ {w : ℂ | (A.test i).workingAnchor - R.backstep < w.re} :=
    fun w hw => ⟨hdomain hw, hwin.trans_lt (connectedComponentIn_subset _ a hw).2.1.1⟩
  have hre : closure U ⊆ Complex.re ⁻¹' Icc left right :=
    closure_minimal (fun w hw => Ioo_subset_Icc_self (connectedComponentIn_subset _ a hw).2.1)
      (isClosed_Icc.preimage Complex.continuous_re)
  have hcready : ∀ w ∈ closure U, B.far.threshold.Ready (A.test i).path w.re := fun w hw =>
    (combineCoupledFarThreshold_ready (hbase i w.re (hguards w.re (hre hw)).2.1)).2
  have hbounded : Bornology.IsBounded U := hcompact.isBounded.subset subset_closure
  exact htransfer i U (B.logarithm i (previousLevel p hp)) κ (X₀ - 1) amplitude θ δ
    sourceBound boundary hopen hbounded hadmit hcready
    (diffContOnCl_proxy_preceding_logarithm B i hp hdomain)
    hκ hA hθ hδ hsourceBound hboundary hsource
    (fun w hw => hfrontier w (frontier_subset_closure hw) (hedges w hw)) z hz hx hy

/-- With heights at most `H`, absolute coordinate errors place an entire inward vertical segment
in the rectangle pullback at its real anchor. -/
theorem vertical_segment_subset_precedingTubeRectangle_of_height (B : CoupledProxyFamily G)
    {i : ι} (hp : 0 < p.val) {z : ℂ} {columns : Set ℝ} {X₀ B₁ W ε : ℝ}
    (hcolumn : z.re ∈ columns) (hX₀ : 1 ≤ X₀) (hB₁ : 2 ≤ B₁)
    {H : ℝ} (hH : 0 ≤ H) (hε : 0 ≤ ε) (hεone : ε < 1) (hW : H + ε < W)
    (hrate : 0 < (A.test i).path.rate (previousLevel p hp) z.re)
    (hheight : |z.im| * (A.test i).path.rate (previousLevel p hp) z.re ≤ H)
    (hcoordinates : ∀ w ∈ segment ℝ (z.re : ℂ) z,
      w ∈ B.domain i ∧
      |(B.logarithm i (previousLevel p hp) w).re - X₀| ≤ ε ∧
      |(B.logarithm i (previousLevel p hp) w).im -
        w.im * (A.test i).path.rate (previousLevel p hp) z.re| ≤ ε) :
    segment ℝ (z.re : ℂ) z ⊆ precedingTubeRectangle B i hp columns X₀ B₁ W := by
  intro w hw
  obtain ⟨hre, him⟩ := vertical_segment_bounds hw
  obtain ⟨hdom, hreal, hphase⟩ := hcoordinates w hw
  have hscaled := (mul_le_mul_of_nonneg_right him hrate.le).trans hheight
  have htube : |w.im| < 2 * W / (A.test i).path.rate (previousLevel p hp) w.re := by
    rw [hre]
    apply (lt_div_iff₀ hrate).mpr
    linarith only [hscaled, hW, hε, hH]
  have hbounds := abs_le.mp hreal
  have hright : X₀ + ε < B₁ * X₀ := by
    have hmul := mul_le_mul_of_nonneg_right hB₁ (zero_le_one.trans hX₀)
    nlinarith only [hmul, hX₀, hεone]
  have htriangle := abs_add_le
    ((B.logarithm i (previousLevel p hp) w).im -
      w.im * (A.test i).path.rate (previousLevel p hp) z.re)
    (w.im * (A.test i).path.rate (previousLevel p hp) z.re)
  rw [sub_add_cancel, abs_mul, abs_of_pos hrate] at htriangle
  exact ⟨hdom, by rwa [hre], htube,
    by linarith only [hbounds.1, hεone],
    by linarith only [hbounds.2, hright],
    by linarith only [htriangle, hphase, hscaled, hW]⟩

/-- With rectangles wider than `π + 1`, a single permitted threshold and slope cutoff put every admissible
preceding-fringe target in the selected component of the actual rectangle.
Its whole segment to the real anchor is central for the current coordinate.
The original Taylor start margin is retained explicitly. -/
theorem exists_dependent_precedingFringe_rectangle_component_displayed (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W : ℝ}
    (hW : Real.pi + 1 < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), M = admissibleTubeSlope m W (1 / 2) ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (z : ℂ)
        (columns : Set ℝ) (B₁ : ℝ),
        z ∈ precedingFringeTargets B i sign hp →
        PrecedingTubeAdmissible A p i hp → z.re ∈ columns → 2 ≤ B₁ →
        far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        (segment ℝ (z.re : ℂ) z ⊆
          precedingTubeRectangle B i hp columns
            ((A.test i).path.referenceLog (previousLevel p hp) z.re) B₁ W) ∧
        (segment ℝ (z.re : ℂ) z ⊆ centralCoupledTargets B i) ∧
        z ∈ connectedComponentIn
          (precedingTubeRectangle B i hp columns
            ((A.test i).path.referenceLog (previousLevel p hp) z.re) B₁ W) (z.re : ℂ) := by
  have hWpos : 0 < W := by linarith [Real.pi_pos]
  obtain ⟨errFar, herrBase, herr⟩ := exists_coupled_threshold_error_and_height base
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨geometry, M, hMEq, hM, hM64, hbase, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible_displayed B Q errFar hWpos
      (by norm_num : (0 : ℝ) < 1 / 2) (by linarith [Real.pi_pos] : (1 : ℝ) / 2 < W)
  let far := enlargeCoupledFarThreshold geometry 1
  refine ⟨far, M, hMEq, hM, hM64,
    fun i u h => herrBase i u (hbase i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i sign hp z columns B₁ hz hdep hcolumn hB₁ hready hmargin hslope
  have hdom : z ∈ B.domain i := ⟨sign, hz.1⟩
  have hstart : (B.narrowing i).geometry.commonStart < z.re := by
    obtain ⟨j, _, hband, _⟩ := hz.1
    simpa only [(B.narrowing i).geometry.common_start] using hband.1
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) hdom
  have hcommon : (A.test i).geometry.commonStart < z.re :=
    (A.test i).geometry.commonStart_lt_of_mem_coupledDomain ((B.narrowing i).coupled_subset sign hz.1)
  have herrz := (herr i z.re (hbase i z.re (raiseComparisonThreshold_ready_base hready)) hcommon).1
  have hheight : |z.im| * (A.test i).path.rate (previousLevel p hp) z.re ≤ Real.pi :=
    (Hilbert16.CleanRoom.AngularGeometry.abs_im_mul_rate_lt_pi (A.test i).geometry hz.2.1 hz.2.2 herrz).le
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (previousLevel p hp)
  have hX₀ := raiseComparisonThreshold_level hready he
  rw [hexpr] at hX₀
  change 1 ≤ (A.test i).path.referenceLog (previousLevel p hp) z.re at hX₀
  have hsegmentGeometry : ∀ w ∈ segment ℝ (z.re : ℂ) z,
      w ∈ B.domain i ∧
      |(B.logarithm i (previousLevel p hp) w).re -
        (A.test i).path.referenceLog (previousLevel p hp) z.re| ≤ 1 / 2 ∧
      |(B.logarithm i (previousLevel p hp) w).im -
        w.im * (A.test i).path.rate (previousLevel p hp) z.re| ≤ 1 / 2 ∧
      w ∈ centralCoupledTargets B i := by
    intro w hw
    obtain ⟨hre, him⟩ := vertical_segment_bounds hw
    have hscaled := (mul_le_mul_of_nonneg_right him hrate.le).trans hheight
    have hwtube : |w.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) w.re := by
      rw [hre]
      apply (le_div_iff₀ hrate).mpr
      linarith only [hscaled, hW, Real.pi_pos]
    have h := hgeometry i hp w hdep (by rwa [hre])
      (by rw [hre]; exact raiseComparisonThreshold_ready_base hready)
      (by rwa [hre]) (by rwa [hre]) hwtube
    rw [hre] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hsegment := vertical_segment_subset_precedingTubeRectangle_of_height B hp hcolumn hX₀ hB₁
    Real.pi_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
    (by linarith only [hW] : Real.pi + (1 : ℝ) / 2 < W) hrate hheight
    (fun w hw => ⟨(hsegmentGeometry w hw).1, (hsegmentGeometry w hw).2.1,
      (hsegmentGeometry w hw).2.2.1⟩)
  exact ⟨hsegment, fun w hw => (hsegmentGeometry w hw).2.2.2,
    mem_precedingTubeRectangle_component_of_segment B hp hsegment⟩

/-- With rectangles wider than `π + 1`, one common threshold and slope cutoff transfer paid rectangle bounds
to every actual raw admissible preceding-fringe target. Target admission,
phase control and positive real slack follow from its actual geometry. -/
theorem exists_dependent_precedingFringe_raw_rectangle_transfer_displayed
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (base : CoupledFarThreshold G) {W : ℝ} (hW : Real.pi + 1 < W) :
    ∃ K : ℝ, 0 < K ∧ ∃ (far : CoupledFarThreshold G) (M : ℝ), M = admissibleTubeSlope m W (1 / 2) ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (z : ℂ) (left right B₁ : ℝ),
        z ∈ precedingFringeTargets B i sign hp →
        PrecedingTubeAdmissible A p i hp → z.re ∈ Ioo left right → 2 ≤ B₁ →
        (∀ u ∈ Icc left right, (B.narrowing i).geometry.commonStart < u ∧
          far.threshold.Ready (A.test i).path u ∧
          (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
          M ≤ precedingSlope (A.test i).path p hp u) →
        (A.test i).workingAnchor - R.backstep ≤ left →
        let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
        let U := connectedComponentIn
          (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) (z.re : ℂ)
        ∀ κ amplitude θ sourceBound boundary : ℝ,
          0 < κ → 0 ≤ amplitude → θ < Real.pi / 2 →
          κ * (Real.pi + 1 / 2) ≤ θ → 0 ≤ sourceBound → 0 ≤ boundary →
          (∀ side w, w ∈ U → w ∈ coupledDomain (B.narrowing i).geometry side p →
            ∀ q : Fin (G.packet i side).sourceCount,
              ‖Complex.exp (stripWeight κ (X₀ - 1) amplitude
                  (B.logarithm i (previousLevel p hp) w)) *
                ((G.packet i side).source q).value w‖ ≤ sourceBound) →
          (∀ w ∈ closure U,
            (w.re = left ∨ w.re = right ∨
              (B.logarithm i (previousLevel p hp) w).re = X₀ - 1 ∨
              (B.logarithm i (previousLevel p hp) w).re = B₁ * X₀ ∨
              |(B.logarithm i (previousLevel p hp) w).im| = W) →
            ‖B.value i w‖ * Real.exp (stripWeight κ (X₀ - 1) amplitude
              (B.logarithm i (previousLevel p hp) w)).re ≤ boundary) →
          ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
            (boundary + K * sourceBound) *
              Real.exp (-(amplitude * Real.sinh (κ / 2) * Real.cos θ)) := by
  have hWpos : 0 < W := by linarith [Real.pi_pos]
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalfW : (1 : ℝ) / 2 < W := by linarith [Real.pi_pos]
  obtain ⟨errFar, herrBase, herr⟩ := exists_coupled_threshold_error_and_height base hhalf
  obtain ⟨K, hK, transfer, Mt, hMtEq, hMt, hMt64, hbase, htransfer⟩ :=
    exists_dependent_finite_rectangle_slack_transfer_displayed Q B errFar hWpos hhalf hhalfW
  obtain ⟨component, Mc, hMcEq, _, _, htransferReady, hcomponent⟩ :=
    exists_dependent_precedingFringe_rectangle_component_displayed B Q transfer hW
  obtain ⟨far, Mg, hMgEq, _, _, hcomponentReady, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible_displayed B Q component hWpos hhalf hhalfW
  let M : ℝ := max Mt (max Mc Mg)
  have hMtM : Mt ≤ M := le_max_left _ _
  have hMcM : Mc ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMgM : Mg ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, hK, far, M, by simp only [M, hMtEq, hMcEq, hMgEq, max_self], hMt.trans_le hMtM,
    hMt64.trans hMtM, fun i u h => herrBase i u (hbase i u (htransferReady i u (hcomponentReady i u h))), ?_⟩
  intro i sign hp z left right B₁ hz hdep hcolumn hB₁ hguards hwin
  dsimp only
  intro κ amplitude θ sourceBound boundary hκ hA hθ hκθ hsourceBound hboundary hsource hfrontier
  let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
  let U := connectedComponentIn
    (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) (z.re : ℂ)
  obtain ⟨hstart, hready, hmargin, hslope⟩ := hguards z.re ⟨hcolumn.1.le, hcolumn.2.le⟩
  have hmem : z ∈ U :=
    (hcomponent i sign hp z (Ioo left right) B₁ hz hdep hcolumn hB₁
      (hcomponentReady i z.re hready) hmargin (hMcM.trans hslope)).2.2
  have hdom : z ∈ B.domain i := ⟨sign, hz.1⟩
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) hdom
  have hcommon : (A.test i).geometry.commonStart < z.re :=
    (A.test i).geometry.commonStart_lt_of_mem_coupledDomain ((B.narrowing i).coupled_subset sign hz.1)
  have herrz :=
    (herr i z.re (hbase i z.re (htransferReady i z.re (hcomponentReady i z.re hready))) hcommon).1
  have hscaled : |z.im| * (A.test i).path.rate (previousLevel p hp) z.re ≤ Real.pi :=
    (Hilbert16.CleanRoom.AngularGeometry.abs_im_mul_rate_lt_pi (A.test i).geometry hz.2.1 hz.2.2 herrz).le
  have hheight : |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re := by
    apply (le_div_iff₀ hrate).mpr
    linarith only [hscaled, hW, Real.pi_pos]
  have hcoordinates := hgeometry i hp z hdep hstart hready hmargin (hMgM.trans hslope) hheight
  have hx : X₀ - 1 + (1 : ℝ) / 2 ≤ (B.logarithm i (previousLevel p hp) z).re := by
    have hreal := (abs_le.mp hcoordinates.2.1).1
    dsimp only [X₀]
    linarith only [hreal]
  have htriangle := abs_add_le
    ((B.logarithm i (previousLevel p hp) z).im -
      z.im * (A.test i).path.rate (previousLevel p hp) z.re)
    (z.im * (A.test i).path.rate (previousLevel p hp) z.re)
  rw [sub_add_cancel, abs_mul, abs_of_pos hrate] at htriangle
  have hphase : |(B.logarithm i (previousLevel p hp) z).im| ≤ Real.pi + 1 / 2 := by
    linarith only [htriangle, hcoordinates.2.2.1, hscaled]
  have hy : |κ * (B.logarithm i (previousLevel p hp) z).im| ≤ θ := by
    rw [abs_mul, abs_of_pos hκ]
    exact (mul_le_mul_of_nonneg_left hphase hκ.le).trans hκθ
  have htransferGuards : ∀ u ∈ Icc left right,
      (B.narrowing i).geometry.commonStart < u ∧ transfer.threshold.Ready (A.test i).path u ∧
      (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
      Mt ≤ precedingSlope (A.test i).path p hp u := by
    intro u hu
    obtain ⟨hs, hr, hm, hσ⟩ := hguards u hu
    exact ⟨hs, htransferReady i u (hcomponentReady i u hr), hm, hMtM.trans hσ⟩
  have hbound := htransfer i hp left right X₀ B₁ (z.re : ℂ) (hcolumn.1.trans hcolumn.2)
    hdep htransferGuards hwin κ amplitude θ ((1 : ℝ) / 2) sourceBound boundary
    hκ hA hθ hhalf hsourceBound hboundary hsource hfrontier z (subset_closure hmem) hx hy
  rw [proxyValue_eq_raw_on_precedingFringe B hp hz
      ⟨hwin.trans hcolumn.1.le, far.packet_ready i z.re hready⟩,
    show κ * ((1 : ℝ) / 2) = κ / 2 by ring] at hbound
  exact hbound

#print axioms exists_dependent_preceding_rectangle_closure_frontier_displayed
#print axioms exists_dependent_finite_rectangle_geometry_displayed
#print axioms exists_dependent_finite_rectangle_slack_transfer_displayed
#print axioms vertical_segment_subset_precedingTubeRectangle_of_height
#print axioms exists_dependent_precedingFringe_rectangle_component_displayed
#print axioms exists_dependent_precedingFringe_raw_rectangle_transfer_displayed

end Hilbert16.CleanRoom
