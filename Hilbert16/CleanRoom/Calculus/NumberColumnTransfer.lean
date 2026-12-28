import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumberRectangleCosts
import Hilbert16.CleanRoom.Calculus.NumberRectangleTransfer
import Hilbert16.CleanRoom.Calculus.NumberTubeGeometry
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.PrecedingTubeAdmissible
import Hilbert16.Separation.RealColumnTransfer
import Hilbert16.Separation.RectangleComponent
import Hilbert16.Separation.RectangleEdges
import Hilbert16.Separation.RectangleFrontier
import Hilbert16.Separation.RectanglePayment
import Hilbert16.Separation.StripWeight
import Hilbert16.Separation.WeightedHeights
/-! # Real column transfer with the rectangle parameters displayed

The rectangle parameters with the frequency displayed (`rectangleKappa`, width `π / (2κ)`), the coordinate edges, the
paid transfer and the real column transfer at preceding-fringe targets, for heights below `π`: the exponent
`c = a sinh(κ/2) cos θ` has `κ = rectangleKappa π ν` (`ν` the central precision), `θ = κ (π + 1/2)` and the displayed
amplitude `a = rectangleAmplitude σ elow (1/2)`; the slope cutoff is `columnTransferSlope`. Source:
`03-separation.tex:959–1058`. -/

set_option autoImplicit false

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

namespace Hilbert16.CleanRoom

/-- The frequency of the rectangle weight for heights below `C` and central precision `ν`. -/
noncomputable def rectangleKappa (C ν : ℝ) : ℝ := min (1 / 2) (min (ν / 2) (Real.pi / (4 * (C + 1))))

/-- The slope cutoff of the paid rectangle transfer. -/
noncomputable def paidTransferSlope (m : ℕ) (W : ℝ) : ℝ :=
  max (admissibleTubeSlope m W (1 / 2)) (max (sourceCostSlope m W (1 / 2)) (admissibleTubeSlope m W (1 / 2)))

/-- The slope cutoff of the real column transfer, with the central slope threshold `s`. -/
noncomputable def columnTransferSlope (m : ℕ) (W s : ℝ) : ℝ :=
  max (paidTransferSlope m W) (max (admissibleTubeSlope m W (1 / 2)) s)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A wide strip has a small positive frequency, a positive target
margin and a right edge where the central decay exponent dominates. -/
theorem exists_rectangle_weight_parameters_displayed {C ν : ℝ} (hC : 0 < C) (hν : 0 < ν) :
    ∃ W κ θ B₁ : ℝ, κ = rectangleKappa C ν ∧ W = Real.pi / (2 * κ) ∧ C + 1 < W ∧ 0 < κ ∧ κ ≤ 3 / 4 ∧ κ < ν ∧
      κ * W = Real.pi / 2 ∧ θ = κ * (C + 1 / 2) ∧ 0 ≤ θ ∧ θ < Real.pi / 2 ∧
      2 ≤ B₁ ∧ 1 + κ * (B₁ - 1) < ν * B₁ := by
  let κ := min ((1 : ℝ) / 2) (min (ν / 2) (Real.pi / (4 * (C + 1))))
  have hκ : 0 < κ := lt_min (by norm_num) (lt_min (half_pos hν)
    (div_pos Real.pi_pos (by linarith only [hC])))
  have hκhalf : κ ≤ 1 / 2 := min_le_left _ _
  have hκν : κ ≤ ν / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκC : κ ≤ Real.pi / (4 * (C + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hκν' : κ < ν := by linarith only [hκν, hν]
  let W := Real.pi / (2 * κ)
  have hκW : κ * W = Real.pi / 2 := by dsimp only [W]; field_simp
  have hsmall : κ * (C + 1) ≤ Real.pi / 4 := by
    have h := (le_div_iff₀ (by linarith only [hC] : 0 < 4 * (C + 1))).mp hκC
    nlinarith only [h]
  have hW : C + 1 < W := by
    apply (mul_lt_mul_iff_right₀ hκ).mp
    linarith only [hsmall, hκW, Real.pi_pos]
  let θ := κ * (C + 1 / 2)
  have hθ : θ < Real.pi / 2 := by
    dsimp only [θ]
    nlinarith only [hsmall, hκ, Real.pi_pos]
  let B₁ := max 2 ((2 - κ) / (ν - κ))
  have hright : 1 + κ * (B₁ - 1) < ν * B₁ := by
    have h := (div_le_iff₀ (sub_pos.mpr hκν')).mp
      (le_max_right 2 ((2 - κ) / (ν - κ)))
    change 2 - κ ≤ B₁ * (ν - κ) at h
    nlinarith only [h]
  exact ⟨W, κ, θ, B₁, rfl, rfl, hW, hκ, by linarith only [hκhalf], hκν', hκW, rfl,
    mul_nonneg hκ.le (by linarith only [hC]), hθ, le_max_left _ _, hright⟩

/-- The actual dependent tube geometry and central suppression pay every
coordinate edge with one threshold, slope cutoff and anchor floor.
Real end columns remain separate. -/
theorem exists_proxy_coordinate_edge_weighted_bound_displayed
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (central : LargeSlopeCentralSuppression G B) (base : CoupledFarThreshold G)
    {W κ a B₁ : ℝ} (hW : (1 : ℝ) / 2 < W) (hκ : 0 ≤ κ) (ha : 0 ≤ a)
    (hB₁ : 1 ≤ B₁) (hκW : κ * W = Real.pi / 2)
    (hgap : 1 + κ * (B₁ - 1) < central.precision * B₁) :
    ∃ (far : CoupledFarThreshold G) (M T : ℝ), M = max (admissibleTubeSlope m W (1 / 2)) central.slopeThreshold ∧ 0 < M ∧ 64 * W ≤ M ∧ 1 ≤ T ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (z : ℂ) (X₀ rate₀ a' : ℝ),
        PrecedingTubeAdmissible A p i hp →
        (A.test i).workingAnchor ≤ z.re →
        (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        T ≤ X₀ → 1 ≤ rate₀ → 0 ≤ a' → a' ≤ a →
        ((B.logarithm i (previousLevel p hp) z).re = X₀ - 1 ∨
          (B.logarithm i (previousLevel p hp) z).re = B₁ * X₀ ∨
          |(B.logarithm i (previousLevel p hp) z).im| = W) →
        ‖B.value i z‖ * Real.exp (stripWeight κ (X₀ - 1)
          (a' * Real.exp X₀ / rate₀) (B.logarithm i (previousLevel p hp) z)).re ≤ 1 := by
  obtain ⟨T, hT, hright⟩ := exists_full_right_edge_weight_bound hκ central.precision_positive
    ha hB₁ hgap ((1 : ℝ) / 2)
  let combined := combineCoupledFarThreshold base central.far
  obtain ⟨far, Mg, hMgEq, hMg, hMg64, hcombined, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible_displayed B Q combined (by linarith only [hW])
      (by norm_num : (0 : ℝ) < 1 / 2) hW
  let M := max Mg central.slopeThreshold
  refine ⟨far, M, T, by simp only [M, hMgEq], hMg.trans_le (le_max_left _ _), hMg64.trans (le_max_left _ _), hT,
    fun i u h => (combineCoupledFarThreshold_ready (hcombined i u h)).1, ?_⟩
  intro i hp z X₀ rate₀ a' hdep hanchor hstart hready hmargin hslope hheight
    hX₀ hrate₀ ha' ha'a hedge
  have hcoordinates := hgeometry i hp z hdep hstart hready hmargin
    ((le_max_left _ _).trans hslope) hheight
  have hcentralReady := (combineCoupledFarThreshold_ready (hcombined i z.re hready)).2
  have hbound := central.bound i hp z hcoordinates.2.2.2.1 hanchor hcentralReady
    ((le_max_right _ _).trans hslope)
  apply norm_mul_exp_le_one_of_weight_le hbound
  rcases hedge with hleft | hfull | hhorizontal
  · rw [stripWeight_re_left κ (X₀ - 1) (a' * Real.exp X₀ / rate₀) hleft]
    exact (Real.exp_pos _).le
  · exact hright X₀ rate₀ _ a' _ hX₀ hrate₀ ha' ha'a hfull hcoordinates.2.1
  · have hphase : |κ * (B.logarithm i (previousLevel p hp) z).im| = Real.pi / 2 := by
      rw [abs_mul, abs_of_nonneg hκ, hhorizontal, hκW]
    rw [stripWeight_re_horizontal (X₀ - 1) (a' * Real.exp X₀ / rate₀) hphase]
    exact (Real.exp_pos _).le

/-- One fixed amplitude, and every nonnegative contraction of it, gives
the actual raw fringe transfer with every source paid. Only closed-column
guards and weighted bounds on the five possible edge equations remain. -/
theorem exists_dependent_precedingFringe_paid_rectangle_transfer_displayed
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (base : CoupledFarThreshold G) {W : ℝ} (hW : Real.pi + 1 < W)
    (elow : ℝ) (helow : 0 < elow) (hepslow : ∀ i j, elow ≤ (A.test i).geometry.epsilon j) :
    ∃ K a : ℝ, a = rectangleAmplitude G.sourcePrecision elow (1 / 2) ∧ 0 < K ∧ 0 < a ∧
      ∃ (far : CoupledFarThreshold G) (M : ℝ), M = paidTransferSlope m W ∧ 0 < M ∧ 64 * W ≤ M ∧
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
        let amplitude := a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) z.re
        let U := connectedComponentIn
          (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) (z.re : ℂ)
        ∀ factor κ θ boundary : ℝ, 0 ≤ factor → factor ≤ 1 →
          0 < κ → κ ≤ 3 / 4 → θ < Real.pi / 2 →
          κ * (Real.pi + 1 / 2) ≤ θ → 0 ≤ boundary →
          (∀ w ∈ closure U,
            (w.re = left ∨ w.re = right ∨
              (B.logarithm i (previousLevel p hp) w).re = X₀ - 1 ∨
              (B.logarithm i (previousLevel p hp) w).re = B₁ * X₀ ∨
              |(B.logarithm i (previousLevel p hp) w).im| = W) →
            ‖B.value i w‖ * Real.exp (stripWeight κ (X₀ - 1) (factor * amplitude)
              (B.logarithm i (previousLevel p hp) w)).re ≤ boundary) →
          ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
            (boundary + K) *
              Real.exp (-(factor * amplitude * Real.sinh (κ / 2) * Real.cos θ)) := by
  have hWpos : 0 < W := by linarith [Real.pi_pos]
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalfW : (1 : ℝ) / 2 < W := by linarith [Real.pi_pos]
  obtain ⟨Kt, hKt, transfer, Mt, hMtEq, hMt, hMt64, hbase, htransfer⟩ :=
    exists_dependent_precedingFringe_raw_rectangle_transfer_displayed Q B base hW
  obtain ⟨a, haEq, ha, far, Mp, hMpEq, _, _, htransferReady, hpaid⟩ :=
    exists_preceding_rectangle_paid_sources_displayed Q B transfer hWpos hhalf hhalfW elow helow hepslow
  let M := max Mt Mp
  refine ⟨Kt * G.commonBound, a, haEq, mul_pos hKt G.commonBound_positive, ha, far, M,
    by simp only [M, hMtEq, hMpEq, paidTransferSlope],
    hMt.trans_le (le_max_left _ _), hMt64.trans (le_max_left _ _),
    fun i u h => hbase i u (htransferReady i u h), ?_⟩
  intro i sign hp z left right B₁ hz hdep hcolumn hB₁ hguards hwin
  dsimp only
  intro factor κ θ boundary hfactor hfactorOne hκ hκsmall hθ hκθ hboundary hfrontier
  let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
  let amplitude := a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) z.re
  let U := connectedComponentIn
    (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) (z.re : ℂ)
  have hleft := hguards left ⟨le_rfl, (hcolumn.1.trans hcolumn.2).le⟩
  have hpath : (A.test i).path.start < left :=
    (B.narrowing i).geometry.path_start.trans_lt hleft.1
  have hsource : ∀ side w, w ∈ U →
      w ∈ coupledDomain (B.narrowing i).geometry side p →
      ∀ q : Fin (G.packet i side).sourceCount,
        ‖Complex.exp (stripWeight κ (X₀ - 1) (factor * amplitude)
            (B.logarithm i (previousLevel p hp) w)) *
          ((G.packet i side).source q).value w‖ ≤ G.commonBound := by
    intro side w hw hside q
    have hrectangle : w ∈ precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W :=
      connectedComponentIn_subset _ _ hw
    obtain ⟨hstart, hready, hmargin, hslope⟩ :=
      hguards w.re ⟨hrectangle.2.1.1.le, hrectangle.2.1.2.le⟩
    have hpayment := (hpaid i side hp q left z.re κ w
      ((commonStart_le_narrowing (A.test i).geometry p (B.narrowing i)).trans_lt hleft.1) hleft.2.1 hcolumn.1.le
      hrectangle.2.1.1.le hκ.le hκsmall hside hdep hstart hready hmargin
      ((le_max_right _ _).trans hslope) hrectangle.2.2.1.le hrectangle.2.2.2.1.le).1
    apply norm_exp_weight_mul_proxy_source_le_commonBound B hside
    intro hactive
    have hcost : 0 ≤ G.sourcePrecision / 2 * ((G.packet i side).source q).cost w :=
      mul_nonneg (div_nonneg G.sourcePrecision_positive.le (by norm_num))
        (proxy_source_cost_positive B hside hactive).le
    have hlinear : (stripWeight κ (X₀ - 1) (factor * amplitude)
        (B.logarithm i (previousLevel p hp) w)).re =
        factor * (stripWeight κ (X₀ - 1) amplitude
          (B.logarithm i (previousLevel p hp) w)).re := by
      rw [stripWeight_re, stripWeight_re]
      ring
    rw [hlinear]
    exact (mul_le_mul_of_nonneg_left (hpayment hactive) hfactor).trans
      ((mul_le_mul_of_nonneg_right hfactorOne hcost).trans_eq (one_mul _))
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) ⟨sign, hz.1⟩
  have hA : 0 ≤ amplitude := div_nonneg
    (mul_nonneg ha.le (Real.exp_pos _).le) hrate.le
  have htransferGuards : ∀ u ∈ Icc left right,
      (B.narrowing i).geometry.commonStart < u ∧ transfer.threshold.Ready (A.test i).path u ∧
      (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
      Mt ≤ precedingSlope (A.test i).path p hp u := by
    intro u hu
    obtain ⟨hs, hr, hm, hσ⟩ := hguards u hu
    exact ⟨hs, htransferReady i u hr, hm, (le_max_left _ _).trans hσ⟩
  exact htransfer i sign hp z left right B₁ hz hdep hcolumn hB₁ htransferGuards hwin
    κ (factor * amplitude) θ G.commonBound boundary hκ (mul_nonneg hfactor hA)
    hθ hκθ G.commonBound_positive.le
    hboundary hsource hfrontier

/-- Fixed rectangle parameters transfer any paid real end columns to
the raw preceding fringe. Source and coordinate-edge payment, anchor
floors and the positive join-cost exponent are included in the result. -/
theorem exists_dependent_precedingFringe_real_column_transfer_displayed
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (central : LargeSlopeCentralSuppression G B) (base : CoupledFarThreshold G)
    (elow : ℝ) (helow : 0 < elow) (hepslow : ∀ i j, elow ≤ (A.test i).geometry.epsilon j) :
    ∃ W κ θ B₁ K a c : ℝ, κ = rectangleKappa Real.pi central.precision ∧ W = Real.pi / (2 * κ) ∧
      θ = κ * (Real.pi + 1 / 2) ∧ a = rectangleAmplitude G.sourcePrecision elow (1 / 2) ∧
      Real.pi + 1 < W ∧ 0 < κ ∧ κ ≤ 3 / 4 ∧ κ * W = Real.pi / 2 ∧
      0 ≤ θ ∧ θ < Real.pi / 2 ∧ 2 ≤ B₁ ∧ 0 < K ∧ 0 < a ∧ 0 < c ∧
      c = a * Real.sinh (κ / 2) * Real.cos θ ∧
      ∃ (far : CoupledFarThreshold G) (M : ℝ), M = columnTransferSlope m W central.slopeThreshold ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (z : ℂ) (left right : ℝ),
        z ∈ precedingFringeTargets B i sign hp →
        PrecedingTubeAdmissible A p i hp → z.re ∈ Ioo left right →
        (A.test i).workingAnchor ≤ left →
        (∀ u ∈ Icc left right, (B.narrowing i).geometry.commonStart < u ∧
          far.threshold.Ready (A.test i).path u ∧
          (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
          M ≤ precedingSlope (A.test i).path p hp u) →
        let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
        let amplitude := a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) z.re
        let U := connectedComponentIn
          (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) (z.re : ℂ)
        ∀ factor boundary : ℝ, 0 ≤ factor → factor ≤ 1 → 1 ≤ boundary →
          (∀ w ∈ closure U, (w.re = left ∨ w.re = right) →
            ‖B.value i w‖ * Real.exp (stripWeight κ (X₀ - 1) (factor * amplitude)
              (B.logarithm i (previousLevel p hp) w)).re ≤ boundary) →
          ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
            (boundary + K) * Real.exp
              (-(factor * c * (A.test i).path.joinCost (previousLevel p hp) z.re)) := by
  obtain ⟨W, κ, θ, B₁, hκEq, hWEq, hW, hκ, hκsmall, _, hκW, hθdef, hθnonneg, hθ, hB₁, hgap⟩ :=
    exists_rectangle_weight_parameters_displayed Real.pi_pos central.precision_positive
  have hhalfW : (1 : ℝ) / 2 < W := by linarith [Real.pi_pos]
  obtain ⟨K, a, haEq, hK, ha, transfer, Mt, hMtEq, hMt, hMt64, hbase, htransfer⟩ :=
    exists_dependent_precedingFringe_paid_rectangle_transfer_displayed Q B base hW elow helow hepslow
  obtain ⟨edges, Me, T, hMeEq, _, _, hT, htransferReady, hedge⟩ :=
    exists_proxy_coordinate_edge_weighted_bound_displayed Q B central transfer hhalfW hκ.le ha.le
      (by linarith only [hB₁]) hκW hgap
  let far := enlargeCoupledFarThreshold edges T
  let M := max Mt Me
  let c := a * Real.sinh (κ / 2) * Real.cos θ
  have hc : 0 < c := mul_pos (mul_pos ha (Real.sinh_pos_iff.mpr
    (div_pos hκ (by norm_num))))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩)
  refine ⟨W, κ, θ, B₁, K, a, c, hκEq, hWEq, hθdef, haEq, hW, hκ, hκsmall, hκW, hθnonneg, hθ, hB₁,
    hK, ha, hc, rfl, far, M, by simp only [M, hMtEq, hMeEq, columnTransferSlope], hMt.trans_le (le_max_left _ _),
    hMt64.trans (le_max_left _ _),
    fun i u h => hbase i u (htransferReady i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i sign hp z left right hz hdep hcolumn hanchor hguards
  dsimp only
  intro factor boundary hfactor hfactorOne hboundary hcolumns
  let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
  let amplitude := a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) z.re
  let U := connectedComponentIn
    (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) (z.re : ℂ)
  have hlr : left < right := hcolumn.1.trans hcolumn.2
  have htarget := hguards z.re ⟨hcolumn.1.le, hcolumn.2.le⟩
  have hX₀ : T ≤ X₀ := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (previousLevel p hp)
    have h := raiseComparisonThreshold_level htarget.2.1 he
    rwa [hexpr] at h
  have hrate₀ : 1 ≤ (A.test i).path.rate (previousLevel p hp) z.re := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons (previousLevel p hp)
    have h := raiseComparisonThreshold_level htarget.2.1 he
    rw [hexpr] at h
    exact hT.trans h
  have htransferGuards : ∀ u ∈ Icc left right,
      (B.narrowing i).geometry.commonStart < u ∧ transfer.threshold.Ready (A.test i).path u ∧
      (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
      Mt ≤ precedingSlope (A.test i).path p hp u := by
    intro u hu
    obtain ⟨hs, hr, hm, hσ⟩ := hguards u hu
    exact ⟨hs, htransferReady i u (raiseComparisonThreshold_ready_base hr), hm,
      (le_max_left _ _).trans hσ⟩
  have hfrontier : ∀ w ∈ closure U,
      (w.re = left ∨ w.re = right ∨
        (B.logarithm i (previousLevel p hp) w).re = X₀ - 1 ∨
        (B.logarithm i (previousLevel p hp) w).re = B₁ * X₀ ∨
        |(B.logarithm i (previousLevel p hp) w).im| = W) →
      ‖B.value i w‖ * Real.exp (stripWeight κ (X₀ - 1) (factor * amplitude)
        (B.logarithm i (previousLevel p hp) w)).re ≤ boundary := by
    intro w hw hequation
    rcases hequation with hleft | hright | hcoordinate
    · exact hcolumns w hw (Or.inl hleft)
    · exact hcolumns w hw (Or.inr hright)
    · have hclosure : w ∈ closure
          (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) :=
        closure_mono (connectedComponentIn_subset _ _) hw
      obtain ⟨hcol, hproduct, _⟩ := closure_precedingTubeRectangle_bounds B hp hclosure
      rw [closure_Ioo hlr.ne] at hcol
      obtain ⟨hstart, hready, hmargin, hslope⟩ := hguards w.re hcol
      have hrate := (B.narrowing i).geometry.rates_positive true (previousLevel p hp) w.re
        (by rwa [(B.narrowing i).geometry.common_start])
      have hheight := (le_div_iff₀ hrate).mpr hproduct
      have hcoeff : factor * a ≤ a :=
        (mul_le_mul_of_nonneg_right hfactorOne ha.le).trans_eq (one_mul _)
      have hbound := hedge i hp w X₀ ((A.test i).path.rate (previousLevel p hp) z.re)
        (factor * a) hdep (hanchor.trans hcol.1) hstart
        (raiseComparisonThreshold_ready_base hready) hmargin
        ((le_max_right _ _).trans hslope) hheight hX₀ hrate₀
        (mul_nonneg hfactor ha.le) hcoeff hcoordinate
      have hamplitude : (factor * a) * Real.exp X₀ /
          (A.test i).path.rate (previousLevel p hp) z.re = factor * amplitude := by
        dsimp only [amplitude]
        ring
      rw [hamplitude] at hbound
      exact hbound.trans hboundary
  have hbound := htransfer i sign hp z left right B₁ hz hdep hcolumn hB₁ htransferGuards
    ((sub_le_self _ R.backstep_nonnegative).trans hanchor)
    factor κ θ boundary hfactor hfactorOne hκ hκsmall hθ hθdef.symm.le
    (zero_le_one.trans hboundary) hfrontier
  have hexponent : factor * amplitude * Real.sinh (κ / 2) * Real.cos θ =
      factor * c * (A.test i).path.joinCost (previousLevel p hp) z.re := by
    dsimp only [amplitude, c, X₀, FreePath.joinCost, FreePath.scale]
    ring
  rw [hexponent] at hbound
  exact hbound

#print axioms exists_rectangle_weight_parameters_displayed
#print axioms exists_proxy_coordinate_edge_weighted_bound_displayed
#print axioms exists_dependent_precedingFringe_paid_rectangle_transfer_displayed
#print axioms exists_dependent_precedingFringe_real_column_transfer_displayed

end Hilbert16.CleanRoom
