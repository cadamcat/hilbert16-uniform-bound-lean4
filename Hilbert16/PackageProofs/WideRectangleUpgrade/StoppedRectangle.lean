import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
import Hilbert16.PackageProofs.WideRectangleUpgrade.AdmissibleTubeGeometry
import Hilbert16.PackageProofs.WideRectangleUpgrade.RealColumnTransfer
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectangleComponent
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectangleFrontier
import Hilbert16.PackageProofs.WideRectangleUpgrade.StoppedColumnPayment
import Hilbert16.PackageProofs.WideRectangleUpgrade.StripWeight
/-!
Suppression on a stopped dependent preceding rectangle. Reference-value
slack excludes the left column and a full right column; bounded-slope
suppression pays a right slope stop. Source and coordinate-edge estimates
are already included in the raw fringe transfer.
Source: §3, lines 959–1058.
-/

open Set Hilbert16.Blueprint
open scoped Topology

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Hilbert16.PackageProofs.SourceRatios
  (combineCoupledFarThreshold combineCoupledFarThreshold_ready)
open Hilbert16.PackageProofs.HolomorphicProxies
  (enlargeCoupledFarThreshold raiseComparisonThreshold_ready_base raiseComparisonThreshold_level)
open Hilbert16.PackageProofs.BoundedSlopeSuppression (rate_pos_of_proxy_mem)
open Hilbert16.PackageProofs.WeightedMaximum (proxy_source_cost_positive)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Original reference slack and either a right slope stop or a reference
exit suffice for actual raw fringe suppression. Only the finite columns
and their closed admission guards remain as inputs. -/
theorem exists_dependent_stopped_rectangle_suppression
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (boundedCentral : ∀ low high : ℝ, 0 < low → low ≤ high → ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∃ H : CoupledFarThreshold G,
        ∀ i (hp : 0 < p.val) z, z ∈ centralCoupledTargets B i →
          (A.test i).workingAnchor ≤ z.re → H.threshold.Ready (A.test i).path z.re →
          low ≤ precedingSlope (A.test i).path p hp z.re →
          precedingSlope (A.test i).path p hp z.re ≤ high →
          ‖B.value i z‖ ≤ K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp) z.re)) (precision slopeThreshold : ℝ) (hprecision : 0 < precision)
    (centralFar : CoupledFarThreshold G)
    (centralBound : ∀ i (hp : 0 < p.val) z, z ∈ centralCoupledTargets B i →
      (A.test i).workingAnchor ≤ z.re → centralFar.threshold.Ready (A.test i).path z.re →
      slopeThreshold ≤ precedingSlope (A.test i).path p hp z.re →
      ‖B.value i z‖ ≤ Real.exp
        (-Real.exp (precision * (A.test i).path.referenceLog (previousLevel p hp) z.re)))
    (base : CoupledFarThreshold G) :
    ∃ K c W B₁ μ : ℝ, 0 < K ∧ 0 < c ∧ A.commonBound + 1 < W ∧
      2 ≤ B₁ ∧ 0 < μ ∧ 64 * W ≤ μ ∧ ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (z : ℂ) (left right : ℝ),
        z ∈ precedingFringeTargets B i sign hp →
        PrecedingTubeAdmissible A p i hp → z.re ∈ Ioo left right →
        (A.test i).workingAnchor ≤ left →
        (∀ u ∈ Icc left right, (B.narrowing i).geometry.commonStart < u ∧
          far.threshold.Ready (A.test i).path u ∧
          (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
          μ ≤ precedingSlope (A.test i).path p hp u) →
        let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
        (A.test i).path.referenceLog (previousLevel p hp) left ≤ X₀ - 2 →
        (precedingSlope (A.test i).path p hp right = μ ∨
          B₁ * X₀ + 1 ≤ (A.test i).path.referenceLog (previousLevel p hp) right) →
        ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
          K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp) z.re) := by
  obtain ⟨W, κ, θ, B₁, Kt, a, ct, hW, hκ, hκsmall, _, _, _, hB₁, hKt, ha, hct, _,
      transfer, Mt, hMt, hMt64, hbase, htransfer⟩ :=
    exists_dependent_precedingFringe_real_column_transfer Q B precision slopeThreshold hprecision centralFar centralBound base
  have hhalfW : (1 : ℝ) / 2 < W := by linarith [A.commonBound_positive]
  obtain ⟨geometry, Mg, _, _, htransferReady, hinterval⟩ :=
    exists_bounded_slope_rectangle_weight_payment Q B boundedCentral transfer hhalfW ha
  obtain ⟨exclusion, Mex, _, _, _, hexclusion⟩ :=
    exists_preceding_tube_geometry_of_admissible B Q geometry (by linarith only [hhalfW])
      (by norm_num : (0 : ℝ) < 1 / 2) hhalfW
  let μ := max Mt (max Mg Mex)
  have hMtμ : Mt ≤ μ := le_max_left _ _
  have hMgμ : Mg ≤ μ := (le_max_left _ _).trans (le_max_right _ _)
  have hMexμ : Mex ≤ μ := (le_max_right _ _).trans (le_max_right _ _)
  have hμ : 0 < μ := hMt.trans_le hMtμ
  obtain ⟨Kb, factor, hKb, hfactor, hfactorOne, stop, hgeometryReady, hpayment⟩ :=
    hinterval μ μ hμ le_rfl
  let far := combineCoupledFarThreshold stop exclusion
  have hstopReady : ∀ i u, far.threshold.Ready (A.test i).path u →
      stop.threshold.Ready (A.test i).path u :=
    fun _ _ h => (combineCoupledFarThreshold_ready h).1
  have hexclusionReady : ∀ i u, far.threshold.Ready (A.test i).path u →
      exclusion.threshold.Ready (A.test i).path u :=
    fun _ _ h => (combineCoupledFarThreshold_ready h).2
  have hreadyTransfer : ∀ i u, far.threshold.Ready (A.test i).path u →
      transfer.threshold.Ready (A.test i).path u :=
    fun i u h => htransferReady i u (hgeometryReady i u (hstopReady i u h))
  let boundary := max 1 Kb
  refine ⟨boundary + Kt, factor * ct, W, B₁, μ,
    add_pos (zero_lt_one.trans_le (le_max_left _ _)) hKt,
    mul_pos hfactor hct, hW, hB₁, hμ, hMt64.trans hMtμ, far,
    fun i u h => hbase i u (hreadyTransfer i u h), ?_⟩
  intro i sign hp z left right hz hdep hcolumn hanchor hguards
  dsimp only
  intro hleftReference hrightExit
  let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
  let amplitude := a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) z.re
  let U := connectedComponentIn
    (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) (z.re : ℂ)
  have hlr : left < right := hcolumn.1.trans hcolumn.2
  have hleft := hguards left ⟨le_rfl, hlr.le⟩
  have hcommonLeft : (A.test i).geometry.commonStart < left :=
    (A.test i).geometry.commonStart_lt_of_mem_coupledDomain ((B.narrowing i).coupled_subset sign
      (real_mem_coupled_domain (B.narrowing i).geometry sign p left hleft.1))
  have hcolumns : ∀ w ∈ closure U, (w.re = left ∨ w.re = right) →
      ‖B.value i w‖ * Real.exp (stripWeight κ (X₀ - 1) (factor * amplitude)
        (B.logarithm i (previousLevel p hp) w)).re ≤ boundary := by
    intro w hw hequation
    have hclosure : w ∈ closure
        (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) :=
      closure_mono (connectedComponentIn_subset _ _) hw
    obtain ⟨hcol, hproduct, hXleft, hXright, _⟩ :=
      closure_precedingTubeRectangle_bounds B hp hclosure
    rw [closure_Ioo hlr.ne] at hcol
    obtain ⟨hstart, hready, hmargin, hslope⟩ := hguards w.re hcol
    have hrate := (B.narrowing i).geometry.rates_positive true (previousLevel p hp) w.re
      (by rwa [(B.narrowing i).geometry.common_start])
    have hheight := (le_div_iff₀ hrate).mpr hproduct
    have hcoordinates := hexclusion i hp w hdep hstart (hexclusionReady i w.re hready)
      hmargin (hMexμ.trans hslope) hheight
    rcases hequation with hleftEq | hrightEq
    · have hupper := (abs_le.mp hcoordinates.2.1).2
      rw [hleftEq] at hupper
      exfalso
      linarith only [hupper, hXleft, hleftReference]
    · rcases hrightExit with hstop | hreference
      · have hstopSlope : precedingSlope (A.test i).path p hp w.re = μ := by
          rw [hrightEq]
          exact hstop
        have hbound := hpayment i hp left z.re κ w hcommonLeft (hstopReady i left hleft.2.1)
          hcolumn.1.le hcol.1 hκ.le hκsmall hdep (hanchor.trans hcol.1) hstart
          (hstopReady i w.re hready) hmargin (hMgμ.trans hslope)
          hstopSlope.ge hstopSlope.le hheight hXleft
        have hamplitude : (factor * a) * Real.exp X₀ /
            (A.test i).path.rate (previousLevel p hp) z.re = factor * amplitude := by
          dsimp only [amplitude]
          ring
        rw [hamplitude] at hbound
        exact hbound.trans (le_max_right _ _)
      · have hlower := (abs_le.mp hcoordinates.2.1).1
        rw [hrightEq] at hlower
        exfalso
        linarith only [hlower, hXright, hreference]
  have htransferGuards : ∀ u ∈ Icc left right,
      (B.narrowing i).geometry.commonStart < u ∧ transfer.threshold.Ready (A.test i).path u ∧
      (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
      Mt ≤ precedingSlope (A.test i).path p hp u := by
    intro u hu
    obtain ⟨hs, hr, hm, hσ⟩ := hguards u hu
    exact ⟨hs, hreadyTransfer i u hr, hm, hMtμ.trans hσ⟩
  simpa only [neg_mul] using htransfer i sign hp z left right hz hdep hcolumn hanchor htransferGuards
    factor boundary hfactor.le hfactorOne (le_max_left _ _) hcolumns

end Hilbert16.PackageProofs.WideRectangleUpgrade
