import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
import Hilbert16.PackageProofs.WideRectangleUpgrade.AdmissibleTubeGeometry
import Hilbert16.PackageProofs.WideRectangleUpgrade.RateTransport
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectangleEdges
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectanglePayment
import Hilbert16.PackageProofs.WideRectangleUpgrade.StripWeight
/-!
Bounded positive slope intervals pay the rectangle weight after a fixed
positive contraction of its amplitude. Geometry and its slope cutoff are
chosen before the interval. The subsequent suppression and rate-transport
estimates only strengthen the numerical threshold.
Source: §3, lines 1039–1043.
-/

open Set Hilbert16.Blueprint
open scoped Topology

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Hilbert16.PackageProofs.SourceRatios
  (combineCoupledFarThreshold combineCoupledFarThreshold_ready)
open Hilbert16.PackageProofs.BoundedSlopeSuppression (rate_pos_of_proxy_mem)

/-- Absolute proxy error of one half converts the transported weight
envelope to the original reference scale divided by the actual local rate. -/
theorem stripWeight_re_le_reference_cost {κ X₀ a rate₀ rate F : ℝ} {z : ℂ}
    (hκ : 0 ≤ κ) (hκsmall : κ ≤ 3 / 4) (ha : 0 ≤ a)
    (hrate₀ : 0 < rate₀) (hrate : 0 < rate) (hx : X₀ - 1 ≤ z.re)
    (herror : |z.re - F| ≤ 1 / 2)
    (htransport : rate ≤ rate₀ * Real.exp ((1 : ℝ) / 4 * (z.re - X₀) + 5 / 8)) :
    (stripWeight κ (X₀ - 1) (a * Real.exp X₀ / rate₀) z).re ≤
      (a / 2 * Real.exp ((17 : ℝ) / 8)) * (Real.exp F / rate) := by
  have hw : (stripWeight κ (X₀ - 1) (a * Real.exp X₀ / rate₀) z).re ≤
      (a / 2 * Real.exp ((13 : ℝ) / 8)) * (Real.exp z.re / rate) := by
    simpa only [show (1 : ℝ) + 5 / 8 = 13 / 8 by norm_num] using
      (stripWeight_re_le_rate_envelope (η := (1 : ℝ) / 4) (slack := (5 : ℝ) / 8)
        hκ (by norm_num) (by linarith only [hκsmall]) ha hrate₀ hrate hx htransport)
  have hexp : Real.exp z.re ≤ Real.exp ((1 : ℝ) / 2) * Real.exp F := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp herror).2])
  calc
    _ ≤ (a / 2 * Real.exp ((13 : ℝ) / 8)) * (Real.exp z.re / rate) := hw
    _ ≤ (a / 2 * Real.exp ((13 : ℝ) / 8)) *
        (Real.exp ((1 : ℝ) / 2) * Real.exp F / rate) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp hrate.le)
        (mul_nonneg (div_nonneg ha (by norm_num)) (Real.exp_pos _).le)
    _ = (a / 2 * Real.exp ((17 : ℝ) / 8)) * (Real.exp F / rate) := by
      rw [show (17 : ℝ) / 8 = 13 / 8 + 1 / 2 by norm_num, Real.exp_add]
      ring

/-- A positive contraction makes the common envelope coefficient no
larger than any prescribed positive suppression precision. -/
theorem exists_positive_rectangle_weight_contraction {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ factor : ℝ, 0 < factor ∧ factor ≤ 1 ∧
      (factor * a / 2 * Real.exp ((17 : ℝ) / 8)) ≤ c := by
  let factor := min 1 (2 * c / (a * Real.exp ((17 : ℝ) / 8)))
  have hden : 0 < a * Real.exp ((17 : ℝ) / 8) := mul_pos ha (Real.exp_pos _)
  have hfactor : 0 < factor := lt_min zero_lt_one (div_pos (by linarith only [hc]) hden)
  have hbudget := (le_div_iff₀ hden).mp
    (min_le_right 1 (2 * c / (a * Real.exp ((17 : ℝ) / 8))))
  refine ⟨factor, hfactor, min_le_left _ _, ?_⟩
  change factor * (a * Real.exp ((17 : ℝ) / 8)) ≤ 2 * c at hbudget
  nlinarith only [hbudget]

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Geometry and its slope cutoff precede the bounded positive slope
interval. For each interval a positive amplitude contraction pays every
actual tube point by central suppression with a common weighted bound. -/
theorem exists_bounded_slope_rectangle_weight_payment
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (boundedCentral : ∀ low high : ℝ, 0 < low → low ≤ high → ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∃ H : CoupledFarThreshold G,
        ∀ i (hp : 0 < p.val) z, z ∈ centralCoupledTargets B i →
          (A.test i).workingAnchor ≤ z.re → H.threshold.Ready (A.test i).path z.re →
          low ≤ precedingSlope (A.test i).path p hp z.re →
          precedingSlope (A.test i).path p hp z.re ≤ high →
          ‖B.value i z‖ ≤ K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp) z.re)) (base : CoupledFarThreshold G)
    {W a : ℝ} (hW : (1 : ℝ) / 2 < W) (ha : 0 < a) :
    ∃ (geometry : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, geometry.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ low high : ℝ, 0 < low → low ≤ high →
        ∃ K factor : ℝ, 0 < K ∧ 0 < factor ∧ factor ≤ 1 ∧
        ∃ far : CoupledFarThreshold G,
          (∀ i u, far.threshold.Ready (A.test i).path u →
            geometry.threshold.Ready (A.test i).path u) ∧
          ∀ (i : ι) (hp : 0 < p.val) (t u₀ κ : ℝ) (z : ℂ),
            (A.test i).geometry.commonStart < t → far.threshold.Ready (A.test i).path t →
            t ≤ u₀ → t ≤ z.re → 0 ≤ κ → κ ≤ 3 / 4 →
            PrecedingTubeAdmissible A p i hp →
            (A.test i).workingAnchor ≤ z.re →
            (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
            (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
            M ≤ precedingSlope (A.test i).path p hp z.re →
            low ≤ precedingSlope (A.test i).path p hp z.re →
            precedingSlope (A.test i).path p hp z.re ≤ high →
            |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
            let X₀ := (A.test i).path.referenceLog (previousLevel p hp) u₀
            X₀ - 1 ≤ (B.logarithm i (previousLevel p hp) z).re →
            ‖B.value i z‖ * Real.exp (stripWeight κ (X₀ - 1)
              ((factor * a) * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) u₀)
              (B.logarithm i (previousLevel p hp) z)).re ≤ K := by
  obtain ⟨geometry, M, hM, hM64, hbase, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible B Q base (by linarith only [hW])
      (by norm_num : (0 : ℝ) < 1 / 2) hW
  refine ⟨geometry, M, hM, hM64, hbase, ?_⟩
  intro low high hlow hinterval
  obtain ⟨K, c, hK, hc, boundFar, hbound⟩ := boundedCentral low high hlow hinterval
  obtain ⟨factor, hfactor, hfactorOne, hfactorBudget⟩ :=
    exists_positive_rectangle_weight_contraction ha hc
  let combined := combineCoupledFarThreshold geometry boundFar
  obtain ⟨far, hcombined, htransport⟩ :=
    exists_coupled_rectangle_rate_transport_threshold combined (η := (1 : ℝ) / 4) (by norm_num)
  have hgeometryReady : ∀ i u, far.threshold.Ready (A.test i).path u →
      geometry.threshold.Ready (A.test i).path u :=
    fun i u h => (combineCoupledFarThreshold_ready (hcombined i u h)).1
  refine ⟨K, factor, hK, hfactor, hfactorOne, far, hgeometryReady, ?_⟩
  intro i hp t u₀ κ z ht hreadyt htu₀ htz hκ hκsmall hdep hanchor hstart hready
    hmargin hslope hlowSlope hhighSlope hheight
  dsimp only
  intro hx
  have hcoordinates := hgeometry i hp z hdep hstart (hgeometryReady i z.re hready)
    hmargin hslope hheight
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) hcoordinates.1
  have hrate₀ := (A.test i).geometry.rates_positive true (previousLevel p hp) u₀
    ((far.room_ready i t ht hreadyt true (previousLevel p hp)).trans_le htu₀)
  have herror : |(A.test i).path.referenceLog (previousLevel p hp) z.re -
      (B.logarithm i (previousLevel p hp) z).re| ≤ 1 / 2 := by
    rw [abs_sub_comm]
    exact hcoordinates.2.1
  have hrateTransport := htransport i t ht hreadyt (previousLevel p hp) u₀ z.re
    ((A.test i).path.referenceLog (previousLevel p hp) u₀)
    (B.logarithm i (previousLevel p hp) z).re 0 ((1 : ℝ) / 2)
    htu₀ htz hx (by simp) herror
  have htransportNormalized : (A.test i).path.rate (previousLevel p hp) z.re ≤
      (A.test i).path.rate (previousLevel p hp) u₀ * Real.exp
        ((1 : ℝ) / 4 * ((B.logarithm i (previousLevel p hp) z).re -
          (A.test i).path.referenceLog (previousLevel p hp) u₀) + 5 / 8) := by
    simpa only [show (1 : ℝ) / 4 * (2 + 0 + 1 / 2) = 5 / 8 by norm_num] using hrateTransport
  have hweight := stripWeight_re_le_reference_cost hκ hκsmall (mul_nonneg hfactor.le ha.le)
    hrate₀ hrate hx hcoordinates.2.1 htransportNormalized
  have hcost : 0 ≤ (A.test i).path.joinCost (previousLevel p hp) z.re :=
    div_nonneg (Real.exp_pos _).le hrate.le
  have hpayment := hweight.trans (mul_le_mul_of_nonneg_right hfactorBudget hcost)
  change _ ≤ c * (A.test i).path.joinCost (previousLevel p hp) z.re at hpayment
  have hboundReady := (combineCoupledFarThreshold_ready (hcombined i z.re hready)).2
  have hvalue := hbound i hp z hcoordinates.2.2.2.1 hanchor hboundReady hlowSlope hhighSlope
  calc
    _ ≤ (K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp) z.re)) *
        Real.exp (stripWeight κ
          ((A.test i).path.referenceLog (previousLevel p hp) u₀ - 1)
          ((factor * a) * Real.exp ((A.test i).path.referenceLog (previousLevel p hp) u₀) /
            (A.test i).path.rate (previousLevel p hp) u₀)
          (B.logarithm i (previousLevel p hp) z)).re :=
      mul_le_mul_of_nonneg_right hvalue (Real.exp_pos _).le
    _ = K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp) z.re +
        (stripWeight κ
          ((A.test i).path.referenceLog (previousLevel p hp) u₀ - 1)
          ((factor * a) * Real.exp ((A.test i).path.referenceLog (previousLevel p hp) u₀) /
            (A.test i).path.rate (previousLevel p hp) u₀)
          (B.logarithm i (previousLevel p hp) z)).re) := by rw [Real.exp_add]; ring
    _ ≤ K := (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (by linarith only [hpayment])) hK.le).trans_eq (mul_one _)

end Hilbert16.PackageProofs.WideRectangleUpgrade
