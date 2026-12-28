import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
import Hilbert16.PackageProofs.WideRectangleUpgrade.AdmissibleTubeGeometry
import Hilbert16.PackageProofs.WideRectangleUpgrade.CoupledWindows
import Hilbert16.PackageProofs.WideRectangleUpgrade.OuterPacket
import Hilbert16.PackageProofs.WideRectangleUpgrade.StoppedRectangle
import Hilbert16.Separation.ClockValue
/-!
# Uniform suppression through the preceding transition

The original family control constructs the stopped columns, their common
margin and every closed-window guard. The continuation rule admits free
preceding nodes; the band estimates handle dependent ones. The stopped
rectangle estimate and bounded-slope estimate then share one positive
constant, precision and numerical threshold on the whole preceding fringe.
Source: 03-separation.tex:901–942,959–1058,1396–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Set Hilbert16.Blueprint
open Hilbert16.PackageProofs.SourceRatios
  (combineCoupledFarThreshold combineCoupledFarThreshold_ready)
open Hilbert16.PackageProofs.BoundedSlopeSuppression (rate_pos_of_proxy_mem)
open Hilbert16.Separation (withFarPosition withFarPosition_ready)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- All preceding-fringe targets beyond one common anchor margin have a
uniform exponential bound in the actual preceding join cost. The real
columns and admissibility are constructed from the original data. -/
theorem exists_preceding_transition_upgrade_parameters
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (boundedFringe : ∀ M : ℝ, 0 < M → ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∃ H : CoupledFarThreshold G,
        ∀ i sign (hp : 0 < p.val) z, z ∈ precedingFringeTargets B i sign hp →
          (A.test i).workingAnchor ≤ z.re → H.threshold.Ready (A.test i).path z.re →
          precedingSlope (A.test i).path p hp z.re ≤ M →
          ‖B.value i z‖ ≤ K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp) z.re))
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
    (hstart : ∀ i, (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor)
    (hrule : ∀ (i : ι) (hp : 0 < p.val) (t : Fin k),
      F.freeNode t = previousLevel p hp →
      ∃ (seq : FlagSequence F) (q : ℕ) (backstep : ℝ) (tuning : Fin k → ℝ),
        FreeNodeRule seq q (A.test i).path backstep tuning t) :
    ∃ K c margin : ℝ, 0 < K ∧ 0 < c ∧ 0 ≤ margin ∧
      ∃ far : CoupledFarThreshold G,
      ∀ i sign (hp : 0 < p.val) z, z ∈ precedingFringeTargets B i sign hp →
        (A.test i).workingAnchor + margin ≤ z.re →
        far.threshold.Ready (A.test i).path z.re →
        ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
          K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp) z.re) := by
  obtain ⟨Kr, cr, W, B₁, μ, hKr, hcr, _, hB₁, hμ, _, rectangleFar, _, hrectangle⟩ :=
    exists_dependent_stopped_rectangle_suppression Q B boundedCentral
      precision slopeThreshold hprecision centralFar centralBound Q.far
  obtain ⟨M, margin, hM, hmargin, windowFar, position, hwindowReady, hwindow⟩ :=
    exists_coupled_stopped_reference_windows Q B hstart rectangleFar hμ hB₁
  obtain ⟨Kb, cb, hKb, hcb, boundedFar, hbounded⟩ :=
    exists_bounded_slope_raw_suppression B boundedFringe hM
  let far := withFarPosition (combineCoupledFarThreshold windowFar boundedFar) position
  refine ⟨max Kr Kb, min cr cb, margin, hKr.trans_le (le_max_left _ _),
    lt_min hcr hcb, hmargin, far, ?_⟩
  intro i sign hp z hz hanchor hreadyPosition
  have hanchorBase : (A.test i).workingAnchor ≤ z.re :=
    (le_add_of_nonneg_right hmargin).trans hanchor
  have hstartz : (A.test i).path.start < z.re :=
    lt_of_le_of_lt (A.test i).geometry.path_start
      ((A.test i).commonStart_lt_workingAnchor.trans_le hanchorBase)
  have hready := (withFarPosition_ready hreadyPosition).1
  have hposition : position ≤ z.re := (withFarPosition_ready hreadyPosition).2 hstartz
  have hcost : 0 ≤ (A.test i).path.joinCost (previousLevel p hp) z.re :=
    div_nonneg (Real.exp_pos _).le (rate_pos_of_proxy_mem B (previousLevel p hp) ⟨sign, hz.1⟩).le
  have hrelax {d : ℝ} (hd : min cr cb ≤ d) :
      Real.exp (-d * (A.test i).path.joinCost (previousLevel p hp) z.re) ≤
        Real.exp (-min cr cb * (A.test i).path.joinCost (previousLevel p hp) z.re) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd) hcost]
  by_cases hslope : precedingSlope (A.test i).path p hp z.re ≤ M
  · have hbound := hbounded i sign hp z hz hanchorBase
      (combineCoupledFarThreshold_ready hready).2 hslope
    exact hbound.trans ((mul_le_mul_of_nonneg_left (hrelax (min_le_right cr cb)) hKb.le).trans
      (mul_le_mul_of_nonneg_right (le_max_right Kr Kb) (Real.exp_pos _).le))
  · have hadmissible : PrecedingTubeAdmissible A p i hp := by
      by_cases hfree : previousLevel p hp ∈ Set.range F.freeNode
      · obtain ⟨t, ht⟩ := hfree
        obtain ⟨seq, q, backstep, tuning, hselected⟩ := hrule i hp t ht
        exact Or.inr ⟨t, seq, q, backstep, tuning, ht, hselected⟩
      · exact Or.inl hfree
    obtain ⟨left, right, hleftAnchor, hleft, hright, hleftReference, hclosed, hstop⟩ :=
      hwindow i hp z hanchor hposition (le_of_not_ge hslope)
    have hguards : ∀ u ∈ Icc left right,
        (B.narrowing i).geometry.commonStart < u ∧
        rectangleFar.threshold.Ready (A.test i).path u ∧
        (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
        μ ≤ precedingSlope (A.test i).path p hp u := by
      intro u hu
      obtain ⟨hs, hr, hm, hσ, _⟩ := hclosed u hu
      exact ⟨hs, hwindowReady i u hr, hm, hσ⟩
    have hexit : precedingSlope (A.test i).path p hp right = μ ∨
        B₁ * (A.test i).path.referenceLog (previousLevel p hp) z.re + 1 ≤
          (A.test i).path.referenceLog (previousLevel p hp) right := by
      rcases hstop with hσ | hreference
      · exact Or.inl hσ
      · exact Or.inr hreference.ge
    have hbound := hrectangle i sign hp z left right hz hadmissible
      ⟨hleft, hright⟩ hleftAnchor hguards hleftReference.le hexit
    exact hbound.trans ((mul_le_mul_of_nonneg_left (hrelax (min_le_left cr cb)) hKr.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left Kr Kb) (Real.exp_pos _).le))

end Hilbert16.PackageProofs.WideRectangleUpgrade
