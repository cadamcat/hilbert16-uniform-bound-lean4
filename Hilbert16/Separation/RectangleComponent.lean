import Mathlib.Analysis.Convex.PathConnected
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.FreeScaleTaylor
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.Pending.AdmissibleTubeGeometry
import Hilbert16.Separation.PrecedingTubeAdmissible
import Hilbert16.Separation.TubeGeometry
/-!
Preceding-fringe targets connect to their real anchors inside the actual
wide-rectangle pullback. Vertical segments preserve real-column restrictions
and stay in the preceding-rate tube. Connected components therefore select
the targets without an injectivity assumption on the logarithmic coordinate.
Source: §3, lines 959–981.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The preceding-coordinate rectangle is pulled back inside its physical
rate-scaled tube and a prescribed set of real columns. -/
def precedingTubeRectangle (B : CoupledProxyFamily G) (i : ι) (hp : 0 < p.val)
    (columns : Set ℝ) (X₀ B₁ W : ℝ) : Set ℂ :=
  {z | z ∈ B.domain i ∧ z.re ∈ columns ∧
    |z.im| < 2 * W / (A.test i).path.rate (previousLevel p hp) z.re ∧
    X₀ - 1 < (B.logarithm i (previousLevel p hp) z).re ∧
    (B.logarithm i (previousLevel p hp) z).re < B₁ * X₀ ∧
    |(B.logarithm i (previousLevel p hp) z).im| < W}

/-- Absolute coordinate errors place an entire inward vertical segment
in the rectangle pullback at its real anchor. -/
theorem vertical_segment_subset_precedingTubeRectangle (B : CoupledProxyFamily G)
    {i : ι} (hp : 0 < p.val) {z : ℂ} {columns : Set ℝ} {X₀ B₁ W ε : ℝ}
    (hcolumn : z.re ∈ columns) (hX₀ : 1 ≤ X₀) (hB₁ : 2 ≤ B₁)
    (hε : 0 ≤ ε) (hεone : ε < 1) (hW : Real.pi + ε < W)
    (hrate : 0 < (A.test i).path.rate (previousLevel p hp) z.re)
    (hheight : |z.im| * (A.test i).path.rate (previousLevel p hp) z.re ≤ Real.pi)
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
    have hA := Real.pi_pos
    linarith only [hscaled, hW, hε, hA]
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

/-- A vertical segment inside the pullback puts its target in the same
connected component as its real anchor. -/
theorem mem_precedingTubeRectangle_component_of_segment (B : CoupledProxyFamily G)
    {i : ι} (hp : 0 < p.val) {z : ℂ} {columns : Set ℝ} {X₀ B₁ W : ℝ}
    (hsegment : segment ℝ (z.re : ℂ) z ⊆
      precedingTubeRectangle B i hp columns X₀ B₁ W) :
    z ∈ connectedComponentIn (precedingTubeRectangle B i hp columns X₀ B₁ W) (z.re : ℂ) :=
  ((convex_segment (z.re : ℂ) z).isPreconnected.subset_connectedComponentIn
    (left_mem_segment ℝ (z.re : ℂ) z) hsegment) (right_mem_segment ℝ (z.re : ℂ) z)

/-- A single permitted threshold and slope cutoff put every admissible
preceding-fringe target in the selected component of the actual rectangle.
Its whole segment to the real anchor is central for the current coordinate.
The original Taylor start margin is retained explicitly. -/
theorem exists_dependent_precedingFringe_rectangle_component (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W : ℝ}
    (hW : Real.pi + 1 < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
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
  obtain ⟨errFar, herrBase, herrProp⟩ :=
    exists_coupled_threshold_error_and_height base (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨geometry, M, hM, hM64, hbase, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible B Q errFar hWpos
      (by norm_num : (0 : ℝ) < 1 / 2) (by linarith [Real.pi_pos] : (1 : ℝ) / 2 < W)
  let far := enlargeCoupledFarThreshold geometry 1
  refine ⟨far, M, hM, hM64,
    fun i u h => herrBase i u (hbase i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i sign hp z columns B₁ hz hdep hcolumn hB₁ hready hmargin hslope
  have hdom : z ∈ B.domain i := ⟨sign, hz.1⟩
  have hstart : (B.narrowing i).geometry.commonStart < z.re := by
    obtain ⟨j, _, hband, _⟩ := hz.1
    simpa only [(B.narrowing i).geometry.common_start] using hband.1
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) hdom
  have hstartA : (A.test i).geometry.commonStart < z.re := by
    have h := hz.2.1.1.1
    rwa [(A.test i).geometry.common_start] at h
  have herr : (A.test i).geometry.error.value z.re ≤ 1 / 2 :=
    (herrProp i z.re (hbase i z.re (raiseComparisonThreshold_ready_base hready)) hstartA).1
  have hheight : |z.im| * (A.test i).path.rate (previousLevel p hp) z.re ≤ Real.pi :=
    (Hilbert16.CleanRoom.AngularGeometry.abs_im_mul_rate_lt_pi (A.test i).geometry hz.2.1 hz.2.2 herr).le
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
  have hsegment := vertical_segment_subset_precedingTubeRectangle B hp hcolumn hX₀ hB₁
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
    (by linarith only [hW] : Real.pi + (1 : ℝ) / 2 < W) hrate hheight
    (fun w hw => ⟨(hsegmentGeometry w hw).1, (hsegmentGeometry w hw).2.1,
      (hsegmentGeometry w hw).2.2.1⟩)
  exact ⟨hsegment, fun w hw => (hsegmentGeometry w hw).2.2.2,
    mem_precedingTubeRectangle_component_of_segment B hp hsegment⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.vertical_segment_subset_precedingTubeRectangle
#print axioms Hilbert16.Separation.mem_precedingTubeRectangle_component_of_segment
#print axioms Hilbert16.Separation.exists_dependent_precedingFringe_rectangle_component
