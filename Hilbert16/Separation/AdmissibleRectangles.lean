import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BackwardStops
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.ForwardStops
import Hilbert16.Separation.PrecedingTubeAdmissible
import Hilbert16.Separation.StoppedRectangle
/-!
An admissible earlier real point determines the finite stopped rectangle.
Backward reference slack and forward stopping construct both end columns;
the original Taylor margin propagates along the real ray. The resulting
raw fringe estimate has no supplied finite-column or weighted-bound input.
Source: §3, lines 959–1058.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

/-- The original positive Taylor margin persists along a forward real ray. -/
theorem reference_taylor_margin_of_le {start t u : ℝ}
    (ht : start + Real.exp (-t) / 32 < t) (htu : t ≤ u) :
    start + Real.exp (-u) / 32 < u := by
  have hexp := Real.exp_le_exp.mpr (neg_le_neg htu)
  linarith only [ht, htu, hexp]

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- One admissible earlier point with reference slack suffices for actual
raw preceding-fringe suppression at every admissible preceding node. Both finite columns, their closed slope
floor and the geometry-error bound are constructed within the proof.
Numerical readiness on the earlier point's real ray remains explicit. -/
theorem exists_dependent_admissible_rectangle_suppression
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (bounded : BoundedSlopeSuppression G B) (central : LargeSlopeCentralSuppression G B)
    (base : CoupledFarThreshold G) :
    ∃ K c M : ℝ, 0 < K ∧ 0 < c ∧ 0 < M ∧ ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (z : ℂ) (t : ℝ),
        z ∈ precedingFringeTargets B i sign hp →
        PrecedingTubeAdmissible A p i hp →
        (A.test i).workingAnchor ≤ t → t < z.re →
        (B.narrowing i).geometry.commonStart < t →
        (A.test i).geometry.commonStart + Real.exp (-t) / 32 < t →
        (∀ u, t ≤ u → far.threshold.Ready (A.test i).path u) →
        (A.test i).path.referenceLog (previousLevel p hp) t ≤
          (A.test i).path.referenceLog (previousLevel p hp) z.re - 2 →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
          K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp) z.re) := by
  obtain ⟨K, c, W, B₁, μ, hK, hc, _, hB₁, hμ, _, stop, hbase, hsuppression⟩ :=
    exists_dependent_stopped_rectangle_suppression Q B bounded central base
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨far, hstop, hfloor⟩ := exists_coupled_threshold_real_floor stop T
  let M := (1 + μ) * Real.exp 1
  have hM : 0 < M := mul_pos (by linarith only [hμ]) (Real.exp_pos _)
  have hμM : μ < M := by
    have hfactor : 1 + μ ≤ M := by
      dsimp only [M]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)) (by linarith only [hμ] : 0 ≤ 1 + μ)
    linarith only [hfactor]
  refine ⟨K, c, M, hK, hc, hM, far, fun i u h => hbase i u (hstop i u h), ?_⟩
  intro i sign hp z t hz hdep hanchor htz hnarrow hmargin hready hslack hslope
  have ht : (A.test i).geometry.commonStart < t := by
    have hpositive := Real.exp_pos (-t)
    linarith only [hmargin, hpositive]
  have ha : (A.test i).geometry.commonStart < z.re := ht.trans htz
  have hpath : (A.test i).path.start < t :=
    (B.narrowing i).geometry.path_start.trans_lt hnarrow
  have htT : T < t := hfloor i t hpath.le (hready t le_rfl)
  have herror : ∀ u ∈ Icc t z.re, (A.test i).geometry.error.value u ≤ 1 / 4 := by
    intro u hu
    exact (A.geometry_error_bound i u ((A.test i).geometry_backstep.ge.trans (ht.le.trans hu.1))).trans (hT u (htT.le.trans hu.1)).le
  have hlarge : (1 + μ) * Real.exp (2 * ((1 : ℝ) / 4) * 2) ≤
      1 + precedingSlope (A.test i).path p hp z.re := by
    norm_num only [show 2 * ((1 : ℝ) / 4) * 2 = 1 by norm_num]
    change (1 + μ) * Real.exp 1 ≤ precedingSlope (A.test i).path p hp z.re at hslope
    linarith only [hslope]
  obtain ⟨left, hleft, hleftReference, hbackward⟩ := exists_backward_preceding_window
    (A.test i).geometry p hp ht htz (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (0 : ℝ) < 2) herror hslack hlarge
  let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
  have hX₀ : 1 < X₀ := (A.test i).geometry.reference_positive true
    (previousLevel p hp) (previousLevel p hp) z.re (by rwa [(A.test i).geometry.common_start])
  have hexit : X₀ < B₁ * X₀ + 1 := by nlinarith only [hB₁, hX₀]
  obtain ⟨right, hright, hforward, hrightExit⟩ := exists_forward_preceding_stop
    (A.test i).geometry p hp ha (hμM.trans_le hslope) hexit
  have hguards : ∀ u ∈ Icc left right, (B.narrowing i).geometry.commonStart < u ∧
      stop.threshold.Ready (A.test i).path u ∧
      (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
      μ ≤ precedingSlope (A.test i).path p hp u := by
    intro u hu
    have htu : t ≤ u := hleft.1.trans hu.1
    refine ⟨hnarrow.trans_le htu, hstop i u (hready u htu),
      reference_taylor_margin_of_le hmargin htu, ?_⟩
    rcases le_total u z.re with hua | hau
    · exact (hbackward u ⟨hu.1, hua⟩).1
    · exact (hforward u ⟨hau, hu.2⟩).1
  have hrightBound : precedingSlope (A.test i).path p hp right = μ ∨
      B₁ * X₀ + 1 ≤ (A.test i).path.referenceLog (previousLevel p hp) right := by
    rcases hrightExit with hstop | hexit
    · exact Or.inl hstop
    · exact Or.inr hexit.ge
  exact hsuppression i sign hp z left right hz hdep ⟨hleft.2, hright⟩
    (hanchor.trans hleft.1) hguards hleftReference.le hrightBound

end Hilbert16.Separation

#print axioms Hilbert16.Separation.reference_taylor_margin_of_le
#print axioms Hilbert16.Separation.exists_dependent_admissible_rectangle_suppression
