import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.FramePolynomial.ResponseWindows
/-! # The initial cut of a response on a numerical rate window -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

private theorem continuous_rateGap (P : FreePath F) {e : RateExpression m}
    (rate : RateGapExpression e) : Continuous (e.eval P) := by
  have speed (j : Fin m) : Continuous (P.rate j) := by
    exact (P.referenceLog_smooth j).continuous_deriv (by simp)
  rcases rate with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, l, _, rfl⟩ | ⟨j, l, _, rfl⟩
  · exact (P.referenceLog_smooth j).continuous
  · exact speed j
  · exact (P.referenceLog_smooth j).continuous.add (continuous_const.mul (P.referenceLog_smooth l).continuous)
  · exact (speed j).add (continuous_const.mul (speed l))

/-- A numerical margin ensures the old forward window is retained up to
its original cut. The margin enforces the rate and gap comparisons in a
neighborhood, so the starts asserted strictly past the cut give the
nonstrict endpoint inequality as well.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–122. -/
theorem ResponseAtTargets.numerical_seed_window (O : FlagPacketResponse A seed)
    {far : RateThreshold m} (numerical : CommonFar A far) (targets : ResponseAtTargets O far) :
    ∃ cut : RateThreshold m, CommonFar A cut ∧
      ∀ i u, (A.test i).InWindow cut u → (O.family.test i).workingAnchor - R.backstep ≤ u := by
  classical
  let rates := A.threshold.comparisons.filter (fun d => decide (RateGapExpression d.1))
  let paid := rates ++ far.comparisons
  let cut : RateThreshold m := ⟨paid.map (fun d => (d.1, d.2 + 1))⟩
  have rate (d : RateExpression m × ℝ) (hd : d ∈ paid) : RateGapExpression d.1 := by
    rcases List.mem_append.mp hd with base | tail
    · exact of_decide_eq_true (List.mem_filter.mp base).2
    · exact numerical d tail
  refine ⟨cut, ?_, ?_⟩
  · intro d hd
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    exact rate c hc
  · intro i u window
    by_contra! late
    have near : ∀ᶠ v in 𝓝 u, ∀ e ∈ paid, e.2 ≤ e.1.eval (A.test i).path v := by
      apply (eventually_all_finite paid.finite_toSet).mpr
      intro e he
      have above := window.2 (e.1, e.2 + 1) (List.mem_map.mpr ⟨e, he, rfl⟩)
      have strict : e.2 < e.1.eval (A.test i).path u := by linarith
      exact (continuousAt_const.eventually_lt (continuous_rateGap _ (rate e he)).continuousAt strict).mono
        (fun _ hv => hv.le)
    obtain ⟨δ, δpos, ready⟩ := Metric.eventually_nhds_iff.mp near
    let gap := min δ ((O.family.test i).workingAnchor - R.backstep - u) / 2
    have gap_pos : 0 < gap := div_pos (lt_min δpos (sub_pos.mpr late)) (by norm_num)
    have gapδ : gap < δ := by dsimp [gap]; linarith [min_le_left δ ((O.family.test i).workingAnchor - R.backstep - u)]
    have gapStart : gap < (O.family.test i).workingAnchor - R.backstep - u := by
      dsimp [gap]
      linarith [min_le_right δ ((O.family.test i).workingAnchor - R.backstep - u)]
    have close : dist (u + gap) u < δ := by
      rw [Real.dist_eq, show u + gap - u = gap by ring, abs_of_pos gap_pos]
      exact gapδ
    have nearReady := ready close
    have past : (A.test i).workingAnchor - R.backstep < u + gap := by linarith [window.1]
    have atPoint : ForwardTarget A far i ((u + gap : ℝ) : ℂ) := by
      rw [ForwardTarget, Complex.ofReal_re]
      exact ⟨past.le, fun d hd gapRate => nearReady d (List.mem_append_left _
        (List.mem_filter.mpr ⟨hd, decide_eq_true gapRate⟩)),
        fun d hd => nearReady d (List.mem_append_right _ hd)⟩
    have starts := (targets i _ atPoint).1 (by simpa only [Complex.ofReal_re] using past) true C.firstBand
    rw [Complex.ofReal_re, (O.family.test i).geometry.common_start, (O.family.test i).geometry_backstep] at starts
    linarith

/-- Restriction of the first band prevents a response from moving the
working anchor to the left on the same request.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem FlagPacketResponse.workingAnchor_le_of_domain (O : FlagPacketResponse A seed) (i : ι) :
    (A.test i).workingAnchor ≤ (O.family.test i).workingAnchor := by
  by_contra! early
  let u := ((O.family.test i).workingAnchor + (A.test i).workingAnchor) / 2 - R.backstep
  have past : (O.family.test i).workingAnchor - R.backstep < u := by dsimp [u]; linarith
  have inside := (O.family.test i).root_ray_of_cut_lt C.firstBand C.firstBand_zero true past
  have start := (O.domain_subset i true C.firstBand inside).1
  rw [Complex.ofReal_re, (A.test i).geometry.common_start, (A.test i).geometry_backstep] at start
  dsimp [u] at start
  linarith

#print axioms ResponseAtTargets.numerical_seed_window
#print axioms FlagPacketResponse.workingAnchor_le_of_domain

end Hilbert16.CleanRoom
