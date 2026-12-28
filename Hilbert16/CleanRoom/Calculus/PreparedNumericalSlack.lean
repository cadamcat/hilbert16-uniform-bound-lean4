import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedPersistentRateThreshold
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Room for a numerical contour start before a worked column -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint
open scoped ContDiff Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

private theorem continuous_rateGap_eval (P : FreePath F) {e : RateExpression m} (shape : RateGapExpression e) :
    Continuous (e.eval P) := by
  have rate (i : Fin m) : Continuous (P.rate i) := (P.referenceLog_smooth i).continuous_deriv (by simp)
  rcases shape with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, _, rfl⟩ | ⟨i, j, _, rfl⟩
  · exact (P.referenceLog_smooth i).continuous
  · exact rate i
  · exact (P.referenceLog_smooth i).continuous.add (continuous_const.mul (P.referenceLog_smooth j).continuous)
  · exact (rate i).add (continuous_const.mul (rate j))

/-- A strict margin on the sufficient numerical comparisons leaves
room to start the worked contour before the target column. Its interior
start can be placed after any earlier lower bound, and the original
comparisons hold throughout the ensuing forward ray.
Source: `02-flags.tex:636–697,729–772`; `04-calculus.tex:59–77,795–812`. -/
theorem CommonFar.ready_with_left_slack {A : ControlledPacketTests F b R ι}
    {H : RateThreshold m} (common : CommonFar A H) :
    ∃ K : RateThreshold m, CommonFar A K ∧
      ∀ a (lower t : ℝ), (A.test a).workingAnchor - R.backstep < t → lower < t →
        K.Ready (A.test a).path t →
        ∃ s : ℝ, (A.test a).workingAnchor - R.backstep < s ∧ lower < s ∧ s < t ∧
          ∀ u, s ≤ u → H.Ready (A.test a).path u := by
  obtain ⟨W, allowed, persist⟩ := common.persistent_logarithm_threshold
  let enlarge (e : RateExpression m × ℝ) : RateExpression m × ℝ := (e.1, e.2 + 1)
  let K : RateThreshold m := ⟨W.comparisons.map enlarge⟩
  refine ⟨K, ?_, ?_⟩
  · intro e seen
    obtain ⟨f, member, rfl⟩ := List.mem_map.mp seen
    exact allowed f member
  intro a lower t afterCut afterLower ready
  let T := A.test a
  have all : ∀ᶠ u in 𝓝 t, W.Ready T.path u := by
    apply (eventually_all_finite (List.finite_toSet W.comparisons)).mpr
    intro e seen
    have bound : e.2 + 1 ≤ e.1.eval T.path t := ready (enlarge e) (List.mem_map.mpr ⟨e, seen, rfl⟩)
    have strict : e.2 < e.1.eval T.path t := by linarith
    have continuous := continuous_rateGap_eval T.path (allowed e seen)
    have nearby : ∀ᶠ u in 𝓝 t, e.2 < e.1.eval T.path u :=
      (isOpen_lt continuous_const continuous).mem_nhds strict
    exact nearby.mono (fun _ hu => hu.le)
  obtain ⟨ε, positive, close⟩ := Metric.mem_nhds_iff.mp all
  let left := max (max (T.workingAnchor - R.backstep) lower) (t - ε / 2)
  have below : left < t := max_lt (max_lt afterCut afterLower) (by linarith)
  let s := (left + t) / 2
  have afterLeft : left < s := by dsimp [s]; linarith
  have prior : s < t := by dsimp [s]; linarith
  have cut : T.workingAnchor - R.backstep < s := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt afterLeft
  have lowerBound : lower < s := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt afterLeft
  have distance : s ∈ ball t ε := by
    rw [mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr prior.le)]
    have h := (le_max_right (max (T.workingAnchor - R.backstep) lower) (t - ε / 2)).trans afterLeft.le
    linarith
  exact ⟨s, cut, lowerBound, prior, fun u hu => (persist a s cut.le (close distance) u hu).2⟩

#print axioms CommonFar.ready_with_left_slack

end Hilbert16.CleanRoom
