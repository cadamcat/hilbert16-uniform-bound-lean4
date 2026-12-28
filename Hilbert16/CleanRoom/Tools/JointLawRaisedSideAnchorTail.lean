import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideAtGoodContour
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideAtOldContour
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideContinuous
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideSlopeThreshold
/-! # Common inward side contours on the selected anchor tail -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint Set
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}

/-- Read the absolute real ordinate from the smallest free logarithm
on the actual selected anchor family.
Source: 02-flags.tex:288–305; 03-separation.tex:91–112,1335–1354. -/
theorem independentAnchors_workingAnchor_tendsto {T : PacketTargets C R} {names : List (RateExpression m)}
    (I : IndependentAnchorTests T names) : Tendsto (fun q => (I.family.test q).workingAnchor) atTop atTop := by
  have size := Fin.pos C.firstBand
  let j : Fin m := ⟨m - 1, by omega⟩
  obtain ⟨e, held, eq⟩ := I.family.logarithm_comparisons j
  apply tendsto_atTop.mpr
  intro u
  filter_upwards [(I.anchors_far e held).eventually_ge_atTop (Real.exp u)] with q h
  let test := I.family.test q
  have smallest : test.path.smallestNode = j := by
    apply Fin.ext
    have last := test.path.smallest_last
    dsimp [j]
    omega
  have past : test.path.start < test.workingAnchor := by
    apply test.geometry.path_start.trans_lt
    rw [test.geometry_backstep]
    exact sub_lt_self _ R.backstep_positive
  apply Real.exp_le_exp.mp
  rw [← test.path.smallest_log _ past, smallest]
  simpa only [eq, RateExpression.eval] using h

/-- Fix the comparisons for the inward side before choosing the cut
on any member. The extra unit on the original band gives a continuous
contour through the requested cut.
Source: 02-flags.tex:581–630,659–697;
03-separation.tex:91–112,142–147,1335–1354. -/
theorem raisedSides_on_late_cuts (A : ControlledPacketTests F b R ℕ)
    {w eps : ℝ} (weight : 0 ≤ w) (positive : 0 < eps)
    (angles : ∀ i j, eps ≤ (A.test i).geometry.epsilon j)
    (raiseWeight : ∀ i, (A.test i).geometry.sideWeight + 1 ≤ w) :
    ∃ floor : ℝ, ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ d ∈ A.threshold.comparisons, e.1 = d.1) ∧
      ∀ (q : ℕ) (cut : ℝ), floor ≤ cut →
        (A.test q).geometry.commonStart ≤ cut - 1 →
        (∀ u, cut - 1 ≤ u → H.Ready (A.test q).path u) →
        ∀ sign (j : Fin m), j.val + 1 < m →
      ∃ s : ℝ → ℝ, Continuous s ∧
        ∀ u, cut ≤ u →
          s u ∈ Ioo (((A.test q).geometry.room sign j).good u) (((A.test q).geometry.room sign j).side u) ∧
          (((A.test q).geometry.determination sign j).barrier j w (A.test q).geometry.sidePower
            (atHeight sign u (s u))).re = 0 ∧
          ∀ t, ((A.test q).geometry.room sign j).good u ≤ t → t < s u →
            0 < (((A.test q).geometry.determination sign j).barrier j w (A.test q).geometry.sidePower
              (atHeight sign u t)).re := by
  obtain ⟨negative, negativeNames, negativeSide⟩ := raisedSide_barrier_negative_at_old_side A
  obtain ⟨positiveStart, positiveCut, positiveNames, positiveGood⟩ := raisedSide_good_threshold A weight positive angles
  obtain ⟨slopeStart, slopeCut, slopeNames, slopes⟩ := raisedSide_slope_threshold A weight
  let H : RateThreshold m := ⟨(negative.comparisons ++ positiveCut.comparisons) ++ slopeCut.comparisons⟩
  have names : A.Covers (H.comparisons.map Prod.fst) := by
    intro e held
    obtain ⟨d, included, rfl⟩ := List.mem_map.mp held
    rcases List.mem_append.mp included with inside | slope
    · exact (List.mem_append.mp inside).elim (negativeNames d) (positiveNames d)
    · exact (slopeNames d slope).mem_threshold A
  refine ⟨max positiveStart slopeStart + 1, H,
    fun d hd => names d.1 (List.mem_map.mpr ⟨d, hd, rfl⟩), ?_⟩
  intro q cut late starts ready sign j next
  let test := A.test q
  let G := test.geometry
  let B := G.room sign j
  let L := G.determination sign j
  let start := cut - 1
  have valid (u : ℝ) (past : start < u) : B.start < u := (G.common_start sign j).trans_le starts |>.trans_lt past
  have numerical (u : ℝ) (past : start < u) : H.Ready test.path u := ready u past.le
  have floor (u : ℝ) (past : start < u) : max positiveStart slopeStart ≤ u := by
    dsimp [start] at past
    linarith
  have bounds (u : ℝ) (past : start < u) :=
    slopes q sign j u ((le_max_right _ _).trans (floor u past)) (valid u past)
      (fun e he => numerical u past e (List.mem_append_right _ he))
  have good (u : ℝ) (past : start < u) :=
    positiveGood q sign j u ((le_max_left _ _).trans (floor u past)) (valid u past)
      (fun e he => numerical u past e (List.mem_append_left _ (List.mem_append_right _ he)))
  have side (u : ℝ) (past : start < u) :=
    negativeSide q sign j next u w (valid u past)
      (fun e he => numerical u past e (List.mem_append_left _ (List.mem_append_left _ he)))
      ((bounds u past).1.trans (by norm_num)) (raiseWeight q)
  obtain ⟨s, continuous, selected⟩ := exists_continuous_raisedSide G sign j w start (by rw [G.common_start]; exact starts)
    (fun u past => (bounds u past).1.trans (by norm_num)) good side (fun u past => (bounds u past).2)
  refine ⟨s, continuous, fun u after => ?_⟩
  have past : start < u := by dsimp [start]; linarith
  obtain ⟨height, zero⟩ := selected u (by dsimp [start]; linarith)
  refine ⟨height, zero, fun t lower inside => ?_⟩
  have decreasing := (bounds u past).2
  have left : t ∈ Icc (B.good u) (B.side u) := ⟨lower, inside.le.trans height.2.le⟩
  have right : s u ∈ Icc (B.good u) (B.side u) := ⟨height.1.le, height.2.le⟩
  have strict := decreasing left right inside
  change (L.barrier j w G.sidePower (atHeight sign u (s u))).re <
    (L.barrier j w G.sidePower (atHeight sign u t)).re at strict
  rw [zero] at strict
  exact strict

#print axioms independentAnchors_workingAnchor_tendsto
#print axioms raisedSides_on_late_cuts
end Hilbert16.CleanRoom.JointGrowth
