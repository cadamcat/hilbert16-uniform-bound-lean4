import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideAnchorTail
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideAtGoodContour
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideContinuous
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideInwardBarrier
import Hilbert16.CleanRoom.Tools.JointLawRaisedSidePhase
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideSlopeThreshold
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideWidth
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideWidthPayments
import Hilbert16.CleanRoom.Tools.JointLawUniformNativeRoomDrift
import Hilbert16.FlagContours.Slice
/-! # Uniform margins for continuous inward side contours -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint Hilbert16.FlagContours Set
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {P : FreePath F}

/-- The selected side has a real zero and enough space for the retained
good collar. Positivity on its inward slice also covers the negative
height strip adjacent to the first real ray.
Source: 02-flags.tex:581–630,659–697. -/
structure RaisedSideContour (G : AngularGeometry P) (cut w : ℝ) (sign : Bool) (j : Fin m) where
  height : ℝ → ℝ
  continuous : Continuous height
  bounds : ∀ u, cut ≤ u →
    height u ∈ Ioo ((G.room sign j).good u) ((G.room sign j).side u)
  zero : ∀ u, cut ≤ u →
    ((G.determination sign j).barrier j w G.sidePower (atHeight sign u (height u))).re = 0
  clearance : ∀ u, cut ≤ u →
    G.epsilon j / ((12 * Real.exp 1) * (P.rate j u) ^ 2) ≤ height u - (G.room sign j).good u
  inward : ∀ u, cut ≤ u → ∀ t, atHeight sign u t ∈ (G.room sign j).domain →
    -(1 / P.rate j u) ≤ t → t < height u →
    0 < ((G.determination sign j).barrier j w G.sidePower (atHeight sign u t)).re

/-- Choose the side margin and buffer power before the cut. The
stated comparisons and the extra backward unit suffice on each member
of the original family.
Source: 02-flags.tex:581–630,659–697; 03-separation.tex:91–112,142–147,1335–1354. -/
theorem raisedSides_on_late_cuts_with_margins (A : ControlledPacketTests F b R ℕ)
    {w eps : ℝ} (weight : 0 ≤ w) (positive : 0 < eps)
    (angles : ∀ i j, eps ≤ (A.test i).geometry.epsilon j)
    (raiseWeight : ∀ i, (A.test i).geometry.sideWeight + 1 ≤ w) :
    ∃ power : ℕ, max A.bufferBound 6 ≤ power ∧ ∃ floor : ℝ, ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ d ∈ A.threshold.comparisons, e.1 = d.1) ∧
      ∀ (q : ℕ) (cut : ℝ), floor ≤ cut →
        (A.test q).geometry.commonStart ≤ cut - 1 →
        (∀ u, cut - 1 ≤ u → H.Ready (A.test q).path u) →
      (∀ (j : Fin m) u, cut ≤ u →
        11 ≤ (A.test q).path.referenceLog j u ∧
        (A.test q).geometry.error.value u ≤ 1 / 100 ∧
        (A.test q).path.rate j u ≤
          (A.test q).geometry.epsilon j * (1 + (A.test q).path.referenceLog j u) ^ power) ∧
      ∀ sign (j : Fin m), j.val + 1 < m →
        Nonempty (RaisedSideContour (A.test q).geometry (cut) w sign j) := by
  obtain ⟨rootStart, rootCut, rootNames, roots⟩ := raisedSides_on_late_cuts A weight positive angles raiseWeight
  obtain ⟨goodStart, goodCut, goodNames, goodBound⟩ := raisedSide_good_threshold_lower A weight positive angles
  obtain ⟨slopeStart, slopeCut, slopeNames, slopes⟩ := raisedSide_derivative_threshold A weight
  obtain ⟨power, powerLarge, widthCut, widthNames, widths⟩ := inwardSide_width_threshold A positive angles
  let H : RateThreshold m := ⟨((goodCut.comparisons ++ slopeCut.comparisons) ++ widthCut.comparisons) ++ rootCut.comparisons⟩
  have names (d : RateExpression m × ℝ) (held : d ∈ H.comparisons) :
      ∃ t ∈ A.threshold.comparisons, d.1 = t.1 := by
    rcases List.mem_append.mp held with margins | root
    · rcases List.mem_append.mp margins with inside | width
      · exact (List.mem_append.mp inside).elim (goodNames d) (fun slope => (slopeNames d slope).mem_threshold A)
      · exact widthNames d width
    · exact rootNames d root
  refine ⟨power, powerLarge, max rootStart (max goodStart slopeStart), H, names, ?_⟩
  intro q cut late starts ready
  let T := A.test q
  let G := T.geometry
  have old sign j u (after : cut ≤ u) : (G.room sign j).start < u := by
    rw [G.common_start]
    linarith
  have clock u (after : cut ≤ u) : max goodStart slopeStart ≤ u :=
    ((le_max_right _ _).trans late).trans after
  have numerical u (after : cut ≤ u) : H.Ready T.path u :=
    ready u ((sub_le_self cut (by norm_num)).trans after)
  have slopeAt sign j u (after : cut ≤ u) :=
    slopes q sign j u ((le_max_right _ _).trans (clock u after)) (old sign j u after)
      (fun e he => numerical u after e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he))))
  refine ⟨fun j u after => ?_, fun sign j next => ?_⟩
  · obtain ⟨large, error, _⟩ := slopeAt true j u after
    exact ⟨large, error, widths q true j u (old true j u after)
      (fun e he => numerical u after e (List.mem_append_left _ (List.mem_append_right _ he)))⟩
  · obtain ⟨h, continuous, selected⟩ :=
      roots q cut ((le_max_left _ _).trans late) starts
        (fun u after e he => ready u after e (List.mem_append_right _ he)) sign j next
    refine ⟨⟨h, continuous, fun u after => (selected u after).1, fun u after => (selected u after).2.1, ?_, ?_⟩⟩
    · intro u after
      let B := G.room sign j
      obtain ⟨height, zero, _⟩ := selected u after
      obtain ⟨_, error, cosine, derivatives⟩ := slopeAt sign j u after
      have paid := goodBound q sign j u ((le_max_left _ _).trans (clock u after)) (old sign j u after)
        (fun e he => numerical u after e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he))))
      apply raisedSide_clearance G sign j u w (h u) (old sign j u after) height.1.le paid zero
      intro t ht
      have included : t ∈ Icc (B.good u) (B.side u) := ⟨ht.1, ht.2.trans height.2.le⟩
      have inside := goodSideSegment_inside G sign j u (old sign j u after) included
      have sine := (raisedSide_phase_on_goodSide G sign j u (old sign j u after)
        (by linarith) cosine t included).2
      obtain ⟨d, deriv, floor, _⟩ := (derivatives t inside).2 sine
      exact ⟨d, deriv, floor⟩
    · intro u after t inside lower below
      obtain ⟨height, zero, _⟩ := selected u after
      obtain ⟨large, error, _, derivatives⟩ := slopeAt sign j u after
      have sideInside := goodSideSegment_inside G sign j u (old sign j u after) ⟨height.1.le, height.2.le⟩
      apply raisedSide_barrier_positive_inward G inside sideInside below lower error large
        (derivatives t inside).1 zero
      intro v vInside sine
      obtain ⟨d, deriv, _, strict⟩ := (derivatives v vInside).2 sine
      exact ⟨d, deriv, strict⟩

/-- All the margins use the same tail of the selected family and the
same enlarged buffer power. The old request already pays the interval
needed to define the new side through the new backward cut.
Source: 02-flags.tex:581–630,659–697;
03-separation.tex:91–112,142–147,1335–1354. -/
theorem raisedSides_on_anchor_tail_with_margins (A : ControlledPacketTests F b R ℕ)
    (forward : A.UniformForwardThresholds)
    (absolute : Tendsto (fun q => (A.test q).workingAnchor) atTop atTop)
    {w eps backstep : ℝ} (weight : 0 ≤ w) (positive : 0 < eps)
    (angles : ∀ i j, eps ≤ (A.test i).geometry.epsilon j)
    (raiseWeight : ∀ i, (A.test i).geometry.sideWeight + 1 ≤ w)
    (spare : backstep + 2 ≤ R.backstep) :
    ∃ power : ℕ, max A.bufferBound 6 ≤ power ∧ ∃ N : ℕ, ∀ q, N ≤ q →
      (∀ (j : Fin m) u, (A.test q).workingAnchor - backstep ≤ u →
        11 ≤ (A.test q).path.referenceLog j u ∧
        (A.test q).geometry.error.value u ≤ 1 / 100 ∧
        (A.test q).path.rate j u ≤
          (A.test q).geometry.epsilon j * (1 + (A.test q).path.referenceLog j u) ^ power) ∧
      ∀ sign (j : Fin m), j.val + 1 < m →
        Nonempty (RaisedSideContour (A.test q).geometry ((A.test q).workingAnchor - backstep) w sign j) := by
  obtain ⟨power, enough, floor, H, names, margins⟩ := raisedSides_on_late_cuts_with_margins A
    weight positive angles raiseWeight
  obtain ⟨n₀, ready⟩ := forward H names (backstep + 1) (by linarith)
  obtain ⟨n₁, late⟩ := eventually_atTop.mp (absolute.eventually_ge_atTop (floor + backstep))
  refine ⟨power, enough, max n₀ n₁, fun q tail => ?_⟩
  apply margins q ((A.test q).workingAnchor - backstep)
  · linarith [late q ((le_max_right _ _).trans tail)]
  · rw [(A.test q).geometry_backstep]
    linarith
  · intro u past
    exact ready q ((le_max_left _ _).trans tail) u (by linarith)

#print axioms raisedSides_on_late_cuts_with_margins
#print axioms raisedSides_on_anchor_tail_with_margins
end Hilbert16.CleanRoom.JointGrowth
