import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Tools.JointLawContinuousSideRoot
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideContinuous
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideSlope
import Hilbert16.CleanRoom.Tools.JointLawSideBarrierAtPaidSide
import Hilbert16.FlagContours.Room
/-! # A continuous side with a prescribed lower power -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FlagContours Set
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Choose the side on the segment from its retained good contour to
its earlier side. The shifted barrier uses a prescribed power and may
vanish at the old side for the final band.
Source: 02-flags.tex:581–630,659–697; 03-separation.tex:43–54,91–112. -/
theorem exists_continuous_shiftedSide (G : AngularGeometry P) (sign : Bool) (j : Fin m) (w K start : ℝ)
    (past : (G.room sign j).start ≤ start)
    (small : ∀ u, start < u → G.error.value u ≤ 1 / 2)
    (good : ∀ u, start < u →
      0 < (shiftedSideBarrier G sign j w K (atHeight sign u ((G.room sign j).good u))).re)
    (side : ∀ u, start < u →
      (shiftedSideBarrier G sign j w K (atHeight sign u ((G.room sign j).side u))).re ≤ 0)
    (decreasing : ∀ u, start < u →
      StrictAntiOn (fun t => (shiftedSideBarrier G sign j w K (atHeight sign u t)).re)
        (Icc ((G.room sign j).good u) ((G.room sign j).side u))) :
    ∃ selected : ℝ → ℝ, Continuous selected ∧ ∀ u, start + 1 ≤ u →
      selected u ∈ Ioc ((G.room sign j).good u) ((G.room sign j).side u) ∧
        (shiftedSideBarrier G sign j w K (atHeight sign u (selected u))).re = 0 := by
  let B := G.room sign j
  let L := G.determination sign j
  let barrier (u t : ℝ) := -((shiftedSideBarrier G sign j w K (atHeight sign u t)).re)
  have ordered u (late : start < u) : B.good u < B.side u := by
    have actual := past.trans_lt late
    linarith [(B.ordered u actual).2.1, B.collar_positive u actual, B.side_positive u actual]
  have keeps (u t : ℝ) (late : start < u) (lower : B.good u ≤ t) (upper : t ≤ B.side u) :
      ContinuousAt (fun q : ℝ × ℝ => barrier q.1 q.2) (u, t) := by
    have f (height : ℝ) (h : height ∈ Icc (B.good u) (B.side u)) (w' K' : ℝ) :
        ContinuousAt (fun q : ℝ × ℝ => (L.barrier j w' K' (atHeight sign q.1 q.2)).re) (u, height) := by
      have inside := goodSideSegment_inside G sign j u (past.trans_lt late) h
      have original := G.angular_real sign j j (atHeight sign u height) le_rfl inside
      rw [atHeight_re] at original
      have slit : L.logarithm j (atHeight sign u height) ∈ Complex.slitPlane := by
        apply Complex.mem_slitPlane_iff.mpr
        refine Or.inl ?_
        linarith [(abs_le.mp original).1, small u late, G.reference_positive sign j j u (past.trans_lt late)]
      exact barrier_re_continuousAt₂ L sign j w' K' (G.domain_inside sign j inside) slit
    have residue := (f (B.side u) ⟨(ordered u late).le, le_rfl⟩ G.sideWeight G.sidePower).comp
      (f := fun q : ℝ × ℝ => (q.1, B.side q.1))
      (continuousAt_fst.prodMk (B.continuous_side.continuousAt.comp continuousAt_fst) :
        ContinuousAt (fun q : ℝ × ℝ => (q.1, B.side q.1)) (u, t))
    have combined := ((f t ⟨lower, upper⟩ w K).sub residue).neg
    change ContinuousAt (fun q : ℝ × ℝ => -((L.barrier j w K (atHeight sign q.1 q.2)).re -
      (L.barrier j G.sideWeight G.sidePower (atHeight sign q.1 (B.side q.1))).re)) (u, t) at combined
    simpa only [barrier, shiftedSideBarrier, Complex.sub_re, Complex.ofReal_re, atHeight_re] using combined
  have increasing (u : ℝ) (late : start < u) : StrictMonoOn (barrier u) (Icc (B.good u) (B.side u)) :=
    fun _ hj _ hl jl => neg_lt_neg (decreasing u late hj hl jl)
  obtain ⟨root, roots, continuous⟩ := continuous_side_root (F := barrier) ordered
    B.continuous_good.continuousOn B.continuous_side.continuousOn keeps increasing
    (fun u late => ⟨neg_neg_of_pos (good u late), neg_nonneg.mpr (side u late)⟩)
  let selected (u : ℝ) := root (max (start + 1) u)
  refine ⟨selected, ?_, fun u late => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro u
    have inside : max (start + 1) u ∈ Ioi start := (lt_add_one start).trans_le (le_max_left _ _)
    exact ((continuous _ inside).continuousAt (isOpen_Ioi.mem_nhds inside)).comp
      ((continuous_const.max continuous_id).continuousAt)
  · obtain ⟨height, zero⟩ := roots u ((lt_add_one start).trans_le late)
    rw [show selected u = root u from congrArg root (max_eq_right late)]
    exact ⟨height, neg_eq_zero.mp zero⟩

#print axioms exists_continuous_shiftedSide

end Hilbert16.CleanRoom.JointGrowth
