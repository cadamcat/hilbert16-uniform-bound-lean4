import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.MonoRoot
import Hilbert16.FlagContours.Room
import Hilbert16.FlagContours.Slice
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.Separation.GoodPhase
/-! # A continuous raised side inside the original angular room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FlagContours Set
open Hilbert16.Separation (atHeight_mem_band_iff)

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The segment from the retained good contour to the old side lies
inside the original angular room, including both endpoints.
Source: 02-flags.tex:581–630. -/
theorem goodSideSegment_inside (G : AngularGeometry P) (sign : Bool) (j : Fin m) (u : ℝ)
    (past : (G.room sign j).start < u) {t : ℝ}
    (height : t ∈ Icc ((G.room sign j).good u) ((G.room sign j).side u)) :
    atHeight sign u t ∈ (G.room sign j).domain := by
  let B := G.room sign j
  obtain ⟨lower, _, upper⟩ := B.ordered u past
  refine (atHeight_mem_band_iff B u t).mpr ⟨past, ?_, ?_⟩
  · linarith [height.1, B.collar_positive u past]
  · linarith [height.2, B.side_positive u past]

/-- The decreasing actual barrier with opposite signs at the retained
good contour and the old side defines a continuous inward side. One
unit of extra range serves the extension to the closed working cut.
Source: 02-flags.tex:581–630,659–697; 03-separation.tex:91–112,142–147. -/
theorem exists_continuous_raisedSide (G : AngularGeometry P) (sign : Bool) (j : Fin m) (w start : ℝ)
    (past : (G.room sign j).start ≤ start)
    (small : ∀ u, start < u → G.error.value u ≤ 1 / 2)
    (good : ∀ u, start < u →
      0 < ((G.determination sign j).barrier j w G.sidePower (atHeight sign u ((G.room sign j).good u))).re)
    (side : ∀ u, start < u →
      ((G.determination sign j).barrier j w G.sidePower (atHeight sign u ((G.room sign j).side u))).re < 0)
    (decreasing : ∀ u, start < u →
      StrictAntiOn (fun t => ((G.determination sign j).barrier j w G.sidePower (atHeight sign u t)).re)
        (Icc ((G.room sign j).good u) ((G.room sign j).side u))) :
    ∃ selected : ℝ → ℝ, Continuous selected ∧ ∀ u, start + 1 ≤ u →
      selected u ∈ Ioo ((G.room sign j).good u) ((G.room sign j).side u) ∧
        ((G.determination sign j).barrier j w G.sidePower (atHeight sign u (selected u))).re = 0 := by
  let B := G.room sign j
  let L := G.determination sign j
  let barrier (u t : ℝ) := -((L.barrier j w G.sidePower (atHeight sign u t)).re)
  have ordered u (late : start < u) : B.good u < B.side u := by
    have actual := past.trans_lt late
    linarith [(B.ordered u actual).2.1, B.collar_positive u actual, B.side_positive u actual]
  have keeps (u t : ℝ) (late : start < u) (lower : B.good u ≤ t) (upper : t ≤ B.side u) :
      ContinuousAt (fun q : ℝ × ℝ => barrier q.1 q.2) (u, t) := by
    have inside := goodSideSegment_inside G sign j u (past.trans_lt late) ⟨lower, upper⟩
    have original := G.angular_real sign j j (atHeight sign u t) le_rfl inside
    simp only [atHeight_re] at original
    have slit : L.logarithm j (atHeight sign u t) ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      refine Or.inl ?_
      linarith [(abs_le.mp original).1, small u late, G.reference_positive sign j j u (past.trans_lt late)]
    exact (barrier_re_continuousAt₂ L sign j w G.sidePower (G.domain_inside sign j inside) slit).neg
  have increasing (u : ℝ) (late : start < u) : StrictMonoOn (barrier u) (Icc (B.good u) (B.side u)) :=
    fun _ hj _ hl jl => neg_lt_neg (decreasing u late hj hl jl)
  obtain ⟨root, roots, continuous⟩ := continuous_root (F := barrier) ordered
    B.continuous_good.continuousOn B.continuous_side.continuousOn keeps increasing
    (fun u late => Or.inl ⟨neg_neg_of_pos (good u late), neg_pos.mpr (side u late)⟩)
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

#print axioms goodSideSegment_inside
#print axioms exists_continuous_raisedSide

end Hilbert16.CleanRoom.JointGrowth
