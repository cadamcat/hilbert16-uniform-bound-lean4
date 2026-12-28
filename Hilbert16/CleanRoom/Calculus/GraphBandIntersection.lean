import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.Slice
/-! # Intersections of rooms retaining the same selected contours -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.FlagContours

/-- Intersect the actual room edges and shorten both widths while preserving
the common good and side contours. Source: `02-flags.tex:581–634`;
`03-separation.tex:91–112,132–147,191–204`. -/
def intersectBandRooms {sign : Bool} (D E : BandRoom sign)
    (contours : ∀ u, D.start < u → E.start < u → D.good u = E.good u ∧ D.side u = E.side u) :
    BandRoom sign where
  start := max D.start E.start
  lower := fun u => max (D.lower u) (E.lower u)
  good := D.good
  side := D.side
  upper := fun u => min (D.upper u) (E.upper u)
  collarWidth := fun u => min (D.collarWidth u) (E.collarWidth u)
  sideWidth := fun u => min (D.sideWidth u) (E.sideWidth u)
  continuous_lower := D.continuous_lower.max E.continuous_lower
  continuous_good := D.continuous_good
  continuous_side := D.continuous_side
  continuous_upper := D.continuous_upper.min E.continuous_upper
  smooth_good := D.smooth_good.mono fun _ h => mem_Ioi.mpr ((le_max_left D.start E.start).trans_lt (mem_Ioi.mp h))
  collar_positive := fun u h => lt_min (D.collar_positive u ((le_max_left _ _).trans_lt h))
    (E.collar_positive u ((le_max_right _ _).trans_lt h))
  side_positive := fun u h => lt_min (D.side_positive u ((le_max_left _ _).trans_lt h))
    (E.side_positive u ((le_max_right _ _).trans_lt h))
  collar_small := by
    intro u h
    obtain ⟨positive, narrow⟩ := D.collar_small u ((le_max_left _ _).trans_lt h)
    exact ⟨positive, (min_le_left _ _).trans_lt narrow⟩
  ordered := by
    intro u h
    have pastD := (le_max_left D.start E.start).trans_lt h
    have pastE := (le_max_right D.start E.start).trans_lt h
    obtain ⟨good, side⟩ := contours u pastD pastE
    obtain ⟨lowerD, between, upperD⟩ := D.ordered u pastD
    obtain ⟨lowerE, _, upperE⟩ := E.ordered u pastE
    rw [← good] at lowerE
    rw [← side] at upperE
    have collarD := min_le_left (D.collarWidth u) (E.collarWidth u)
    have collarE := min_le_right (D.collarWidth u) (E.collarWidth u)
    have sideD := min_le_left (D.sideWidth u) (E.sideWidth u)
    have sideE := min_le_right (D.sideWidth u) (E.sideWidth u)
    exact ⟨max_lt (by linarith) (by linarith), by linarith, lt_min (by linarith) (by linarith)⟩

variable {sign : Bool} (D E : BandRoom sign)
  (contours : ∀ u, D.start < u → E.start < u → D.good u = E.good u ∧ D.side u = E.side u)

/-- A room included in another cannot start earlier. Its good contour supplies
a room point at every strict column. Source: `03-separation.tex:91–112`. -/
theorem bandRoom_start_le_of_subset (narrow : E.domain ⊆ D.domain) : D.start ≤ E.start := by
  by_contra! order
  let u := (D.start + E.start) / 2
  have past : E.start < u := by dsimp [u]; linarith
  have before : u < D.start := by dsimp [u]; linarith
  obtain ⟨left, middle, right⟩ := E.ordered u past
  have collar := E.collar_positive u past
  have side := E.side_positive u past
  have hit : atHeight sign u (E.good u) ∈ E.domain := by
    change E.start < _ ∧ E.lower _ < signedHeight sign _ ∧ signedHeight sign _ < E.upper _
    rw [atHeight_re, signedHeight_atHeight]
    exact ⟨past, by linarith, by linarith⟩
  have accepted := (narrow hit).1
  rw [atHeight_re] at accepted
  exact (not_lt_of_ge before.le) accepted

/-- The smaller room covers exactly the points covered by both original rooms.
Source: `03-separation.tex:91–112,132–147`. -/
theorem intersectBandRooms_domain :
    (intersectBandRooms D E contours).domain = D.domain ∩ E.domain := by
  ext z
  simp only [BandRoom.domain, intersectBandRooms, mem_ofPred_eq, mem_inter_iff, max_lt_iff, lt_min_iff]
  tauto

/-- The selected good collar in the common room is precisely the intersection
of the old collars. Source: `03-separation.tex:191–204`. -/
theorem intersectBandRooms_collar :
    (intersectBandRooms D E contours).collar = D.collar ∩ E.collar := by
  ext z
  simp only [BandRoom.collar, mem_ofPred_eq, intersectBandRooms_domain D E contours, mem_inter_iff]
  constructor
  · intro ⟨⟨d, e⟩, close⟩
    have good := (contours z.re d.1 e.1).1
    have both : |signedHeight sign z - D.good z.re| < D.collarWidth z.re ∧
        |signedHeight sign z - D.good z.re| < E.collarWidth z.re := lt_min_iff.mp close
    exact ⟨⟨d, both.1⟩, ⟨e, good ▸ both.2⟩⟩
  · intro ⟨⟨d, closeD⟩, ⟨e, closeE⟩⟩
    have good := (contours z.re d.1 e.1).1
    exact ⟨⟨d, e⟩, lt_min closeD (good.symm ▸ closeE)⟩

/-- Both rooms use the same side to read the band proper.
Source: `03-separation.tex:115–147`. -/
theorem intersectBandRooms_belowSide :
    (intersectBandRooms D E contours).belowSide = D.belowSide ∩ E.belowSide := by
  ext z
  simp only [BandRoom.belowSide, mem_ofPred_eq, intersectBandRooms_domain D E contours, mem_inter_iff]
  constructor
  · intro ⟨⟨d, e⟩, below⟩
    have side := (contours z.re d.1 e.1).2
    change signedHeight sign z ≤ D.side z.re at below
    exact ⟨⟨d, below⟩, ⟨e, side ▸ below⟩⟩
  · intro ⟨⟨d, below⟩, ⟨e, _⟩⟩
    exact ⟨⟨d, e⟩, below⟩

/-- The retained fringe of the common room lies in each original fringe,
with the same upper side and the more restrictive good-collar edge.
Source: `03-separation.tex:132–147,191–204`. -/
theorem intersectBandRooms_fringe :
    (intersectBandRooms D E contours).fringe = D.fringe ∩ E.fringe := by
  ext z
  simp only [BandRoom.fringe, mem_ofPred_eq, intersectBandRooms_domain D E contours, mem_inter_iff]
  constructor
  · intro ⟨⟨d, e⟩, lower, upper⟩
    change D.good z.re - min (D.collarWidth z.re) (E.collarWidth z.re) < signedHeight sign z at lower
    change signedHeight sign z ≤ D.side z.re at upper
    obtain ⟨good, side⟩ := contours z.re d.1 e.1
    refine ⟨⟨d, ?_, upper⟩, ⟨e, ?_, side ▸ upper⟩⟩
    · exact (sub_le_sub_left (min_le_left _ _) _).trans_lt lower
    · rw [← good]
      exact (sub_le_sub_left (min_le_right _ _) _).trans_lt lower
  · intro ⟨⟨d, left, below⟩, ⟨e, right, _⟩⟩
    have good := (contours z.re d.1 e.1).1
    refine ⟨⟨d, e⟩, ?_, below⟩
    change D.good z.re - min (D.collarWidth z.re) (E.collarWidth z.re) < signedHeight sign z
    by_cases w : D.collarWidth z.re ≤ E.collarWidth z.re
    · rwa [min_eq_left w]
    · rwa [min_eq_right (le_of_not_ge w), good]

#print axioms intersectBandRooms
#print axioms bandRoom_start_le_of_subset
#print axioms intersectBandRooms_domain
#print axioms intersectBandRooms_collar
#print axioms intersectBandRooms_belowSide
#print axioms intersectBandRooms_fringe

end Hilbert16.CleanRoom
