import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Geometry
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
import Hilbert16.PackageProofs.RetainedContours.Construction.Nesting
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
/-! # Angular geometry from contours extended to the cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- Contours extending continuously to the prescribed cut give the
angular geometry on the open forward range. Each quantitative field is
evaluated on a start strictly between the cut and its real column.
Source: `02-flags.tex:288–295,581–634`. -/
def initialSetup_geometry_at_cut
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H) (compatible : BandCompatible H T.S0)
    (pathStart : P.start ≤ T.S0)
    (dominance : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ T.w)
    (E : VanishingModulus) (errors : ErrorControl T E)
    (B : (sign : Bool) → Fin m → BandRoom sign) (starts : ∀ sign j, (B sign j).start = T.S0)
    (agrees : ∀ sign j u, T.S0 < u →
      (B sign j).lower u = T.lowerF sign j u ∧ (B sign j).good u = T.good sign j u ∧
        (B sign j).side u = T.side sign j u ∧ (B sign j).upper u = T.upr sign j u ∧
        (B sign j).collarWidth u = T.cw j u ∧ (B sign j).sideWidth u = T.sw j u) :
    AngularGeometry P := by
  let base := T.geometry compatible (lt_add_one T.S0) (pathStart.trans (le_add_of_nonneg_right zero_le_one))
    dominance E errors
  let mid (u : ℝ) := (T.S0 + u) / 2
  have midAfter (u : ℝ) (late : T.S0 < u) : T.S0 < mid u := by dsimp [mid]; linarith
  have midBefore (u : ℝ) (late : T.S0 < u) : mid u < u := by dsimp [mid]; linarith
  let shifted (u : ℝ) (late : T.S0 < u) :=
    T.geometry compatible (midAfter u late) (pathStart.trans (midAfter u late).le) dominance E errors
  have lateOf (sign : Bool) (j : Fin m) {u : ℝ} (h : (B sign j).start < u) : T.S0 < u :=
    (starts sign j).symm.trans_lt h
  have localLate (u : ℝ) (late : T.S0 < u) (sign : Bool) (j : Fin m) :
      ((shifted u late).room sign j).start < u := midBefore u late
  have compare (sign : Bool) (j : Fin m) (u : ℝ) (late : T.S0 < u) :
      (B sign j).lower u = ((shifted u late).room sign j).lower u ∧
      (B sign j).good u = ((shifted u late).room sign j).good u ∧
      (B sign j).side u = ((shifted u late).room sign j).side u ∧
      (B sign j).upper u = ((shifted u late).room sign j).upper u ∧
      (B sign j).collarWidth u = ((shifted u late).room sign j).collarWidth u ∧
      (B sign j).sideWidth u = ((shifted u late).room sign j).sideWidth u := by
    rcases agrees sign j u late with ⟨hl, hg, hs, hu, hc, hw⟩
    rcases T.room_eq compatible (midAfter u late) (σ := sign) (j := j) (midBefore u late).le with
      ⟨hl', hg', hs', hu'⟩
    exact ⟨hl.trans hl'.symm, hg.trans hg'.symm, hs.trans hs'.symm, hu.trans hu'.symm, hc, hw⟩
  have domain (sign : Bool) (j : Fin m) (z : ℂ) (late : T.S0 < z.re) :
      z ∈ (B sign j).domain ↔ z ∈ ((shifted z.re late).room sign j).domain := by
    rcases compare sign j z.re late with ⟨lo, _, _, hi, _, _⟩
    change ((B sign j).start < z.re ∧ (B sign j).lower z.re < signedHeight sign z ∧
      signedHeight sign z < (B sign j).upper z.re) ↔
      (mid z.re < z.re ∧ ((shifted z.re late).room sign j).lower z.re < signedHeight sign z ∧
        signedHeight sign z < ((shifted z.re late).room sign j).upper z.re)
    rw [starts, lo, hi]
    simp only [late, midBefore z.re late, true_and]
  have collar (sign : Bool) (j : Fin m) (z : ℂ) (late : T.S0 < z.re) :
      z ∈ (B sign j).collar ↔ z ∈ ((shifted z.re late).room sign j).collar := by
    rcases compare sign j z.re late with ⟨_, good, _, _, width, _⟩
    change (_ ∧ |signedHeight sign z - (B sign j).good z.re| < (B sign j).collarWidth z.re) ↔
      (_ ∧ |signedHeight sign z - ((shifted z.re late).room sign j).good z.re| <
        ((shifted z.re late).room sign j).collarWidth z.re)
    rw [domain sign j z late, good, width]
  have fringe (sign : Bool) (j : Fin m) (z : ℂ) (late : T.S0 < z.re) :
      z ∈ (B sign j).fringe ↔ z ∈ ((shifted z.re late).room sign j).fringe := by
    rcases compare sign j z.re late with ⟨_, good, side, _, width, _⟩
    change (_ ∧ (B sign j).good z.re - (B sign j).collarWidth z.re < signedHeight sign z ∧
      signedHeight sign z ≤ (B sign j).side z.re) ↔
      (_ ∧ ((shifted z.re late).room sign j).good z.re -
        ((shifted z.re late).room sign j).collarWidth z.re < signedHeight sign z ∧
      signedHeight sign z ≤ ((shifted z.re late).room sign j).side z.re)
    rw [domain sign j z late, good, width, side]
  have range (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (B sign j).domain) :
      z ∈ angularRange P j width start := by
    have late := lateOf sign j hz.1
    have mem := (domain sign j z late).mp hz
    exact (Setup.room_point (T := T) compatible (midAfter z.re late) mem).2.2.2
  refine { base with
    room := B
    commonStart := T.S0
    common_start := starts
    path_start := pathStart
    domain_inside := fun sign j z hz => H.determination_domain sign j (range sign j z hz)
    path_domain := fun sign j z hz => H.path_domain j (range sign j z hz)
    reference_positive := fun sign j i u hu =>
      (shifted u (lateOf sign j hu)).reference_positive sign j i u (midBefore _ (lateOf sign j hu))
    real_rate_bounds := fun sign j i u hu =>
      (shifted u (lateOf sign j hu)).real_rate_bounds sign j i u (midBefore _ (lateOf sign j hu))
    real_rate_order := fun sign j i l u hu il =>
      (shifted u (lateOf sign j hu)).real_rate_order sign j i l u (midBefore _ (lateOf sign j hu)) il
    real_gap_bounds := fun sign j i l u hu il =>
      (shifted u (lateOf sign j hu)).real_gap_bounds sign j i l u (midBefore _ (lateOf sign j hu)) il
    relative_gap_speed := fun sign j i h u hu =>
      (shifted u (lateOf sign j hu)).relative_gap_speed sign j i h u (midBefore _ (lateOf sign j hu))
    reference_jet_bounds := fun sign j i r u hr hN hu =>
      (shifted u (lateOf sign j hu)).reference_jet_bounds sign j i r u hr hN (midBefore _ (lateOf sign j hu))
    gap_jet_bounds := fun sign j i l r u il hr hN hu =>
      (shifted u (lateOf sign j hu)).gap_jet_bounds sign j i l r u il hr hN (midBefore _ (lateOf sign j hu))
    second_rate_small := fun sign j i u hu =>
      (shifted u (lateOf sign j hu)).second_rate_small sign j i u (midBefore _ (lateOf sign j hu))
    angular_width := fun sign j z hz =>
      (shifted z.re (lateOf sign j hz.1)).angular_width sign j z
        ((domain sign j z (lateOf sign j hz.1)).mp hz)
    angular_real := fun sign j i z ji hz =>
      (shifted z.re (lateOf sign j hz.1)).angular_real sign j i z ji
        ((domain sign j z (lateOf sign j hz.1)).mp hz)
    angular_imaginary := fun sign j i z ji hz =>
      (shifted z.re (lateOf sign j hz.1)).angular_imaginary sign j i z ji
        ((domain sign j z (lateOf sign j hz.1)).mp hz)
    angular_gap := fun sign j i l z ji il hz =>
      (shifted z.re (lateOf sign j hz.1)).angular_gap sign j i l z ji il
        ((domain sign j z (lateOf sign j hz.1)).mp hz)
    angular_speed := fun sign j i z ji hz =>
      (shifted z.re (lateOf sign j hz.1)).angular_speed sign j i z ji
        ((domain sign j z (lateOf sign j hz.1)).mp hz)
    vertical_real_speed := fun sign j i z ji hz =>
      (shifted z.re (lateOf sign j hz.1)).vertical_real_speed sign j i z ji
        ((domain sign j z (lateOf sign j hz.1)).mp hz)
    horizontal_phase := fun sign j => by
      obtain ⟨c, V, h⟩ := H.horizontal_phase sign j
      exact ⟨c, V, fun z hz hu => h z (range sign j z hz) hu⟩
    free_path_jets := fun sign j l r z jl hr hz =>
      (shifted z.re (lateOf sign j hz.1)).free_path_jets sign j l r z jl hr
        ((domain sign j z (lateOf sign j hz.1)).mp hz)
    collar_width_lower := fun sign j u hu => by
      have late := lateOf sign j hu
      rw [(compare sign j u late).2.2.2.2.1]
      exact (shifted u late).collar_width_lower sign j u (midBefore u late)
    collar_width_upper := fun sign j u hu => by
      have late := lateOf sign j hu
      rw [(compare sign j u late).2.2.2.2.1]
      exact (shifted u late).collar_width_upper sign j u (midBefore u late)
    collar_width_quarter := fun sign j u hu => by
      have late := lateOf sign j hu
      rw [(compare sign j u late).2.2.2.2.1]
      exact (shifted u late).collar_width_quarter sign j u (midBefore u late)
    side_width_lower := fun sign j u hu => by
      have late := lateOf sign j hu
      rw [(compare sign j u late).2.2.2.2.2]
      exact (shifted u late).side_width_lower sign j u (midBefore u late)
    rates_positive := fun sign j u hu =>
      (shifted u (lateOf sign j hu)).rates_positive sign j u (midBefore _ (lateOf sign j hu))
    good_equation := fun sign j u hu => by
      have late := lateOf sign j hu
      rw [(compare sign j u late).2.1]
      exact (shifted u late).good_equation sign j u (midBefore u late)
    good_phase := fun sign j u hu => by
      have late := lateOf sign j hu
      rw [(compare sign j u late).2.1]
      exact (shifted u late).good_phase sign j u (midBefore u late)
    side_equation := fun sign j u hu => by
      have late := lateOf sign j hu
      rw [(compare sign j u late).2.2.1]
      exact (shifted u late).side_equation sign j u (midBefore u late)
    side_approximation := fun sign j z hz =>
      (shifted z.re (lateOf sign j hz.1)).side_approximation sign j z
        ((domain sign j z (lateOf sign j hz.1)).mp hz)
    good_cost := fun sign j z hz =>
      (shifted z.re (lateOf sign j hz.1.1)).good_cost sign j z
        ((collar sign j z (lateOf sign j hz.1.1)).mp hz)
    retained_buffer := fun sign j i z ji hz =>
      (shifted z.re (lateOf sign j hz.1)).retained_buffer sign j i z ji
        ((domain sign j z (lateOf sign j hz.1)).mp hz)
    side_buffer := fun sign j z hz =>
      (shifted z.re (lateOf sign j hz.1.1)).side_buffer sign j z
        ((fringe sign j z (lateOf sign j hz.1.1)).mp hz)
    later_ratio := fun sign j i l z ji il hz =>
      (shifted z.re (lateOf sign j hz.1.1)).later_ratio sign j i l z ji il
        ((fringe sign j z (lateOf sign j hz.1.1)).mp hz)
    later_join_cost := fun sign j i z ji hz =>
      (shifted z.re (lateOf sign j hz.1.1)).later_join_cost sign j i z ji
        ((collar sign j z (lateOf sign j hz.1.1)).mp hz)
    exceptional_speed_bound := fun sign j h z hz =>
      (shifted z.re (lateOf sign j hz.1)).exceptional_speed_bound sign j h z
        ((domain sign j z (lateOf sign j hz.1)).mp hz)
    exceptional_large_speed := fun sign j h u hu hc =>
      (shifted u (lateOf sign j hu)).exceptional_large_speed sign j h u (midBefore _ (lateOf sign j hu)) hc
    entering_boundary := fun sign j h u hu => by
      let i : Fin m := ⟨j.val - 1, by omega⟩
      rcases compare sign i u hu with ⟨_, good, _, _, width, _⟩
      rw [(compare sign j u hu).1, good, width]
      exact (shifted u hu).entering_boundary sign j h u (midBefore u hu)
    contours_nested := fun sign j h u hu => by
      let i : Fin m := ⟨j.val + 1, h⟩
      rcases compare sign i u hu with ⟨_, good, _, _, width, _⟩
      rcases compare sign j u hu with ⟨_, _, side, _, _, sw⟩
      rw [side, sw, good, width]
      exact (shifted u hu).contours_nested sign j h u (midBefore u hu)
    inward_positive := fun sign j z hz hp => by
      have late := lateOf sign j hz.1
      rw [(compare sign j z.re late).2.2.1] at hp
      exact (shifted z.re late).inward_positive sign j z ((domain sign j z late).mp hz) hp
    inward_buffer := fun sign j z hz hp => by
      have late := lateOf sign j hz.1
      rw [(compare sign j z.re late).2.2.1] at hp
      exact (shifted z.re late).inward_buffer sign j z ((domain sign j z late).mp hz) hp
    entering_overlap := fun sign j h z hz => by
      let i : Fin m := ⟨j.val - 1, by omega⟩
      have late := lateOf sign i hz.1.1
      exact (domain sign j z late).mpr
        ((shifted z.re late).entering_overlap sign j h ((collar sign i z late).mp hz))
    fringe_overlap := fun sign j h z hz => by
      have late := lateOf sign j hz.1.1
      exact (domain sign ⟨j.val + 1, h⟩ z late).mpr
        ((shifted z.re late).fringe_overlap sign j h ((fringe sign j z late).mp hz))
    root_ray := fun j root sign u hu => by
      have late := lateOf sign j hu
      exact (domain sign j (u : ℂ) late).mpr ((shifted u late).root_ray j root sign u (midBefore u late))
    first_lower := fun j root sign u hu => by
      rw [(compare sign j u hu).1, (compare (!sign) j u hu).2.1]
      exact (shifted u hu).first_lower j root sign u (midBefore u hu) }

#print axioms initialSetup_geometry_at_cut

end Hilbert16.FramePolynomial.ChartRoomAssembly
