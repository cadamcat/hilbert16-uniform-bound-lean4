import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialRootWedge
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.FirstLower
import Hilbert16.PackageProofs.RetainedContours.Construction.Geometry
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryBounds
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
import Hilbert16.PackageProofs.RetainedContours.Construction.Nesting
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # The root band across the real ray -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- Extend the root lower edge to the negative reciprocal-rate height,
keeping the other edges and the collars of the contour construction.
Source: `02-flags.tex:581–630`, `03-separation.tex:115–120`. -/
private def initialRootExtendedRoom
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (compatible : BandCompatible H T.S0) {S : ℝ} (cut : T.S0 < S)
    (sign : Bool) (j : Fin m) : BandRoom sign := by
  let room := T.room compatible cut sign j
  let lower (u : ℝ) :=
    if j.val = 0 then frz (fun v => -(1 / P.rate j v)) S u else room.lower u
  refine { room with
    lower := lower
    continuous_lower := ?_
    ordered := ?_ }
  · by_cases root : j.val = 0
    · simp only [lower, ite_eq_left root]
      apply frz_continuous _ cut
      exact (continuousOn_const.div (rate_continuous P j).continuousOn
        (fun v hv => ((T.reg hv).rate_pos' j).ne')).neg
    · simpa only [lower, ite_eq_right root] using room.continuous_lower
  · intro u late
    obtain ⟨entry, settings, outer⟩ := room.ordered u late
    refine ⟨?_, settings, outer⟩
    by_cases root : j.val = 0
    · have late' : S < u := late
      simp only [lower, ite_eq_left root, frz_of_le late'.le]
      obtain ⟨positive, narrow⟩ := room.collar_small u late
      have radius := div_pos one_pos ((T.reg (cut.trans late')).rate_pos' j)
      linarith
    · simpa only [lower, ite_eq_right root] using entry

/-- The contour geometry also admits the root band down to the negative
reciprocal-rate height. The retained buffers and inward barrier extend
over this short wedge across the real ray. The side, upper contour and
both widths are those of the original contour setup. The prescribed error
modulus and jet order continue to control the extended geometry.
Source `02-flags.tex:581–630`, `03-separation.tex:115–120,276–277`. -/
theorem initialRootExtendedGeometry_with_controls
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (compatible : BandCompatible H T.S0) {S : ℝ} (cut : T.S0 < S)
    (pathStart : P.start ≤ S)
    (dominance : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ T.w)
    (E : VanishingModulus) (errors : ErrorControl T E) :
    ∃ G : AngularGeometry P, G.commonStart = S ∧
      (∀ sign j, G.determination sign j = D sign j) ∧ G.epsilon = T.ε ∧
      (∀ sign j u, S < u → j.val = 0 → (G.room sign j).lower u = -(1 / P.rate j u)) ∧
      (∀ sign j, (T.room compatible cut sign j).domain ⊆ (G.room sign j).domain) ∧
      G.constant = T.Cg ∧ G.bufferPower = 8 ∧ G.sidePower = T.K ∧ G.sideWeight = T.w ∧
      G.error = E ∧ G.jetOrder = N ∧
      ∀ sign j,
        (G.room sign j).good = frz (T.good sign j) S ∧
        (G.room sign j).side = frz (T.side sign j) S ∧
        (G.room sign j).upper = frz (T.upr sign j) S ∧
        (G.room sign j).collarWidth = T.cw j ∧ (G.room sign j).sideWidth = T.sw j := by
  let base := T.geometry compatible cut pathStart dominance E errors
  let room := initialRootExtendedRoom T compatible cut
  have rootLower (sign : Bool) (j : Fin m) {u : ℝ} (late : S < u) (root : j.val = 0) :
      (room sign j).lower u = -(1 / P.rate j u) := by
    simp only [room, initialRootExtendedRoom, ite_eq_left root, frz_of_le late.le]
  have baseRoot (sign : Bool) (j : Fin m) {u : ℝ} (late : S < u) (root : j.val = 0) :
      (base.room sign j).lower u = -(T.good sign j u / 4) := by
    change frz (T.lowerF sign j) S u = _
    rw [frz_of_le late.le, Setup.lowerF, dite_eq_left root]
  have otherLower (sign : Bool) (j : Fin m) (u : ℝ) (other : j.val ≠ 0) :
      (room sign j).lower u = (base.room sign j).lower u := by
    simp only [room, initialRootExtendedRoom, ite_eq_right other, base, Setup.geometry]
  have included (sign : Bool) (j : Fin m) {z : ℂ} (inside : z ∈ (base.room sign j).domain) :
      z ∈ (room sign j).domain := by
    have late : S < z.re := inside.1
    refine ⟨late, ?_, inside.2.2⟩
    by_cases root : j.val = 0
    · rw [rootLower sign j late root]
      have lower := inside.2.1
      change (base.room sign j).lower z.re < signedHeight sign z at lower
      rw [baseRoot sign j late root] at lower
      have goodBound := (T.good_bounds sign j (cut.trans late)).2
      have radius := div_pos one_pos ((T.reg (cut.trans late)).rate_pos' j)
      rw [← mul_one_div] at goodBound
      linarith
    · rw [otherLower sign j z.re root]
      exact inside.2.1
  have extra (sign : Bool) (j : Fin m) {z : ℂ} (inside : z ∈ (room sign j).domain)
      (outside : z ∉ (base.room sign j).domain) :
      j.val = 0 ∧ signedHeight sign z < 0 ∧ |signedHeight sign z| ≤ 1 / P.rate j z.re := by
    have late : S < z.re := inside.1
    have lower := inside.2.1
    change (room sign j).lower z.re < signedHeight sign z at lower
    have root : j.val = 0 := by
      by_contra other
      rw [otherLower sign j z.re other] at lower
      exact outside ⟨late, lower, inside.2.2⟩
    have oldLower : signedHeight sign z ≤ (base.room sign j).lower z.re :=
      le_of_not_gt fun h => outside ⟨late, h, inside.2.2⟩
    rw [baseRoot sign j late root] at oldLower
    have negative : signedHeight sign z < 0 := by
      have goodPositive := T.good_pos sign j (cut.trans late)
      linarith
    rw [rootLower sign j late root] at lower
    exact ⟨root, negative, by rw [abs_of_neg negative]; linarith⟩
  have broad (sign : Bool) (j : Fin m) {z : ℂ} (inside : z ∈ (room sign j).domain) :
      |signedHeight sign z| ≤ 2 / P.rate j z.re := by
    by_cases old : z ∈ (base.room sign j).domain
    · exact (Setup.room_point compatible cut old).2.2.1
    · have late : S < z.re := inside.1
      have rate := (T.reg (cut.trans late)).rate_pos' j
      exact (extra sign j inside old).2.2.trans
        (div_le_div_of_nonneg_right (by norm_num) rate.le)
  have range (sign : Bool) (j : Fin m) {z : ℂ} (inside : z ∈ (room sign j).domain) :
      z ∈ angularRange P j width start := by
    have late : S < z.re := inside.1
    have h := (mem_angularRange_atHeight sign).mpr
      ⟨T.start_lt (cut.trans late), in_range (T.reg (cut.trans late)) T.hw (broad sign j inside)⟩
    simpa only [atHeight_signedHeight] using h
  have oldCollar (sign : Bool) (j : Fin m) {z : ℂ} (inside : z ∈ (room sign j).collar) :
      z ∈ (base.room sign j).collar := by
    refine ⟨?_, inside.2⟩
    by_contra outside
    have neg := (extra sign j inside.1 outside).2.1
    have small := (room sign j).collar_small z.re inside.1.1
    have lower := (abs_lt.mp inside.2).1
    linarith
  have oldFringe (sign : Bool) (j : Fin m) {z : ℂ} (inside : z ∈ (room sign j).fringe) :
      z ∈ (base.room sign j).fringe := by
    refine ⟨?_, inside.2⟩
    by_contra outside
    have neg := (extra sign j inside.1 outside).2.1
    have small := (room sign j).collar_small z.re inside.1.1
    linarith only [neg, small.1, small.2, inside.2.1]
  let G : AngularGeometry P := {
      base with
      room := room
      domain_inside := fun sign j z hz => H.determination_domain sign j (range sign j hz)
      path_domain := fun sign j z hz => H.path_domain j (range sign j hz)
      angular_width := fun sign j z hz => by
        have late : S < z.re := hz.1
        change |z.im| ≤ T.Cg / P.rate j z.re
        rw [show |z.im| = |signedHeight sign z| by rw [signedHeight, abs_mul, abs_lateralSign, one_mul]]
        exact (broad sign j hz).trans (div_le_div_of_nonneg_right (by linarith [T.Cg_ge.1])
          ((T.reg (cut.trans late)).rate_pos' j).le)
      angular_real := fun sign j i z ji hz =>
        (H.angular_real sign j i z ji (range sign j hz)).trans (errors.angular _ (cut.trans hz.1))
      angular_imaginary := fun sign j i z ji hz => by
        have late : T.S0 < z.re := cut.trans hz.1
        exact (H.angular_imaginary sign j i z ji (range sign j hz)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (errors.angular _ late) (abs_nonneg _))
            ((T.reg late).rate_pos' i).le)
      angular_gap := fun sign j i l z ji il hz => by
        have late : T.S0 < z.re := cut.trans hz.1
        exact (H.angular_gap sign j i l z ji il (range sign j hz)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (errors.angular _ late) (abs_nonneg _))
            (sub_nonneg.mpr ((T.reg late).rate_lt il).le))
      angular_speed := fun sign j i z ji hz => by
        have late : T.S0 < z.re := cut.trans hz.1
        exact (H.angular_speed sign j i z ji (range sign j hz)).trans
          (mul_le_mul_of_nonneg_right (errors.angular _ late) ((T.reg late).rate_pos' i).le)
      vertical_real_speed := fun sign j i z ji hz => by
        have late : T.S0 < z.re := cut.trans hz.1
        exact (H.vertical_real_speed sign j i z ji (range sign j hz)).trans
          (mul_le_mul_of_nonneg_right (errors.angular _ late) ((T.reg late).rate_pos' i).le)
      horizontal_phase := fun sign j => by
        obtain ⟨a, U, h⟩ := H.horizontal_phase sign j
        exact ⟨a, U, fun z hz past => h z (range sign j hz) past⟩
      free_path_jets := fun sign j l r z jl hr hz => by
        have late : T.S0 < z.re := cut.trans hz.1
        have positive := (H.positive (F.freeNode l) z.re (T.start_lt late)).1
        exact (H.free_jets j l r z jl hr (range sign j hz)).trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right T.HC_le_Cg (by linarith)))
      side_approximation := fun _ _ z _ => by
        simp only [base, Setup.geometry, sub_self, norm_zero]
        exact E.nonnegative z.re
      good_cost := fun sign j z hz => base.good_cost sign j z (oldCollar sign j hz)
      retained_buffer := fun sign j i z ji hz => by
        by_cases old : z ∈ (base.room sign j).domain
        · exact base.retained_buffer sign j i z ji old
        · have late : T.S0 < z.re := cut.trans hz.1
          have h := (initialBand_unit_height_buffer T sign j late (extra sign j hz old).2.2).1 i ji
          simpa only [base, Setup.geometry, atHeight_signedHeight] using h
      side_buffer := fun sign j z hz => base.side_buffer sign j z (oldFringe sign j hz)
      later_ratio := fun sign j i l z ji il hz => base.later_ratio sign j i l z ji il (oldFringe sign j hz)
      later_join_cost := fun sign j i z ji hz => base.later_join_cost sign j i z ji (oldCollar sign j hz)
      exceptional_speed_bound := fun sign j nonroot z hz => by
        have old : z ∈ (base.room sign j).domain := by
          by_contra outside
          exact (Nat.ne_of_gt nonroot) (extra sign j hz outside).1
        exact base.exceptional_speed_bound sign j nonroot z old
      entering_boundary := fun sign j nonroot u hu => by
        rw [otherLower sign j u (Nat.ne_of_gt nonroot)]
        exact base.entering_boundary sign j nonroot u hu
      inward_positive := fun sign j z hz beforeSide => by
        by_cases old : z ∈ (base.room sign j).domain
        · exact base.inward_positive sign j z old beforeSide
        · have late : T.S0 < z.re := cut.trans hz.1
          have h := (initialBand_unit_height_buffer T sign j late (extra sign j hz old).2.2).2.1
          simpa only [base, Setup.geometry, atHeight_signedHeight] using h
      inward_buffer := fun sign j z hz belowSide => by
        by_cases old : z ∈ (base.room sign j).domain
        · exact base.inward_buffer sign j z old belowSide
        · have late : T.S0 < z.re := cut.trans hz.1
          have h := (initialBand_unit_height_buffer T sign j late (extra sign j hz old).2.2).2.2
          simpa only [base, Setup.geometry, atHeight_signedHeight] using h
      entering_overlap := fun sign j h z hz =>
        included sign j (base.entering_overlap sign j h (oldCollar sign _ hz))
      fringe_overlap := fun sign j h z hz =>
        included sign _ (base.fringe_overlap sign j h (oldFringe sign j hz))
      root_ray := fun j root sign u late => included sign j (base.root_ray j root sign u late)
      first_lower := fun j root sign u late => by
        have late' : S < u := late
        change -(room sign j).lower u ≤ frz (T.good (!sign) j) S u
        rw [rootLower sign j late' root, neg_neg, frz_of_le late'.le]
        exact (T.good_bounds (!sign) j (cut.trans late')).1 }
  exact ⟨G, rfl, fun _ _ => rfl, rfl, fun sign j u late root => rootLower sign j late root,
    included, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Extending the root lower edge keeps the original contours and widths.
Source `02-flags.tex:581–630`, `03-separation.tex:115–120,276–277`. -/
theorem initialRootExtendedGeometry_with_contours
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (compatible : BandCompatible H T.S0) {S : ℝ} (cut : T.S0 < S)
    (pathStart : P.start ≤ S)
    (dominance : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ T.w)
    (E : VanishingModulus) (errors : ErrorControl T E) :
    ∃ G : AngularGeometry P, G.commonStart = S ∧
      (∀ sign j, G.determination sign j = D sign j) ∧ G.epsilon = T.ε ∧
      (∀ sign j u, S < u → j.val = 0 → (G.room sign j).lower u = -(1 / P.rate j u)) ∧
      (∀ sign j, (T.room compatible cut sign j).domain ⊆ (G.room sign j).domain) ∧
      G.constant = T.Cg ∧ G.bufferPower = 8 ∧ G.sidePower = T.K ∧ G.sideWeight = T.w ∧
      ∀ sign j,
        (G.room sign j).good = frz (T.good sign j) S ∧
        (G.room sign j).side = frz (T.side sign j) S ∧
        (G.room sign j).upper = frz (T.upr sign j) S ∧
        (G.room sign j).collarWidth = T.cw j ∧ (G.room sign j).sideWidth = T.sw j := by
  obtain ⟨G, starts, det, angles, lower, subset, constant, buffer, power, weight, _, _, contours⟩ :=
    initialRootExtendedGeometry_with_controls T compatible cut pathStart dominance E errors
  exact ⟨G, starts, det, angles, lower, subset, constant, buffer, power, weight, contours⟩

/-- Extending the root lower edge preserves the original room domains.
Source `02-flags.tex:581–630` and `03-separation.tex:115–120,276–277`. -/
theorem initialRootExtendedGeometry_exists
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (compatible : BandCompatible H T.S0) {S : ℝ} (cut : T.S0 < S)
    (pathStart : P.start ≤ S)
    (dominance : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ T.w)
    (E : VanishingModulus) (errors : ErrorControl T E) :
    ∃ G : AngularGeometry P, G.commonStart = S ∧
      (∀ sign j, G.determination sign j = D sign j) ∧ G.epsilon = T.ε ∧
      (∀ sign j u, S < u → j.val = 0 → (G.room sign j).lower u = -(1 / P.rate j u)) ∧
      ∀ sign j, (T.room compatible cut sign j).domain ⊆ (G.room sign j).domain := by
  obtain ⟨G, starts, det, angles, lower, subset, _⟩ :=
    initialRootExtendedGeometry_with_contours T compatible cut pathStart dominance E errors
  exact ⟨G, starts, det, angles, lower, subset⟩

#print axioms initialRootExtendedGeometry_with_controls
#print axioms initialRootExtendedGeometry_with_contours
#print axioms initialRootExtendedGeometry_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
