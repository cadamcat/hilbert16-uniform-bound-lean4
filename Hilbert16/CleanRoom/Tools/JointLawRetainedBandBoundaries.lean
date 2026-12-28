import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCut
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryWithRooms
/-! # Fitting the boundaries of a retained angular family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Hilbert16.OneRateLayers.PathSupply

variable {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}

/-- The next lower boundary is fixed by the preceding good contour
and collar. Equal contours and a smaller preceding collar put the new
lower boundary inside the old band. Source: 02-flags.tex:581–630;
03-separation.tex:106–112,142–147. -/
theorem AngularGeometry.lower_le_of_previous_collar
    (G : AngularGeometry P) (old : AngularGeometry Q) (sign : Bool) (j : Fin m) (positive : 0 < j.val)
    (u : ℝ) (past : G.commonStart < u) (oldPast : old.commonStart < u)
    (good : (G.room sign (⟨j.val - 1, by omega⟩ : Fin m)).good u =
      (old.room sign (⟨j.val - 1, by omega⟩ : Fin m)).good u)
    (width : (G.room sign (⟨j.val - 1, by omega⟩ : Fin m)).collarWidth u ≤
      (old.room sign (⟨j.val - 1, by omega⟩ : Fin m)).collarWidth u) :
    (old.room sign j).lower u ≤ (G.room sign j).lower u := by
  rw [old.entering_boundary sign j positive u oldPast, G.entering_boundary sign j positive u past, good]
  exact sub_le_sub_left width _

/-- Fit the upper boundaries to the old bands when the later sides
and their widths already fit there. The first band's lower boundary
can be fitted at the same time because both first bands contain the
real ray. All contours and widths remain those of the later geometry.
Source: 02-flags.tex:581–630; 03-separation.tex:106–112,142–147;
04-calculus.tex:34–77,95–109. -/
theorem AngularGeometry.exists_rooms_inside_older
    (G : AngularGeometry P) (old : AngularGeometry Q)
    (starts : old.commonStart ≤ G.commonStart)
    (enter : ∀ sign (j : Fin m) u, 0 < j.val → G.commonStart < u →
      (old.room sign j).lower u ≤ (G.room sign j).lower u)
    (clear : ∀ sign j u, G.commonStart < u →
      (G.room sign j).side u + (G.room sign j).sideWidth u < (old.room sign j).upper u) :
    ∃ B : AngularGeometry P, B.commonStart = G.commonStart ∧ B.determination = G.determination ∧
      B.sideWeight = G.sideWeight ∧ B.sidePower = G.sidePower ∧ B.epsilon = G.epsilon ∧
      B.constant = G.constant ∧ B.error = G.error ∧ B.jetOrder = G.jetOrder ∧
      B.polylogPower = G.polylogPower ∧ B.bufferPower = G.bufferPower ∧
      ∀ sign j,
        (B.room sign j).domain ⊆ (G.room sign j).domain ∧ (B.room sign j).domain ⊆ (old.room sign j).domain ∧
        (B.room sign j).good = (G.room sign j).good ∧ (B.room sign j).side = (G.room sign j).side ∧
        (B.room sign j).sideWidth = (G.room sign j).sideWidth ∧
        (B.room sign j).collarWidth = (G.room sign j).collarWidth ∧
        (∀ u, (G.room sign j).lower u ≤ (B.room sign j).lower u) ∧
        ∀ u, (B.room sign j).upper u ≤ (G.room sign j).upper u := by
  classical
  let lower (sign : Bool) (j : Fin m) (u : ℝ) :=
    if j.val = 0 then max ((G.room sign j).lower u) ((old.room sign j).lower u) else (G.room sign j).lower u
  have lowerG (sign : Bool) (j : Fin m) (u : ℝ) : (G.room sign j).lower u ≤ lower sign j u := by
    by_cases root : j.val = 0 <;> simp [lower, root]
  have lowerOld (sign : Bool) (j : Fin m) (u : ℝ) (past : G.commonStart < u) :
      (old.room sign j).lower u ≤ lower sign j u := by
    by_cases root : j.val = 0
    · simp [lower, root]
    · simpa only [lower, if_neg root] using enter sign j u (Nat.pos_of_ne_zero root) past
  have oldStart (sign : Bool) (j : Fin m) (u : ℝ) (past : G.commonStart < u) :
      (old.room sign j).start < u := ((old.common_start sign j).trans_le starts).trans_lt past
  have rootLower (sign : Bool) (j : Fin m) (root : j.val = 0) (u : ℝ) (past : G.commonStart < u) :
      lower sign j u < 0 := by
    have oldRay := old.root_ray j root sign u (oldStart sign j u past)
    have newRay := G.root_ray j root sign u ((G.common_start sign j).trans_lt past)
    simp only [lower, root, if_pos, max_lt_iff]
    exact ⟨by simpa [signedHeight] using newRay.2.1, by simpa [signedHeight] using oldRay.2.1⟩
  let room (sign : Bool) (j : Fin m) : BandRoom sign := {
    G.room sign j with
    lower := lower sign j
    upper := fun u => min ((G.room sign j).upper u) ((old.room sign j).upper u)
    continuous_lower := by
      by_cases root : j.val = 0
      · simpa [lower, root] using (G.room sign j).continuous_lower.max (old.room sign j).continuous_lower
      · simpa [lower, root] using (G.room sign j).continuous_lower
    continuous_upper := (G.room sign j).continuous_upper.min (old.room sign j).continuous_upper
    ordered := by
      intro u after
      have past : G.commonStart < u := G.common_start sign j ▸ after
      obtain ⟨lo, mid, hi⟩ := (G.room sign j).ordered u after
      refine ⟨?_, mid, lt_min hi (clear sign j u past)⟩
      by_cases root : j.val = 0
      · have inner := (G.room sign j).collar_small u after
        linarith [rootLower sign j root u past]
      · simpa only [lower, if_neg root] using lo }
  have inside (sign : Bool) (j : Fin m) : (room sign j).domain ⊆ (G.room sign j).domain := by
    intro z hz
    exact ⟨hz.1, (lowerG sign j z.re).trans_lt hz.2.1, hz.2.2.trans_le (min_le_left _ _)⟩
  have older (sign : Bool) (j : Fin m) : (room sign j).domain ⊆ (old.room sign j).domain := by
    intro z hz
    have past : G.commonStart < z.re := G.common_start sign j ▸ hz.1
    exact ⟨oldStart sign j z.re past, (lowerOld sign j z.re past).trans_lt hz.2.1, hz.2.2.trans_le (min_le_right _ _)⟩
  have entering (sign : Bool) (j : Fin m) (positive : 0 < j.val) (u : ℝ) (past : G.commonStart < u) :
      (room sign j).lower u = (room sign ⟨j.val - 1, by omega⟩).good u -
        (room sign ⟨j.val - 1, by omega⟩).collarWidth u := by
    simpa only [room, lower, if_neg (Nat.ne_of_gt positive)] using G.entering_boundary sign j positive u past
  have overlap (sign : Bool) (j : Fin m) (next : j.val + 1 < m) (z : ℂ)
      (past : G.commonStart < z.re)
      (above : (room sign j).good z.re - (room sign j).collarWidth z.re < signedHeight sign z)
      (below : signedHeight sign z ≤ (room sign j).side z.re) :
      z ∈ (room sign ⟨j.val + 1, next⟩).domain := by
    let l : Fin m := ⟨j.val + 1, next⟩
    have pos : 0 < l.val := Nat.zero_lt_succ _
    have after : (room sign l).start < z.re := (G.common_start sign l).trans_lt past
    have afterJ : (G.room sign j).start < z.re := (G.common_start sign j).trans_lt past
    refine ⟨after, ?_, ?_⟩
    · have previous : (⟨l.val - 1, by omega⟩ : Fin m) = j := by apply Fin.ext; simp [l]
      rw [entering sign l pos z.re past, previous]
      exact above
    · have distance := G.contours_nested sign j next z.re past
      have widths := (room sign l).collar_positive z.re after
      have sideJ := (G.room sign j).side_positive z.re afterJ
      have sideL := (room sign l).side_positive z.re after
      obtain ⟨_, mid, high⟩ := (room sign l).ordered z.re after
      change signedHeight sign z ≤ (G.room sign j).side z.re at below
      change (G.room sign l).good z.re + (G.room sign l).collarWidth z.re <
        (G.room sign l).side z.re - (G.room sign l).sideWidth z.re at mid
      change 0 < (G.room sign l).collarWidth z.re at widths
      change 0 < (G.room sign l).sideWidth z.re at sideL
      change (G.room sign l).side z.re + (G.room sign l).sideWidth z.re < _ at high
      linarith
  obtain ⟨B, bands, start, det, side, power, angle, constant, error, order, logPower, buffer⟩ :=
    AngularGeometry.exists_withRooms G room G.bufferPower le_rfl G.common_start
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) inside (fun _ _ _ _ => le_rfl)
      (fun sign j u past => G.side_width_lower sign j u ((G.common_start sign j).trans_lt past))
      entering (by
        intro sign j pos z hz
        let prev : Fin m := ⟨j.val - 1, by omega⟩
        have next : prev.val + 1 < m := by dsimp [prev]; omega
        have after : G.commonStart < z.re := G.common_start sign prev ▸ hz.1.1
        have below : signedHeight sign z ≤ (room sign prev).side z.re := by
          have ht := (abs_lt.mp hz.2).2
          have ordered := (room sign prev).ordered z.re hz.1.1
          linarith [(room sign prev).side_positive z.re hz.1.1, ordered.2.1]
        have result := overlap sign prev next z after (by linarith [(abs_lt.mp hz.2).1]) below
        have index : (⟨prev.val + 1, next⟩ : Fin m) = j := by apply Fin.ext; dsimp [prev]; omega
        rwa [index] at result) (by
        intro sign j next z hz
        exact overlap sign j next z (G.common_start sign j ▸ hz.1.1) hz.2.1 hz.2.2) (by
        intro j root sign u past
        have after : (room sign j).start < u := (G.common_start sign j).trans_lt past
        have small := (room sign j).collar_small u after
        have positive := (room sign j).collar_positive u after
        have width := (room sign j).side_positive u after
        obtain ⟨_, below, above⟩ := (room sign j).ordered u after
        have height : signedHeight sign (u : ℂ) = 0 := by simp [signedHeight]
        refine ⟨by simpa only [Complex.ofReal_re] using after, ?_, ?_⟩
        · rw [Complex.ofReal_re, height]
          exact rootLower sign j root u past
        · rw [Complex.ofReal_re, height]
          linarith [small.1]) (by
        intro j root sign u past
        exact (neg_le_neg (lowerG sign j u)).trans (G.first_lower j root sign u past))
  refine ⟨B, start, det, side, power, angle, constant, error, order, logPower, buffer, ?_⟩
  rw [bands]
  exact fun sign j => ⟨inside sign j, older sign j, rfl, rfl, rfl, rfl, lowerG sign j, fun _ => min_le_left _ _⟩

#print axioms AngularGeometry.lower_le_of_previous_collar
#print axioms AngularGeometry.exists_rooms_inside_older

end Hilbert16.Blueprint
