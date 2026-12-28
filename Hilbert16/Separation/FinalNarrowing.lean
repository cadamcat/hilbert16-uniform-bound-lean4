import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
import Hilbert16.Separation.AngularControls
import Hilbert16.Separation.InwardRooms
/-!
Replacing the final side while retaining every good contour and the
original extra room gives a complete angular geometry and narrowing.
The numerical controls are prepared beforehand; all raw determinations
and selected inner joins remain exact. Source: §3, lines 413–433.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} {p : Fin m}

/-- Data for an inward final side, including its actual defining function
and both quantitative width bounds after numerical controls are enlarged. -/
structure FinalSideData (geometry : AngularGeometry P) (p : Fin m) where
  last : p.val + 1 = m
  side : Bool → ℝ → ℝ
  continuous_side : ∀ sign, Continuous (side sign)
  between : ∀ sign u, geometry.commonStart < u →
    side sign u ∈ Ioo ((geometry.room sign p).good u) ((geometry.room sign p).side u)
  defining : Bool → ℂ → ℂ
  zero : ∀ sign u, geometry.commonStart < u → (defining sign (atHeight sign u (side sign u))).re = 0
  approximation : ∀ sign z, z ∈ (geometry.room sign p).domain →
    ‖defining sign z - (geometry.determination sign p).barrier p geometry.sideWeight
      geometry.sidePower z‖ ≤ geometry.error.value z.re
  positive : ∀ sign z, z ∈ (geometry.room sign p).domain →
    signedHeight sign z < side sign z.re → 0 < (defining sign z).re
  collar_lower : ∀ sign u, geometry.commonStart < u →
    geometry.epsilon p / (geometry.constant * (P.rate p u) ^ 2) ≤
      min ((geometry.room sign p).collarWidth u) ((side sign u - (geometry.room sign p).good u) / 4)
  side_width_lower : ∀ sign u, geometry.commonStart < u →
    1 / (geometry.constant * P.rate p u * (1 + P.referenceLog p u) ^ geometry.bufferPower) ≤
      min ((geometry.room sign p).sideWidth u) ((side sign u - (geometry.room sign p).good u) / 4)

/-- Change only the side and widths of the final room. Its original
start, lower, good and upper contours remain definitionally unchanged. -/
noncomputable def finalReplacementRoom {geometry : AngularGeometry P}
    (D : FinalSideData geometry p) (sign : Bool) (j : Fin m) : BandRoom sign := by
  let narrowed := inwardRoom (geometry.room sign p) (geometry.room sign p).start
    (D.side sign) le_rfl (D.continuous_side sign)
      (fun u hu => D.between sign u (by rwa [geometry.common_start] at hu))
  exact { geometry.room sign j with
    side := fun u => if j = p then D.side sign u else (geometry.room sign j).side u
    collarWidth := fun u => if j = p then narrowed.collarWidth u else (geometry.room sign j).collarWidth u
    sideWidth := fun u => if j = p then narrowed.sideWidth u else (geometry.room sign j).sideWidth u
    continuous_side := by
      split_ifs
      · exact D.continuous_side sign
      · exact (geometry.room sign j).continuous_side
    collar_positive := by
      intro u hu
      by_cases hj : j = p
      · subst j
        simpa only [ite_true] using narrowed.collar_positive u hu
      · simpa only [ite_eq_right hj] using (geometry.room sign j).collar_positive u hu
    side_positive := by
      intro u hu
      by_cases hj : j = p
      · subst j
        simpa only [ite_true] using narrowed.side_positive u hu
      · simpa only [ite_eq_right hj] using (geometry.room sign j).side_positive u hu
    collar_small := by
      intro u hu
      by_cases hj : j = p
      · subst j
        simpa only [ite_true, narrowed, inwardRoom] using narrowed.collar_small u hu
      · simpa only [ite_eq_right hj] using (geometry.room sign j).collar_small u hu
    ordered := by
      intro u hu
      by_cases hj : j = p
      · subst j
        simpa only [ite_true, narrowed, inwardRoom] using narrowed.ordered u hu
      · simpa only [ite_eq_right hj] using (geometry.room sign j).ordered u hu }

/-- The final side data produce a complete angular geometry. All
inherited quantitative, overlap and entering-boundary clauses are proved. -/
noncomputable def finalSideGeometry {geometry : AngularGeometry P}
    (D : FinalSideData geometry p) : AngularGeometry P := by
  let room := finalReplacementRoom D
  have hcollarWidth (sign : Bool) (j : Fin m) (u : ℝ) :
      (room sign j).collarWidth u ≤ (geometry.room sign j).collarWidth u := by
    change (if j = p then min ((geometry.room sign p).collarWidth u)
      ((D.side sign u - (geometry.room sign p).good u) / 4) else
      (geometry.room sign j).collarWidth u) ≤ (geometry.room sign j).collarWidth u
    split_ifs with hj
    · subst j
      exact min_le_left _ _
    · exact le_rfl
  have hside (sign : Bool) (j : Fin m) (u : ℝ) (hu : geometry.commonStart < u) :
      (room sign j).side u ≤ (geometry.room sign j).side u := by
    change (if j = p then D.side sign u else _) ≤ _
    split_ifs with hj
    · subst j
      exact (D.between sign u hu).2.le
    · exact le_rfl
  have hcollar (sign : Bool) (j : Fin m) : (room sign j).collar ⊆ (geometry.room sign j).collar := by
    rintro z ⟨hz, hc⟩
    exact ⟨hz, hc.trans_le (hcollarWidth sign j z.re)⟩
  have hfringe (sign : Bool) (j : Fin m) : (room sign j).fringe ⊆ (geometry.room sign j).fringe := by
    rintro z ⟨hz, hlower, hupper⟩
    have hu : geometry.commonStart < z.re := by
      have h : (geometry.room sign j).start < z.re := hz.1
      rwa [geometry.common_start] at h
    exact ⟨hz, by
      have hw := hcollarWidth sign j z.re
      change (geometry.room sign j).good z.re - (room sign j).collarWidth z.re <
        signedHeight sign z at hlower
      linarith, hupper.trans (hside sign j z.re hu)⟩
  exact { geometry with
    room := room
    sideDefining := fun sign j => if j = p then D.defining sign else geometry.sideDefining sign j
    collar_width_lower := by
      intro sign j u hu
      by_cases hj : j = p
      · subst j
        change _ ≤ (if p = p then min _ _ else _)
        rw [ite_eq_left rfl]
        exact D.collar_lower sign u (by
          change (geometry.room sign p).start < u at hu
          rwa [geometry.common_start] at hu)
      · simpa only [room, finalReplacementRoom, ite_eq_right hj] using geometry.collar_width_lower sign j u hu
    collar_width_upper := fun sign j u hu =>
      (hcollarWidth sign j u).trans (geometry.collar_width_upper sign j u hu)
    collar_width_quarter := fun sign j u hu =>
      (hcollarWidth sign j u).trans (geometry.collar_width_quarter sign j u hu)
    side_width_lower := by
      intro sign j u hu
      by_cases hj : j = p
      · subst j
        change _ ≤ (if p = p then min _ _ else _)
        rw [ite_eq_left rfl]
        exact D.side_width_lower sign u (by
          change (geometry.room sign p).start < u at hu
          rwa [geometry.common_start] at hu)
      · simpa only [room, finalReplacementRoom, ite_eq_right hj] using geometry.side_width_lower sign j u hu
    side_equation := by
      intro sign j u hu
      by_cases hj : j = p
      · subst j
        change ((if p = p then D.defining sign else _) (atHeight sign u
          (if p = p then D.side sign u else _))).re = 0
        simp only [ite_true]
        exact D.zero sign u (by
          change (geometry.room sign p).start < u at hu
          rwa [geometry.common_start] at hu)
      · simpa only [room, finalReplacementRoom, ite_eq_right hj] using geometry.side_equation sign j u hu
    side_approximation := by
      intro sign j z hz
      by_cases hj : j = p
      · subst j
        simpa only [ite_true] using D.approximation sign z hz
      · simpa only [ite_eq_right hj] using geometry.side_approximation sign j z hz
    good_cost := fun sign j z hz => geometry.good_cost sign j z (hcollar sign j hz)
    side_buffer := fun sign j z hz => geometry.side_buffer sign j z (hfringe sign j hz)
    later_ratio := fun sign j i l z hji hil hz => geometry.later_ratio sign j i l z hji hil
      (hfringe sign j hz)
    later_join_cost := fun sign j i z hji hz => geometry.later_join_cost sign j i z hji
      (hcollar sign j hz)
    entering_boundary := by
      intro sign j hj u hu
      have hprevious : (⟨j.val - 1, by omega⟩ : Fin m) ≠ p := by
        intro heq
        have hval := congrArg Fin.val heq
        have hlast : p.val + 1 = m := D.last
        have hjlt : j.val < m := j.isLt
        change j.val - 1 = p.val at hval
        omega
      change (geometry.room sign j).lower u = (geometry.room sign ⟨j.val - 1, by omega⟩).good u -
        (if (⟨j.val - 1, by omega⟩ : Fin m) = p then _ else _)
      rw [ite_eq_right hprevious]
      exact geometry.entering_boundary sign j hj u hu
    contours_nested := by
      intro sign j hj u hu
      have hjne : j ≠ p := by
        intro heq
        subst j
        have hlast := D.last
        omega
      change (if j = p then D.side sign u else _) + (if j = p then _ else _) <
        (geometry.room sign ⟨j.val + 1, hj⟩).good u - (room sign ⟨j.val + 1, hj⟩).collarWidth u
      simp only [ite_eq_right hjne]
      exact (geometry.contours_nested sign j hj u hu).trans_le
        (sub_le_sub_left (hcollarWidth sign ⟨j.val + 1, hj⟩ u) _)
    inward_positive := by
      intro sign j z hz hbelow
      by_cases hj : j = p
      · subst j
        change signedHeight sign z < (if p = p then D.side sign z.re else _) at hbelow
        simp only [ite_true] at hbelow ⊢
        exact D.positive sign z hz hbelow
      · change signedHeight sign z < (if j = p then D.side sign z.re else _) at hbelow
        simp only [ite_eq_right hj] at hbelow ⊢
        exact geometry.inward_positive sign j z hz hbelow
    inward_buffer := by
      intro sign j z hz hbelow
      have hu : geometry.commonStart < z.re := by
        have h : (geometry.room sign j).start < z.re := hz.1
        rwa [geometry.common_start] at h
      exact geometry.inward_buffer sign j z hz (hbelow.trans (hside sign j z.re hu))
    entering_overlap := fun sign j hj z hz => geometry.entering_overlap sign j hj
      (hcollar sign _ hz)
    fringe_overlap := fun sign j hj z hz => geometry.fringe_overlap sign j hj
      (hfringe sign j hz) }

/-- The complete final geometry is an actual angular narrowing, with
exact raw logarithms/backgrounds and all selected inner joins preserved. -/
noncomputable def finalSideNarrowing {geometry : AngularGeometry P}
    (D : FinalSideData geometry p) : AngularNarrowing geometry p where
  geometry := finalSideGeometry D
  domains := fun _ _ => subset_rfl
  logarithms := fun _ _ => rfl
  backgrounds := fun _ _ => rfl
  weight := le_rfl
  power := le_rfl
  inner_epsilon := fun _ _ => rfl
  inner_joins := fun _ _ _ _ _ _ => rfl
  inner_rooms := fun _ _ _ hj _ _ => ⟨if_neg (ne_of_lt hj), if_neg (ne_of_lt hj)⟩
  coupled_subset := by
    rintro sign z ⟨j, hjp, hz, hstop⟩
    refine ⟨j, hjp, hz, ?_⟩
    by_cases hj : j < p
    · rw [ite_eq_left hj] at hstop ⊢
      change signedHeight sign z < (geometry.room sign j).good z.re +
        (if j = p then _ else _) at hstop
      simpa only [ite_eq_right (ne_of_lt hj)] using hstop
    · rw [ite_eq_right hj] at hstop ⊢
      change signedHeight sign z < (if p = p then D.side sign z.re else _) at hstop
      simp only [ite_true] at hstop
      have hu : geometry.commonStart < z.re := by
        have h : (geometry.room sign j).start < z.re := hz.1
        rwa [geometry.common_start] at h
      exact hstop.trans (D.between sign z.re hu).2

end Hilbert16.Separation

#print axioms Hilbert16.Separation.finalReplacementRoom
#print axioms Hilbert16.Separation.finalSideGeometry
#print axioms Hilbert16.Separation.finalSideNarrowing
