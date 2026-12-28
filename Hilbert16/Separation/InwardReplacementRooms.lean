import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
import Hilbert16.Separation.InwardRooms
/-!
An inward side shrinks its collar and raises the next entering boundary.
A continuous maximum expresses that boundary without imposing regularity
on the original collar width. All rooms and overlaps remain admitted.
Source: §3, lines 413–433.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} {p : Fin m}

/-- Continuous prescribed sides strictly inside the original sides and
strictly outside the retained good contours. -/
structure InwardRoomData (geometry : AngularGeometry P) (p : Fin m) where
  side : Bool → ℝ → ℝ
  continuous_side : ∀ sign, Continuous (side sign)
  between : ∀ sign u, geometry.commonStart < u →
    side sign u ∈ Ioo ((geometry.room sign p).good u) ((geometry.room sign p).side u)

/-- Shrink the current side and widths, raising only the successor's
lower boundary. Every other angular function remains unchanged. -/
noncomputable def inwardReplacementRoom {geometry : AngularGeometry P}
    (D : InwardRoomData geometry p) (sign : Bool) (j : Fin m) : BandRoom sign := by
  let narrowed := inwardRoom (geometry.room sign p) (geometry.room sign p).start
    (D.side sign) le_rfl (D.continuous_side sign)
      (fun u hu => D.between sign u (by rwa [geometry.common_start] at hu))
  exact { geometry.room sign j with
    lower := fun u => if j.val = p.val + 1 then
      max ((geometry.room sign j).lower u)
        ((geometry.room sign p).good u - (D.side sign u - (geometry.room sign p).good u) / 4)
      else (geometry.room sign j).lower u
    side := fun u => if j = p then D.side sign u else (geometry.room sign j).side u
    collarWidth := fun u => if j = p then narrowed.collarWidth u else (geometry.room sign j).collarWidth u
    sideWidth := fun u => if j = p then narrowed.sideWidth u else (geometry.room sign j).sideWidth u
    continuous_lower := by
      split_ifs
      · exact (geometry.room sign j).continuous_lower.max
          ((geometry.room sign p).continuous_good.sub
            (((D.continuous_side sign).sub (geometry.room sign p).continuous_good).div_const 4))
      · exact (geometry.room sign j).continuous_lower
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
        have hnot : p.val ≠ p.val + 1 := by omega
        simpa only [ite_true, ite_eq_right hnot, narrowed, inwardRoom] using narrowed.ordered u hu
      · simp only [ite_eq_right hj]
        refine ⟨?_, ((geometry.room sign j).ordered u hu).2⟩
        split_ifs with hnext
        · apply max_lt ((geometry.room sign j).ordered u hu).1
          have hcommon : geometry.commonStart < u := by rwa [geometry.common_start] at hu
          have hpnext : p.val + 1 < m := by omega
          have heq : (⟨p.val + 1, hpnext⟩ : Fin m) = j := Fin.ext hnext.symm
          have hnest := geometry.contours_nested sign p hpnext u hcommon
          rw [heq] at hnest
          have hpstart : (geometry.room sign p).start < u := by rwa [geometry.common_start]
          have horder := ((geometry.room sign p).ordered u hpstart).2.1
          have hwidth := (geometry.room sign p).side_positive u hpstart
          have hcollar := (geometry.room sign p).collar_positive u hpstart
          have hgap := (D.between sign u hcommon).1
          linarith
        · exact ((geometry.room sign j).ordered u hu).1 }

/-- Every replaced room is a subset of its original room. -/
theorem inwardReplacementRoom_domain_subset {geometry : AngularGeometry P}
    (D : InwardRoomData geometry p) (sign : Bool) (j : Fin m) :
    (inwardReplacementRoom D sign j).domain ⊆ (geometry.room sign j).domain := by
  rintro z ⟨hstart, hlower, hupper⟩
  refine ⟨hstart, ?_, hupper⟩
  change (if j.val = p.val + 1 then max _ _ else _) < signedHeight sign z at hlower
  split_ifs at hlower
  · exact (le_max_left _ _).trans_lt hlower
  · exact hlower

/-- Both new widths are no larger than their original widths. -/
theorem inwardReplacementRoom_width_le {geometry : AngularGeometry P}
    (D : InwardRoomData geometry p) (sign : Bool) (j : Fin m) (u : ℝ) :
    (inwardReplacementRoom D sign j).collarWidth u ≤ (geometry.room sign j).collarWidth u ∧
      (inwardReplacementRoom D sign j).sideWidth u ≤ (geometry.room sign j).sideWidth u := by
  change (if j = p then min _ _ else _) ≤ _ ∧ (if j = p then min _ _ else _) ≤ _
  by_cases hj : j = p
  · subst j
    simp only [ite_true]
    exact ⟨min_le_left _ _, min_le_left _ _⟩
  · simp only [ite_eq_right hj, le_refl, and_self]

/-- The inward side does not increase any outer contour. -/
theorem inwardReplacementRoom_side_le {geometry : AngularGeometry P}
    (D : InwardRoomData geometry p) (sign : Bool) (j : Fin m) {u : ℝ}
    (hu : geometry.commonStart < u) :
    (inwardReplacementRoom D sign j).side u ≤ (geometry.room sign j).side u := by
  change (if j = p then D.side sign u else _) ≤ _
  split_ifs with hj
  · subst j
    exact (D.between sign u hu).2.le
  · exact le_rfl

/-- Replaced collars remain inside the original collars. -/
theorem inwardReplacementRoom_collar_subset {geometry : AngularGeometry P}
    (D : InwardRoomData geometry p) (sign : Bool) (j : Fin m) :
    (inwardReplacementRoom D sign j).collar ⊆ (geometry.room sign j).collar := by
  rintro z ⟨hz, hc⟩
  exact ⟨inwardReplacementRoom_domain_subset D sign j hz,
    hc.trans_le (inwardReplacementRoom_width_le D sign j z.re).1⟩

/-- Replaced fringes remain inside the original fringes. -/
theorem inwardReplacementRoom_fringe_subset {geometry : AngularGeometry P}
    (D : InwardRoomData geometry p) (sign : Bool) (j : Fin m) :
    (inwardReplacementRoom D sign j).fringe ⊆ (geometry.room sign j).fringe := by
  rintro z ⟨hz, hlower, hupper⟩
  have horiginal := inwardReplacementRoom_domain_subset D sign j hz
  have hcommon : geometry.commonStart < z.re := by
    simpa only [geometry.common_start] using horiginal.1
  refine ⟨horiginal, ?_, hupper.trans (inwardReplacementRoom_side_le D sign j hcommon)⟩
  have hw := (inwardReplacementRoom_width_le D sign j z.re).1
  change (geometry.room sign j).good z.re -
    (inwardReplacementRoom D sign j).collarWidth z.re < signedHeight sign z at hlower
  linarith

/-- The successor lower boundary is exactly the new preceding collar
edge throughout the real ray, including when the current index is nonfinal. -/
theorem inwardReplacementRoom_entering_boundary {geometry : AngularGeometry P}
    (D : InwardRoomData geometry p) (sign : Bool) (j : Fin m) (hj : 0 < j.val)
    {u : ℝ} (hu : geometry.commonStart < u) :
    (inwardReplacementRoom D sign j).lower u =
      (inwardReplacementRoom D sign ⟨j.val - 1, by omega⟩).good u -
        (inwardReplacementRoom D sign ⟨j.val - 1, by omega⟩).collarWidth u := by
  let prev : Fin m := ⟨j.val - 1, by omega⟩
  have henter := geometry.entering_boundary sign j hj u hu
  change (geometry.room sign j).lower u =
    (geometry.room sign prev).good u - (geometry.room sign prev).collarWidth u at henter
  by_cases heq : prev = p
  · have hnext : j.val = p.val + 1 := by
      have hval := congrArg Fin.val heq
      change j.val - 1 = p.val at hval
      omega
    change (if j.val = p.val + 1 then max _ _ else _) =
      (geometry.room sign prev).good u - (if prev = p then min _ _ else _)
    rw [ite_eq_left hnext, ite_eq_left heq, heq] at ⊢
    rw [heq] at henter
    rw [henter, max_sub_sub_left]
  · have hnext : j.val ≠ p.val + 1 := by
      intro h
      apply heq
      apply Fin.ext
      change j.val - 1 = p.val
      omega
    change (if j.val = p.val + 1 then max _ _ else _) =
      (geometry.room sign prev).good u - (if prev = p then min _ _ else _)
    rw [ite_eq_right hnext, ite_eq_right heq]
    exact henter

/-- The preceding new collar still lies in the next replaced room. -/
theorem inwardReplacementRoom_entering_overlap {geometry : AngularGeometry P}
    (D : InwardRoomData geometry p) (sign : Bool) (j : Fin m) (hj : 0 < j.val) :
    (inwardReplacementRoom D sign ⟨j.val - 1, by omega⟩).collar ⊆
      (inwardReplacementRoom D sign j).domain := by
  intro z hz
  have hold := geometry.entering_overlap sign j hj
    (inwardReplacementRoom_collar_subset D sign _ hz)
  have hcommon : geometry.commonStart < z.re := by
    have h := hz.1.1
    simpa only [inwardReplacementRoom, geometry.common_start] using h
  refine ⟨hold.1, ?_, hold.2.2⟩
  rw [inwardReplacementRoom_entering_boundary D sign j hj hcommon]
  have hlower := (abs_lt.mp hz.2).1
  linarith

/-- The current new fringe still lies in its successor replaced room. -/
theorem inwardReplacementRoom_fringe_overlap {geometry : AngularGeometry P}
    (D : InwardRoomData geometry p) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) :
    (inwardReplacementRoom D sign j).fringe ⊆
      (inwardReplacementRoom D sign ⟨j.val + 1, hj⟩).domain := by
  intro z hz
  have hold := geometry.fringe_overlap sign j hj
    (inwardReplacementRoom_fringe_subset D sign j hz)
  have hcommon : geometry.commonStart < z.re := by
    have h := hz.1.1
    simpa only [inwardReplacementRoom, geometry.common_start] using h
  refine ⟨hold.1, ?_, hold.2.2⟩
  have hnextpos : 0 < (⟨j.val + 1, hj⟩ : Fin m).val := Nat.succ_pos _
  rw [inwardReplacementRoom_entering_boundary D sign ⟨j.val + 1, hj⟩ hnextpos hcommon]
  have hjlt := j.isLt
  have heq : (⟨(j.val + 1) - 1, by omega⟩ : Fin m) = j := by
    apply Fin.ext
    simp only [Nat.add_sub_cancel_right]
  simpa only [heq] using hz.2.1

end Hilbert16.Separation

#print axioms Hilbert16.Separation.inwardReplacementRoom
#print axioms Hilbert16.Separation.inwardReplacementRoom_domain_subset
#print axioms Hilbert16.Separation.inwardReplacementRoom_entering_boundary
#print axioms Hilbert16.Separation.inwardReplacementRoom_entering_overlap
#print axioms Hilbert16.Separation.inwardReplacementRoom_fringe_overlap
