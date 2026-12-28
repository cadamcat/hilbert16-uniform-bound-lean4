import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top.InwardRooms
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ReplacementRooms
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
/-!
# Complete native geometry for an inward side

The corrected defining function, quantitative widths and successor room
produce an angular narrowing with every original determination retained.
Source: 03-separation.tex:413–433.
-/

open Set Hilbert16.Blueprint
namespace Hilbert16.PackageProofs.HolomorphicProxies
variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} {p : Fin m}

/-- Complete angular geometry for an inward side at any index. Only
its side, widths, defining function and the next entering boundary change. -/
noncomputable def inwardSideGeometry {geometry : AngularGeometry P}
    (side : Bool → ℝ → ℝ) (hcontinuous : ∀ sign, Continuous (side sign))
    (hbetween : ∀ sign u, geometry.commonStart < u →
      side sign u ∈ Ioo ((geometry.room sign p).good u) ((geometry.room sign p).side u))
    (defining : Bool → ℂ → ℂ)
    (hzero : ∀ sign u, geometry.commonStart < u →
      (defining sign (atHeight sign u (side sign u))).re = 0)
    (happrox : ∀ sign z, z ∈ (geometry.room sign p).domain →
      ‖defining sign z - (geometry.determination sign p).barrier p geometry.sideWeight
        geometry.sidePower z‖ ≤ geometry.error.value z.re)
    (hpositive : ∀ sign z, z ∈ (geometry.room sign p).domain →
      signedHeight sign z < side sign z.re → 0 < (defining sign z).re)
    (hcollarLower : ∀ sign u, geometry.commonStart < u →
      geometry.epsilon p / (geometry.constant * (P.rate p u) ^ 2) ≤
        min ((geometry.room sign p).collarWidth u)
          ((side sign u - (geometry.room sign p).good u) / 4))
    (hsideLower : ∀ sign u, geometry.commonStart < u →
      1 / (geometry.constant * P.rate p u * (1 + P.referenceLog p u) ^ geometry.bufferPower) ≤
        min ((geometry.room sign p).sideWidth u)
          ((side sign u - (geometry.room sign p).good u) / 4)) : AngularGeometry P := by
  let room := inwardReplacementRoom side hcontinuous hbetween
  have hdomain (sign : Bool) (j : Fin m) :
      (room sign j).domain ⊆ (geometry.room sign j).domain :=
    inwardReplacementRoom_domain_subset side hcontinuous hbetween sign j
  have hcollar (sign : Bool) (j : Fin m) :
      (room sign j).collar ⊆ (geometry.room sign j).collar :=
    inwardReplacementRoom_collar_subset side hcontinuous hbetween sign j
  have hfringe (sign : Bool) (j : Fin m) :
      (room sign j).fringe ⊆ (geometry.room sign j).fringe :=
    inwardReplacementRoom_fringe_subset side hcontinuous hbetween sign j
  exact { geometry with
    room := room
    sideDefining := fun sign j => if j = p then defining sign else geometry.sideDefining sign j
    domain_inside := fun sign j z hz => geometry.domain_inside sign j (hdomain sign j hz)
    path_domain := fun sign j z hz => geometry.path_domain sign j (hdomain sign j hz)
    angular_width := fun sign j z hz => geometry.angular_width sign j z (hdomain sign j hz)
    angular_real := fun sign j i z hji hz =>
      geometry.angular_real sign j i z hji (hdomain sign j hz)
    angular_imaginary := fun sign j i z hji hz =>
      geometry.angular_imaginary sign j i z hji (hdomain sign j hz)
    angular_gap := fun sign j i l z hji hil hz =>
      geometry.angular_gap sign j i l z hji hil (hdomain sign j hz)
    angular_speed := fun sign j i z hji hz =>
      geometry.angular_speed sign j i z hji (hdomain sign j hz)
    vertical_real_speed := fun sign j i z hji hz =>
      geometry.vertical_real_speed sign j i z hji (hdomain sign j hz)
    horizontal_phase := fun sign j => (geometry.horizontal_phase sign j).imp fun _ =>
      Exists.imp fun _ h z hz hU => h z (hdomain sign j hz) hU
    free_path_jets := fun sign j l r z hji hr hz =>
      geometry.free_path_jets sign j l r z hji hr (hdomain sign j hz)
    collar_width_lower := by
      intro sign j u hu
      by_cases hj : j = p
      · subst j
        change _ ≤ (if p = p then min _ _ else _)
        rw [ite_eq_left rfl]
        exact hcollarLower sign u (by
          change (geometry.room sign p).start < u at hu
          rwa [geometry.common_start] at hu)
      · simpa only [room, inwardReplacementRoom, ite_eq_right hj] using
          geometry.collar_width_lower sign j u hu
    collar_width_upper := fun sign j u hu =>
      (inwardReplacementRoom_width_le side hcontinuous hbetween sign j u).1.trans
        (geometry.collar_width_upper sign j u hu)
    collar_width_quarter := fun sign j u hu =>
      (inwardReplacementRoom_width_le side hcontinuous hbetween sign j u).1.trans
        (geometry.collar_width_quarter sign j u hu)
    side_width_lower := by
      intro sign j u hu
      by_cases hj : j = p
      · subst j
        change _ ≤ (if p = p then min _ _ else _)
        rw [ite_eq_left rfl]
        exact hsideLower sign u (by
          change (geometry.room sign p).start < u at hu
          rwa [geometry.common_start] at hu)
      · simpa only [room, inwardReplacementRoom, ite_eq_right hj] using
          geometry.side_width_lower sign j u hu
    side_equation := by
      intro sign j u hu
      by_cases hj : j = p
      · subst j
        change ((if p = p then defining sign else _) (atHeight sign u
          (if p = p then side sign u else _))).re = 0
        simp only [ite_true]
        exact hzero sign u (by
          change (geometry.room sign p).start < u at hu
          rwa [geometry.common_start] at hu)
      · simpa only [room, inwardReplacementRoom, ite_eq_right hj] using
          geometry.side_equation sign j u hu
    side_approximation := by
      intro sign j z hz
      by_cases hj : j = p
      · subst j
        simpa only [ite_true] using happrox sign z (hdomain sign p hz)
      · simpa only [ite_eq_right hj] using
          geometry.side_approximation sign j z (hdomain sign j hz)
    good_cost := fun sign j z hz => geometry.good_cost sign j z (hcollar sign j hz)
    retained_buffer := fun sign j i z hji hz =>
      geometry.retained_buffer sign j i z hji (hdomain sign j hz)
    side_buffer := fun sign j z hz => geometry.side_buffer sign j z (hfringe sign j hz)
    later_ratio := fun sign j i l z hji hil hz =>
      geometry.later_ratio sign j i l z hji hil (hfringe sign j hz)
    later_join_cost := fun sign j i z hji hz =>
      geometry.later_join_cost sign j i z hji (hcollar sign j hz)
    exceptional_speed_bound := fun sign j hj z hz =>
      geometry.exceptional_speed_bound sign j hj z (hdomain sign j hz)
    entering_boundary := fun sign j hj _ hu =>
      inwardReplacementRoom_entering_boundary side hcontinuous hbetween sign j hj hu
    contours_nested := by
      intro sign j hj u hu
      have hs := inwardReplacementRoom_side_le side hcontinuous hbetween sign j hu
      have hw := (inwardReplacementRoom_width_le side hcontinuous hbetween sign j u).2
      have hn := (inwardReplacementRoom_width_le side hcontinuous hbetween sign ⟨j.val + 1, hj⟩ u).1
      exact ((add_le_add hs hw).trans_lt (geometry.contours_nested sign j hj u hu)).trans_le
        (sub_le_sub_left hn _)
    inward_positive := by
      intro sign j z hz hbelow
      by_cases hj : j = p
      · subst j
        change signedHeight sign z < (if p = p then side sign z.re else _) at hbelow
        simp only [ite_true] at hbelow ⊢
        exact hpositive sign z (hdomain sign p hz) hbelow
      · change signedHeight sign z < (if j = p then side sign z.re else _) at hbelow
        simp only [ite_eq_right hj] at hbelow ⊢
        exact geometry.inward_positive sign j z (hdomain sign j hz) hbelow
    inward_buffer := by
      intro sign j z hz hbelow
      have hcommon : geometry.commonStart < z.re := by
        have h := (hdomain sign j hz).1
        rwa [geometry.common_start] at h
      exact geometry.inward_buffer sign j z (hdomain sign j hz)
        (hbelow.trans (inwardReplacementRoom_side_le side hcontinuous hbetween sign j hcommon))
    entering_overlap := inwardReplacementRoom_entering_overlap side hcontinuous hbetween
    fringe_overlap := inwardReplacementRoom_fringe_overlap side hcontinuous hbetween
    first_lower := by
      intro j hj sign u hu
      have hold := geometry.first_lower j hj sign u hu
      change -(if j.val = p.val + 1 then max _ _ else _) ≤ _
      have hnot : j.val ≠ p.val + 1 := by omega
      have hgood : (room (!sign) j).good u = (geometry.room (!sign) j).good u := rfl
      rw [hgood]
      simpa only [ite_eq_right hnot] using hold
    root_ray := by
      intro j hj sign u hu
      have hold := geometry.root_ray j hj sign u hu
      refine ⟨hold.1, ?_, hold.2.2⟩
      change (if j.val = p.val + 1 then max _ _ else _) < signedHeight sign (u : ℂ)
      have hnot : j.val ≠ p.val + 1 := by omega
      simpa only [ite_eq_right hnot] using hold.2.1 }

/-- The complete inward geometry narrows every original room and lateral
domain, preserving all raw determinations and selected inner joins. -/
noncomputable def inwardSideNarrowing {geometry : AngularGeometry P}
    (side : Bool → ℝ → ℝ) (hcontinuous : ∀ sign, Continuous (side sign))
    (hbetween : ∀ sign u, geometry.commonStart < u →
      side sign u ∈ Ioo ((geometry.room sign p).good u) ((geometry.room sign p).side u))
    (defining : Bool → ℂ → ℂ)
    (hzero : ∀ sign u, geometry.commonStart < u →
      (defining sign (atHeight sign u (side sign u))).re = 0)
    (happrox : ∀ sign z, z ∈ (geometry.room sign p).domain →
      ‖defining sign z - (geometry.determination sign p).barrier p geometry.sideWeight
        geometry.sidePower z‖ ≤ geometry.error.value z.re)
    (hpositive : ∀ sign z, z ∈ (geometry.room sign p).domain →
      signedHeight sign z < side sign z.re → 0 < (defining sign z).re)
    (hcollarLower : ∀ sign u, geometry.commonStart < u →
      geometry.epsilon p / (geometry.constant * (P.rate p u) ^ 2) ≤
        min ((geometry.room sign p).collarWidth u)
          ((side sign u - (geometry.room sign p).good u) / 4))
    (hsideLower : ∀ sign u, geometry.commonStart < u →
      1 / (geometry.constant * P.rate p u * (1 + P.referenceLog p u) ^ geometry.bufferPower) ≤
        min ((geometry.room sign p).sideWidth u)
          ((side sign u - (geometry.room sign p).good u) / 4)) : AngularNarrowing geometry p where
  geometry := inwardSideGeometry side hcontinuous hbetween defining hzero happrox hpositive hcollarLower hsideLower
  domains := inwardReplacementRoom_domain_subset side hcontinuous hbetween
  logarithms := fun _ _ => rfl
  backgrounds := fun _ _ => rfl
  weight := le_rfl
  power := le_rfl
  inner_epsilon := fun _ _ => rfl
  inner_joins := fun _ _ _ _ _ _ => rfl
  inner_rooms := fun _ _ _ hj _ _ => ⟨if_neg (ne_of_lt hj), if_neg (ne_of_lt hj)⟩
  coupled_subset := by
    rintro sign z ⟨j, hjp, hz, hstop⟩
    have horiginal := inwardReplacementRoom_domain_subset side hcontinuous hbetween sign j hz
    have hcommon : geometry.commonStart < z.re := by
      simpa only [geometry.common_start] using horiginal.1
    refine ⟨j, hjp, horiginal, ?_⟩
    by_cases hj : j < p
    · rw [ite_eq_left hj] at hstop ⊢
      exact hstop.trans_le (add_le_add le_rfl
        (inwardReplacementRoom_width_le side hcontinuous hbetween sign j z.re).1)
    · rw [ite_eq_right hj] at hstop ⊢
      exact hstop.trans_le (inwardReplacementRoom_side_le side hcontinuous hbetween sign p hcommon)


end Hilbert16.PackageProofs.HolomorphicProxies
