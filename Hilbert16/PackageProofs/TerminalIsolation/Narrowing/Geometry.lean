import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Rooms
/-!
# Terminal collar narrowing preserves angular geometry

The original determinations, starts and inner joins satisfy the same
quantitative geometry after reducing only the last collar width.
Source: 02-flags.tex:581–634; 03-separation.tex:1065–1116,1226–1238.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

def terminalNarrowGeometry {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (last : p.val + 1 = m) : AngularGeometry P :=
  { geometry with
    room := terminalNarrowRoom geometry p
    common_start := fun sign j => by simp [terminalNarrowRoom_start, geometry.common_start]
    domain_inside := fun sign j => by
      simpa only [terminalNarrowRoom_domain] using geometry.domain_inside sign j
    path_domain := fun sign j => by
      simpa only [terminalNarrowRoom_domain] using geometry.path_domain sign j
    reference_positive := fun sign j i u hu => by
      apply geometry.reference_positive sign j i u
      simpa only [terminalNarrowRoom_start] using hu
    real_rate_bounds := fun sign j i u hu => by
      apply geometry.real_rate_bounds sign j i u
      simpa only [terminalNarrowRoom_start] using hu
    real_rate_order := fun sign j i l u hu hil => by
      apply geometry.real_rate_order sign j i l u
      · simpa only [terminalNarrowRoom_start] using hu
      · exact hil
    real_gap_bounds := fun sign j i l u hu hil => by
      apply geometry.real_gap_bounds sign j i l u
      · simpa only [terminalNarrowRoom_start] using hu
      · exact hil
    relative_gap_speed := fun sign j i h u hu => by
      apply geometry.relative_gap_speed sign j i h u
      simpa only [terminalNarrowRoom_start] using hu
    reference_jet_bounds := fun sign j i r u hr horder hu => by
      apply geometry.reference_jet_bounds sign j i r u hr horder
      simpa only [terminalNarrowRoom_start] using hu
    gap_jet_bounds := fun sign j i l r u hil hr horder hu => by
      apply geometry.gap_jet_bounds sign j i l r u hil hr horder
      simpa only [terminalNarrowRoom_start] using hu
    second_rate_small := fun sign j i u hu => by
      apply geometry.second_rate_small sign j i u
      simpa only [terminalNarrowRoom_start] using hu
    angular_width := fun sign j z hz => by
      apply geometry.angular_width sign j z
      simpa only [terminalNarrowRoom_domain] using hz
    angular_real := fun sign j i z hji hz => by
      apply geometry.angular_real sign j i z hji
      simpa only [terminalNarrowRoom_domain] using hz
    angular_imaginary := fun sign j i z hji hz => by
      apply geometry.angular_imaginary sign j i z hji
      simpa only [terminalNarrowRoom_domain] using hz
    angular_gap := fun sign j i l z hji hil hz => by
      apply geometry.angular_gap sign j i l z hji hil
      simpa only [terminalNarrowRoom_domain] using hz
    angular_speed := fun sign j i z hji hz => by
      apply geometry.angular_speed sign j i z hji
      simpa only [terminalNarrowRoom_domain] using hz
    vertical_real_speed := fun sign j i z hji hz => by
      apply geometry.vertical_real_speed sign j i z hji
      simpa only [terminalNarrowRoom_domain] using hz
    horizontal_phase := fun sign j => (geometry.horizontal_phase sign j).imp fun _ =>
      Exists.imp fun _ h z hz hU => h z (by simpa only [terminalNarrowRoom_domain] using hz) hU
    free_path_jets := fun sign j l r z hji hr hz => by
      apply geometry.free_path_jets sign j l r z hji hr
      simpa only [terminalNarrowRoom_domain] using hz
    collar_width_lower := by
      intro sign j u hu
      have hu' : (geometry.room sign j).start < u := by
        simpa only [terminalNarrowRoom_start] using hu
      unfold terminalNarrowRoom
      split_ifs with hjp
      · change geometry.epsilon j / (geometry.constant * (P.rate j u) ^ 2) ≤
          terminalCollarLowerBound geometry j u
        rw [terminalCollarLowerBound_eq geometry sign j hu']
      · exact geometry.collar_width_lower sign j u hu'
    collar_width_upper := by
      intro sign j u hu
      have hu' : (geometry.room sign j).start < u := by
        simpa only [terminalNarrowRoom_start] using hu
      exact (terminalNarrowRoom_collarWidth_le geometry p sign j hu').trans
        (geometry.collar_width_upper sign j u hu')
    collar_width_quarter := by
      intro sign j u hu
      have hu' : (geometry.room sign j).start < u := by
        simpa only [terminalNarrowRoom_start] using hu
      exact (terminalNarrowRoom_collarWidth_le geometry p sign j hu').trans
        (geometry.collar_width_quarter sign j u hu')
    side_width_lower := fun sign j u hu => by
      have hu' : (geometry.room sign j).start < u := by
        simpa only [terminalNarrowRoom_start] using hu
      simpa only [terminalNarrowRoom_sideWidth] using geometry.side_width_lower sign j u hu'
    rates_positive := fun sign j u hu => by
      apply geometry.rates_positive sign j u
      simpa only [terminalNarrowRoom_start] using hu
    good_equation := fun sign j u hu => by
      have hu' : (geometry.room sign j).start < u := by
        simpa only [terminalNarrowRoom_start] using hu
      simpa only [terminalNarrowRoom_good] using geometry.good_equation sign j u hu'
    good_phase := fun sign j u hu => by
      have hu' : (geometry.room sign j).start < u := by
        simpa only [terminalNarrowRoom_start] using hu
      simpa only [terminalNarrowRoom_good] using geometry.good_phase sign j u hu'
    side_equation := fun sign j u hu => by
      have hu' : (geometry.room sign j).start < u := by
        simpa only [terminalNarrowRoom_start] using hu
      simpa only [terminalNarrowRoom_side] using geometry.side_equation sign j u hu'
    side_approximation := fun sign j z hz => by
      simpa only [terminalNarrowRoom_domain] using
        geometry.side_approximation sign j z (by simpa only [terminalNarrowRoom_domain] using hz)
    good_cost := fun sign j z hz =>
      geometry.good_cost sign j z (terminalNarrowRoom_collar_subset geometry p sign j hz)
    retained_buffer := fun sign j i z hji hz => by
      apply geometry.retained_buffer sign j i z hji
      simpa only [terminalNarrowRoom_domain] using hz
    side_buffer := by
      intro sign j z hz
      exact geometry.side_buffer sign j z
        (terminalNarrowRoom_fringe_subset geometry p sign j hz)
    later_ratio := by
      intro sign j i l z hji hil hz
      have hne : j ≠ p := by
        intro hjp
        change j.val < i.val at hji
        have hji' : p.val < i.val := by simpa [hjp] using hji
        have hi := i.isLt
        omega
      have hz' : z ∈ (geometry.room sign j).fringe := by
        simpa [terminalNarrowRoom, hne] using hz
      exact geometry.later_ratio sign j i l z hji hil hz'
    later_join_cost := by
      intro sign j i z hji hz
      have hne : j ≠ p := by
        intro hjp
        change j.val < i.val at hji
        have hji' : p.val < i.val := by simpa [hjp] using hji
        have hi := i.isLt
        omega
      have hz' : z ∈ (geometry.room sign j).collar := by
        simpa [terminalNarrowRoom, hne] using hz
      exact geometry.later_join_cost sign j i z hji hz'
    exceptional_speed_bound := fun sign j h z hz => by
      apply geometry.exceptional_speed_bound sign j h z
      simpa only [terminalNarrowRoom_domain] using hz
    exceptional_large_speed := fun sign j h u hu hlarge => by
      have hu' : (geometry.room sign j).start < u := by
        simpa only [terminalNarrowRoom_start] using hu
      exact geometry.exceptional_large_speed sign j h u hu' hlarge
    entering_boundary := by
      intro sign j h u hu
      have hne : (⟨j.val - 1, by omega⟩ : Fin m) ≠ p := by
        intro hprev
        have hpval := congrArg Fin.val hprev
        have hjlt := j.isLt
        have hjpos : 0 < j.val := h
        change j.val - 1 = p.val at hpval
        omega
      let q : Fin m := ⟨j.val - 1, by omega⟩
      have hq : terminalNarrowRoom geometry p sign q = geometry.room sign q := by
        simp [terminalNarrowRoom, q, hne]
      rw [terminalNarrowRoom_lower geometry p sign j]
      rw [hq]
      exact geometry.entering_boundary sign j h u hu
    contours_nested := by
      intro sign j h u hu
      have hnextStart : (geometry.room sign ⟨j.val + 1, h⟩).start < u := by
        rw [geometry.common_start]
        exact hu
      have hle := terminalNarrowRoom_collarWidth_le geometry p sign ⟨j.val + 1, h⟩ hnextStart
      have hnest := geometry.contours_nested sign j h u hu
      simp only [terminalNarrowRoom_side, terminalNarrowRoom_sideWidth,
        terminalNarrowRoom_good]
      linarith
    inward_positive := by
      intro sign j z hz hside
      have hz' : z ∈ (geometry.room sign j).domain := by
        simpa only [terminalNarrowRoom_domain] using hz
      have hside' : signedHeight sign z < (geometry.room sign j).side z.re := by
        simpa only [terminalNarrowRoom_side] using hside
      exact geometry.inward_positive sign j z hz' hside'
    inward_buffer := by
      intro sign j z hz hside
      have hz' : z ∈ (geometry.room sign j).domain := by
        simpa only [terminalNarrowRoom_domain] using hz
      have hside' : signedHeight sign z ≤ (geometry.room sign j).side z.re := by
        simpa only [terminalNarrowRoom_side] using hside
      exact geometry.inward_buffer sign j z hz' hside'
    entering_overlap := by
      intro sign j h
      have hne : (⟨j.val - 1, by omega⟩ : Fin m) ≠ p := by
        intro hprev
        have hpval := congrArg Fin.val hprev
        have hjlt := j.isLt
        have hjpos : 0 < j.val := h
        change j.val - 1 = p.val at hpval
        omega
      intro z hz
      have hz' : z ∈ (geometry.room sign ⟨j.val - 1, by omega⟩).collar :=
        terminalNarrowRoom_collar_subset geometry p sign _ hz
      have hout := geometry.entering_overlap sign j h hz'
      simpa only [terminalNarrowRoom_domain] using hout
    fringe_overlap := by
      intro sign j h z hz
      have hne : j ≠ p := by
        intro hjp
        have hjp' := congrArg Fin.val hjp
        have hj := h
        omega
      have hz' : z ∈ (geometry.room sign j).fringe :=
        terminalNarrowRoom_fringe_subset geometry p sign j hz
      have hout := geometry.fringe_overlap sign j h hz'
      simpa only [terminalNarrowRoom_domain] using hout
    root_ray := by
      intro j hj sign u hu
      have hout := geometry.root_ray j hj sign u (by simpa only [terminalNarrowRoom_start] using hu)
      simpa only [terminalNarrowRoom_domain] using hout
    first_lower := by
      intro j hj sign u hu
      simpa only [terminalNarrowRoom_start, terminalNarrowRoom_lower,
        terminalNarrowRoom_good] using geometry.first_lower j hj sign u hu }

theorem terminalNarrow_coupledDomain_eq {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (last : p.val + 1 = m) (sign : Bool) :
    coupledDomain (terminalNarrowGeometry geometry p last) sign p =
      coupledDomain geometry sign p := by
  ext z
  constructor
  · rintro ⟨j, hjp, hz, hheight⟩
    refine ⟨j, hjp, ?_, ?_⟩
    · simpa only [terminalNarrowGeometry, terminalNarrowRoom_domain] using hz
    · by_cases hj : j < p
      · simpa [terminalNarrowGeometry, terminalNarrowRoom, hj, ne_of_lt hj] using hheight
      · simpa [terminalNarrowGeometry, terminalNarrowRoom, hj,
          terminalNarrowRoom_side] using hheight
  · rintro ⟨j, hjp, hz, hheight⟩
    refine ⟨j, hjp, ?_, ?_⟩
    · simpa only [terminalNarrowGeometry, terminalNarrowRoom_domain] using hz
    · by_cases hj : j < p
      · simpa [terminalNarrowGeometry, terminalNarrowRoom, hj, ne_of_lt hj] using hheight
      · simpa [terminalNarrowGeometry, terminalNarrowRoom, hj,
          terminalNarrowRoom_side] using hheight

def terminalNarrowing {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (last : p.val + 1 = m) : AngularNarrowing geometry p where
  geometry := terminalNarrowGeometry geometry p last
  domains := by
    intro sign j z hz
    simpa only [terminalNarrowGeometry, terminalNarrowRoom_domain] using hz
  logarithms := fun _ _ => rfl
  backgrounds := fun _ _ => rfl
  weight := le_rfl
  power := le_rfl
  inner_epsilon := fun _ _ => rfl
  inner_joins := by
    intro sign j u hj hu hu'
    simpa only [terminalNarrowGeometry] using congrFun (terminalNarrowRoom_good geometry p sign j) u
  inner_rooms := by
    intro sign j u hj hu hu'
    have hne : j ≠ p := ne_of_lt hj
    exact ⟨by simp [terminalNarrowGeometry, terminalNarrowRoom, hne],
      by simp [terminalNarrowGeometry, terminalNarrowRoom, hne]⟩
  coupled_subset := by
    intro sign z hz
    rw [← terminalNarrow_coupledDomain_eq geometry p last sign]
    exact hz

end Hilbert16.PackageProofs.TerminalIsolation
