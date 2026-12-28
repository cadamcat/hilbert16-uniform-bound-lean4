import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
import Hilbert16.Separation.TailNarrowing
/-!
# Openness of coupled and terminal coupled domains

For any `geometry : AngularGeometry P` and `p : Fin m`:
1. At every non-terminal band `j < p` (`j.val + 1 < m`), the entering boundary
   identity `geometry.entering_boundary` at `⟨j.val + 1, hj⟩` expresses
   `(geometry.room sign j).collarWidth u` on `{u | geometry.commonStart < u}`
   as the difference `(geometry.room sign j).good u - (geometry.room sign ⟨j.val + 1, hj⟩).lower u`
   of two continuous functions. Consequently, `coupledDomain geometry sign p` is
   always open (`isOpen_coupledDomain`) without any continuity assumption on
   `collarWidth`.
2. At the terminal band `p` (`last : p.val + 1 = m`), `(room sign p).collarWidth`
   is not referenced by any subsequent band's `entering_boundary`, `later_ratio`,
   `later_join_cost`, or `fringe_overlap`, and `side_buffer` holds on the entire
   inward region `signedHeight sign z ≤ side z.re` via `inward_buffer`. Replacing
   `(room sign p).collarWidth` by its continuous lower bound
   `u ↦ geometry.epsilon p / (geometry.constant * (max (1 / geometry.constant) (P.rate p u)) ^ 2)`
   produces an `AngularNarrowing` (`terminalOpenTailNarrowing`) with the same room
   domains, good/side contours, and `coupledDomain` as `tailAngularNarrowing`,
   shrunk terminal collar and `terminalCoupledDomain`, and unconditionally open
   `terminalCoupledDomain`.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every band room domain is open in `ℂ`. -/
theorem BandRoom.isOpen_domain_TerminalOpenDomain {sign : Bool} (B : BandRoom sign) :
    IsOpen B.domain := by
  have hheight : Continuous (signedHeight sign) :=
    continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (B.continuous_lower.comp Complex.continuous_re) hheight).inter
      (isOpen_lt hheight (B.continuous_upper.comp Complex.continuous_re)))

/-- For any non-last band `j` (`hj : j.val + 1 < m`), `(geometry.room sign j).collarWidth u`
equals `(geometry.room sign j).good u - (geometry.room sign ⟨j.val + 1, hj⟩).lower u`
beyond `geometry.commonStart`. -/
theorem AngularGeometry.collarWidth_eq_good_sub_next_lower
    (geometry : AngularGeometry P) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m)
    {u : ℝ} (hu : geometry.commonStart < u) :
    (geometry.room sign j).collarWidth u =
      (geometry.room sign j).good u - (geometry.room sign ⟨j.val + 1, hj⟩).lower u := by
  have hpos : 0 < (⟨j.val + 1, hj⟩ : Fin m).val := Nat.succ_pos _
  have henter := geometry.entering_boundary sign ⟨j.val + 1, hj⟩ hpos u hu
  have hprev : (⟨(⟨j.val + 1, hj⟩ : Fin m).val - 1, by omega⟩ : Fin m) = j := by
    ext
    simp
  rw [hprev] at henter
  linarith

/-- Every `coupledDomain geometry sign p` is open in `ℂ`, without any extra
continuity assumption on `collarWidth`. -/
theorem isOpen_coupledDomain (geometry : AngularGeometry P) (sign : Bool) (p : Fin m) :
    IsOpen (coupledDomain geometry sign p) := by
  have hheight : Continuous (signedHeight sign) :=
    continuous_const.mul Complex.continuous_im
  have hU : coupledDomain geometry sign p =
      ⋃ j ∈ Finset.univ.filter (fun j : Fin m => j ≤ p),
        {z : ℂ | z ∈ (geometry.room sign j).domain ∧
          (if j < p then signedHeight sign z <
            (geometry.room sign j).good z.re + (geometry.room sign j).collarWidth z.re
          else signedHeight sign z < (geometry.room sign p).side z.re)} := by
    ext z
    simp only [coupledDomain, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  rw [hU]
  apply isOpen_biUnion
  intro j _
  by_cases hjp : j < p
  · have hj : j.val + 1 < m := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjp) p.isLt
    have h_eq : {z : ℂ | z ∈ (geometry.room sign j).domain ∧
        (if j < p then signedHeight sign z <
          (geometry.room sign j).good z.re + (geometry.room sign j).collarWidth z.re
        else signedHeight sign z < (geometry.room sign p).side z.re)} =
      {z : ℂ | z ∈ (geometry.room sign j).domain ∧
        signedHeight sign z <
          2 * (geometry.room sign j).good z.re -
            (geometry.room sign ⟨j.val + 1, hj⟩).lower z.re} := by
      ext z
      simp only [Set.mem_ofPred_eq, ite_eq_left hjp]
      refine and_congr_right fun hz => ?_
      have hu : geometry.commonStart < z.re := by
        simpa [geometry.common_start sign j] using hz.1
      have hcw := geometry.collarWidth_eq_good_sub_next_lower sign j hj hu
      constructor <;> intro h <;> linarith
    rw [h_eq]
    exact (geometry.room sign j).isOpen_domain_TerminalOpenDomain.inter
      (isOpen_lt hheight
        (((continuous_const.mul (geometry.room sign j).continuous_good).sub
          (geometry.room sign ⟨j.val + 1, hj⟩).continuous_lower).comp Complex.continuous_re))
  · have h_eq : {z : ℂ | z ∈ (geometry.room sign j).domain ∧
        (if j < p then signedHeight sign z <
          (geometry.room sign j).good z.re + (geometry.room sign j).collarWidth z.re
        else signedHeight sign z < (geometry.room sign p).side z.re)} =
      {z : ℂ | z ∈ (geometry.room sign j).domain ∧
        signedHeight sign z < (geometry.room sign p).side z.re} := by
      ext z
      simp only [Set.mem_ofPred_eq, ite_eq_right hjp]
    rw [h_eq]
    exact (geometry.room sign j).isOpen_domain_TerminalOpenDomain.inter
      (isOpen_lt hheight ((geometry.room sign p).continuous_side.comp Complex.continuous_re))

/-- Every reference rate `P.rate i` on a `FreePath` is continuous. -/
theorem FreePath.continuous_rate (P : FreePath F) (i : Fin m) :
    Continuous (P.rate i) :=
  (P.referenceLog_smooth i).continuous_deriv (by simp)

/-- Continuous terminal collar width equal to `epsilon p / (constant * (P.rate p u) ^ 2)`
on the active ray `(geometry.room sign p).start < u`. -/
def terminalOpenCollarWidth (geometry : AngularGeometry P) (p : Fin m) (u : ℝ) : ℝ :=
  geometry.epsilon p /
    (geometry.constant * (max (1 / geometry.constant) (P.rate p u)) ^ 2)

theorem continuous_terminalOpenCollarWidth (geometry : AngularGeometry P) (p : Fin m) :
    Continuous (terminalOpenCollarWidth geometry p) := by
  unfold terminalOpenCollarWidth
  have hmax : Continuous (fun u => max (1 / geometry.constant) (P.rate p u)) :=
    continuous_const.max (P.continuous_rate p)
  refine continuous_const.div (continuous_const.mul (hmax.pow 2)) ?_
  intro u
  have hpos_c : 0 < geometry.constant := geometry.constant_positive
  have hpos_inv : 0 < 1 / geometry.constant := one_div_pos.mpr hpos_c
  have hpos_max : 0 < max (1 / geometry.constant) (P.rate p u) :=
    lt_of_lt_of_le hpos_inv (le_max_left _ _)
  exact ne_of_gt (mul_pos hpos_c (sq_pos_of_pos hpos_max))

theorem terminalOpenCollarWidth_eq_of_start_lt (geometry : AngularGeometry P)
    (sign : Bool) (p : Fin m) {u : ℝ} (hu : (geometry.room sign p).start < u) :
    terminalOpenCollarWidth geometry p u =
      geometry.epsilon p / (geometry.constant * (P.rate p u) ^ 2) := by
  unfold terminalOpenCollarWidth
  have hpos_c : 0 < geometry.constant := geometry.constant_positive
  have href : 1 < P.referenceLog p u := geometry.reference_positive sign p p u hu
  have hrate : P.referenceLog p u / geometry.constant ≤ P.rate p u :=
    (geometry.real_rate_bounds sign p p u hu).1
  have hinv_le : 1 / geometry.constant ≤ P.rate p u := by
    have h1 : 1 / geometry.constant ≤ P.referenceLog p u / geometry.constant :=
      div_le_div_of_nonneg_right (le_of_lt href) (le_of_lt hpos_c)
    exact h1.trans hrate
  rw [max_eq_right hinv_le]

theorem terminalOpenCollarWidth_pos (geometry : AngularGeometry P) (p : Fin m) (u : ℝ) :
    0 < terminalOpenCollarWidth geometry p u := by
  unfold terminalOpenCollarWidth
  have hpos_c : 0 < geometry.constant := geometry.constant_positive
  have hpos_inv : 0 < 1 / geometry.constant := one_div_pos.mpr hpos_c
  have hpos_max : 0 < max (1 / geometry.constant) (P.rate p u) :=
    lt_of_lt_of_le hpos_inv (le_max_left _ _)
  exact div_pos (geometry.epsilon_positive p) (mul_pos hpos_c (sq_pos_of_pos hpos_max))

theorem terminalOpenCollarWidth_le (geometry : AngularGeometry P)
    (sign : Bool) (p : Fin m) {u : ℝ} (hu : (geometry.room sign p).start < u) :
    terminalOpenCollarWidth geometry p u ≤ (geometry.room sign p).collarWidth u := by
  rw [terminalOpenCollarWidth_eq_of_start_lt geometry sign p hu]
  exact geometry.collar_width_lower sign p u hu

/-- Band rooms with the terminal band `p`'s collar width replaced by the
continuous lower bound `terminalOpenCollarWidth geometry p`. -/
def terminalOpenBandRoom (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) : BandRoom sign :=
  if j = p then
    { geometry.room sign j with
      collarWidth := terminalOpenCollarWidth geometry j
      collar_positive := fun u _ => terminalOpenCollarWidth_pos geometry j u
      collar_small := fun u hu => by
        obtain ⟨hgood, hsmall⟩ := (geometry.room sign j).collar_small u hu
        exact ⟨hgood, (terminalOpenCollarWidth_le geometry sign j hu).trans_lt hsmall⟩
      ordered := fun u hu => by
        obtain ⟨h1, h2, h3⟩ := (geometry.room sign j).ordered u hu
        have hle := terminalOpenCollarWidth_le geometry sign j hu
        exact ⟨by linarith, by linarith, h3⟩ }
  else
    geometry.room sign j

@[simp]
theorem terminalOpenBandRoom_start (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalOpenBandRoom geometry p sign j).start = (geometry.room sign j).start := by
  unfold terminalOpenBandRoom
  split_ifs <;> rfl

@[simp]
theorem terminalOpenBandRoom_lower (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalOpenBandRoom geometry p sign j).lower = (geometry.room sign j).lower := by
  unfold terminalOpenBandRoom
  split_ifs <;> rfl

@[simp]
theorem terminalOpenBandRoom_good (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalOpenBandRoom geometry p sign j).good = (geometry.room sign j).good := by
  unfold terminalOpenBandRoom
  split_ifs <;> rfl

@[simp]
theorem terminalOpenBandRoom_side (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalOpenBandRoom geometry p sign j).side = (geometry.room sign j).side := by
  unfold terminalOpenBandRoom
  split_ifs <;> rfl

@[simp]
theorem terminalOpenBandRoom_upper (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalOpenBandRoom geometry p sign j).upper = (geometry.room sign j).upper := by
  unfold terminalOpenBandRoom
  split_ifs <;> rfl

@[simp]
theorem terminalOpenBandRoom_sideWidth (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalOpenBandRoom geometry p sign j).sideWidth = (geometry.room sign j).sideWidth := by
  unfold terminalOpenBandRoom
  split_ifs <;> rfl

@[simp]
theorem terminalOpenBandRoom_domain (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalOpenBandRoom geometry p sign j).domain = (geometry.room sign j).domain := by
  ext z
  simp [BandRoom.domain]

theorem terminalOpenBandRoom_of_ne (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) {j : Fin m} (hne : j ≠ p) :
    terminalOpenBandRoom geometry p sign j = geometry.room sign j := by
  unfold terminalOpenBandRoom
  exact ite_eq_right hne

theorem terminalOpenBandRoom_collarWidth_le (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) {u : ℝ} (hu : (geometry.room sign j).start < u) :
    (terminalOpenBandRoom geometry p sign j).collarWidth u ≤
      (geometry.room sign j).collarWidth u := by
  unfold terminalOpenBandRoom
  split_ifs with hjp
  · exact terminalOpenCollarWidth_le geometry sign j hu
  · exact le_rfl

theorem terminalOpenBandRoom_collar_subset (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalOpenBandRoom geometry p sign j).collar ⊆ (geometry.room sign j).collar := by
  intro z hz
  refine ⟨by simpa using hz.1, ?_⟩
  have hu : (geometry.room sign j).start < z.re := by
    have h := hz.1.1
    simpa using h
  have hle := terminalOpenBandRoom_collarWidth_le geometry p sign j hu
  have hlt : |signedHeight sign z - (geometry.room sign j).good z.re| <
      (terminalOpenBandRoom geometry p sign j).collarWidth z.re := by
    simpa using hz.2
  exact hlt.trans_le hle

/-- Angular geometry with continuous terminal collar width at the last band `p`
(`last : p.val + 1 = m`). -/
def terminalOpenGeometry (geometry : AngularGeometry P) (p : Fin m)
    (last : p.val + 1 = m) : AngularGeometry P :=
  { geometry with
    room := terminalOpenBandRoom geometry p
    common_start := fun sign j => by simp [geometry.common_start sign j]
    domain_inside := fun sign j => by simp [geometry.domain_inside sign j]
    path_domain := fun sign j => by simp [geometry.path_domain sign j]
    reference_positive := fun sign j i u hu =>
      geometry.reference_positive sign j i u (by simpa using hu)
    real_rate_bounds := fun sign j i u hu =>
      geometry.real_rate_bounds sign j i u (by simpa using hu)
    real_rate_order := fun sign j i l u hu hil =>
      geometry.real_rate_order sign j i l u (by simpa using hu) hil
    real_gap_bounds := fun sign j i l u hu hil =>
      geometry.real_gap_bounds sign j i l u (by simpa using hu) hil
    relative_gap_speed := fun sign j i hi u hu =>
      geometry.relative_gap_speed sign j i hi u (by simpa using hu)
    reference_jet_bounds := fun sign j i r u hr horder hu =>
      geometry.reference_jet_bounds sign j i r u hr horder (by simpa using hu)
    gap_jet_bounds := fun sign j i l r u hil hr horder hu =>
      geometry.gap_jet_bounds sign j i l r u hil hr horder (by simpa using hu)
    second_rate_small := fun sign j i u hu =>
      geometry.second_rate_small sign j i u (by simpa using hu)
    angular_width := fun sign j z hz =>
      geometry.angular_width sign j z (by simpa using hz)
    angular_real := fun sign j i z hji hz =>
      geometry.angular_real sign j i z hji (by simpa using hz)
    angular_imaginary := fun sign j i z hji hz =>
      geometry.angular_imaginary sign j i z hji (by simpa using hz)
    angular_gap := fun sign j i l z hji hil hz =>
      geometry.angular_gap sign j i l z hji hil (by simpa using hz)
    angular_speed := fun sign j i z hji hz =>
      geometry.angular_speed sign j i z hji (by simpa using hz)
    vertical_real_speed := fun sign j i z hji hz =>
      geometry.vertical_real_speed sign j i z hji (by simpa using hz)
    horizontal_phase := fun sign j => (geometry.horizontal_phase sign j).imp fun _ =>
      Exists.imp fun _ h z hz hU => h z (by simpa using hz) hU
    free_path_jets := fun sign j l r z hji hr hz =>
      geometry.free_path_jets sign j l r z hji hr (by simpa using hz)
    collar_width_lower := by
      intro sign j u hu
      have hu' : (geometry.room sign j).start < u := by simpa using hu
      unfold terminalOpenBandRoom
      split_ifs with hjp
      · change geometry.epsilon j / (geometry.constant * (P.rate j u) ^ 2) ≤
          terminalOpenCollarWidth geometry j u
        rw [terminalOpenCollarWidth_eq_of_start_lt geometry sign j hu']
      · exact geometry.collar_width_lower sign j u hu'
    collar_width_upper := by
      intro sign j u hu
      have hu' : (geometry.room sign j).start < u := by simpa using hu
      exact (terminalOpenBandRoom_collarWidth_le geometry p sign j hu').trans
        (geometry.collar_width_upper sign j u hu')
    collar_width_quarter := by
      intro sign j u hu
      have hu' : (geometry.room sign j).start < u := by simpa using hu
      exact (terminalOpenBandRoom_collarWidth_le geometry p sign j hu').trans
        (geometry.collar_width_quarter sign j u hu')
    side_width_lower := fun sign j u hu => by
      simpa using geometry.side_width_lower sign j u (by simpa using hu)
    rates_positive := fun sign j u hu =>
      geometry.rates_positive sign j u (by simpa using hu)
    good_equation := fun sign j u hu => by
      simpa using geometry.good_equation sign j u (by simpa using hu)
    good_phase := fun sign j u hu => by
      simpa using geometry.good_phase sign j u (by simpa using hu)
    side_equation := fun sign j u hu => by
      simpa using geometry.side_equation sign j u (by simpa using hu)
    side_approximation := fun sign j z hz =>
      geometry.side_approximation sign j z (by simpa using hz)
    good_cost := fun sign j z hz =>
      geometry.good_cost sign j z (terminalOpenBandRoom_collar_subset geometry p sign j hz)
    retained_buffer := fun sign j i z hji hz =>
      geometry.retained_buffer sign j i z hji (by simpa using hz)
    side_buffer := by
      intro sign j z hz
      have hdom : z ∈ (geometry.room sign j).domain := by simpa using hz.1
      have hside : signedHeight sign z ≤ (geometry.room sign j).side z.re := by
        simpa using hz.2.2
      exact geometry.inward_buffer sign j z hdom hside
    later_ratio := by
      intro sign j i l z hji hil hz
      have hne : j ≠ p := by
        intro hjp
        have := i.isLt
        have : j.val < i.val := hji
        have : j.val = p.val := congrArg Fin.val hjp
        omega
      rw [terminalOpenBandRoom_of_ne geometry p sign hne] at hz
      exact geometry.later_ratio sign j i l z hji hil hz
    later_join_cost := fun sign j i z hji hz =>
      geometry.later_join_cost sign j i z hji
        (terminalOpenBandRoom_collar_subset geometry p sign j hz)
    exceptional_speed_bound := fun sign j hj z hz =>
      geometry.exceptional_speed_bound sign j hj z (by simpa using hz)
    exceptional_large_speed := fun sign j hj u hu hlarge =>
      geometry.exceptional_large_speed sign j hj u (by simpa using hu) hlarge
    entering_boundary := by
      intro sign j hj u hu
      have hne : (⟨j.val - 1, by omega⟩ : Fin m) ≠ p := by
        intro hjp
        have := j.isLt
        have : j.val - 1 = p.val := congrArg Fin.val hjp
        omega
      rw [terminalOpenBandRoom_lower, terminalOpenBandRoom_good,
        terminalOpenBandRoom_of_ne geometry p sign hne]
      exact geometry.entering_boundary sign j hj u hu
    contours_nested := by
      intro sign j hj u hu
      have hu' : (geometry.room sign ⟨j.val + 1, hj⟩).start < u := by
        rwa [geometry.common_start]
      have hle := terminalOpenBandRoom_collarWidth_le geometry p sign ⟨j.val + 1, hj⟩ hu'
      have hnest := geometry.contours_nested sign j hj u hu
      simp only [terminalOpenBandRoom_side, terminalOpenBandRoom_sideWidth,
        terminalOpenBandRoom_good]
      linarith
    inward_positive := fun sign j z hz hside =>
      geometry.inward_positive sign j z (by simpa using hz) (by simpa using hside)
    inward_buffer := fun sign j z hz hside =>
      geometry.inward_buffer sign j z (by simpa using hz) (by simpa using hside)
    entering_overlap := by
      intro sign j hj z hz
      rw [terminalOpenBandRoom_domain]
      exact geometry.entering_overlap sign j hj
        (terminalOpenBandRoom_collar_subset geometry p sign ⟨j.val - 1, by omega⟩ hz)
    fringe_overlap := by
      intro sign j hj z hz
      have hne : j ≠ p := by
        intro hjp
        have : j.val = p.val := congrArg Fin.val hjp
        omega
      rw [terminalOpenBandRoom_of_ne geometry p sign hne] at hz
      rw [terminalOpenBandRoom_domain]
      exact geometry.fringe_overlap sign j hj hz
    first_lower := by
      intro j hj sign u hu
      rw [terminalOpenBandRoom_lower, terminalOpenBandRoom_good]
      exact geometry.first_lower j hj sign u hu
    root_ray := fun j hj sign u hu => by
      rw [terminalOpenBandRoom_domain]
      exact geometry.root_ray j hj sign u (by simpa using hu) }

@[simp]
theorem terminalOpenGeometry_room (geometry : AngularGeometry P) (p : Fin m)
    (last : p.val + 1 = m) :
    (terminalOpenGeometry geometry p last).room = terminalOpenBandRoom geometry p :=
  rfl

@[simp]
theorem terminalOpenGeometry_commonStart (geometry : AngularGeometry P) (p : Fin m)
    (last : p.val + 1 = m) :
    (terminalOpenGeometry geometry p last).commonStart = geometry.commonStart :=
  rfl

@[simp]
theorem terminalOpenGeometry_coupledDomain (geometry : AngularGeometry P) (p : Fin m)
    (last : p.val + 1 = m) (sign : Bool) :
    coupledDomain (terminalOpenGeometry geometry p last) sign p =
      coupledDomain geometry sign p := by
  ext z
  simp only [coupledDomain, Set.mem_ofPred_eq]
  refine exists_congr fun j => and_congr_right fun hjp => ?_
  have hdom : ((terminalOpenGeometry geometry p last).room sign j).domain =
      (geometry.room sign j).domain := terminalOpenBandRoom_domain geometry p sign j
  rw [hdom]
  refine and_congr_right fun _ => ?_
  by_cases hlt : j < p
  · have hne : j ≠ p := ne_of_lt hlt
    have hroom : (terminalOpenGeometry geometry p last).room sign j = geometry.room sign j :=
      terminalOpenBandRoom_of_ne geometry p sign hne
    simp [hlt, hroom]
  · simp [hlt]

/-- Terminal tail narrowing that moves `commonStart` to `start` and replaces the
terminal band `p`'s collar width with its continuous lower bound
`terminalOpenCollarWidth geometry p`. -/
def terminalOpenTailNarrowing (geometry : AngularGeometry P) (p : Fin m)
    (last : p.val + 1 = m) (start : ℝ) (hstart : geometry.commonStart ≤ start) :
    AngularNarrowing geometry p :=
  let G := terminalOpenGeometry geometry p last
  let N := Hilbert16.Separation.tailAngularNarrowing G p start hstart
  { geometry := N.geometry
    domains := fun sign j z hz => by
      have h1 : z ∈ (terminalOpenBandRoom geometry p sign j).domain := N.domains sign j hz
      rwa [terminalOpenBandRoom_domain] at h1
    logarithms := N.logarithms
    backgrounds := N.backgrounds
    weight := N.weight
    power := N.power
    inner_epsilon := N.inner_epsilon
    inner_joins := fun sign j u hjp hu hu' => by
      have huG : (G.room sign j).start < u := by simpa [G] using hu'
      have h := N.inner_joins sign j u hjp hu huG
      simpa [G] using h
    inner_rooms := fun sign j u hjp hu hu' => by
      have huG : (G.room sign j).start < u := by simpa [G] using hu'
      have h := N.inner_rooms sign j u hjp hu huG
      rw [show G.room sign j = geometry.room sign j from
        terminalOpenBandRoom_of_ne geometry p sign (ne_of_lt hjp)] at h
      exact h
    coupled_subset := fun sign z hz => by
      have h := N.coupled_subset sign hz
      rwa [terminalOpenGeometry_coupledDomain] at h }

@[simp]
theorem terminalOpenTailNarrowing_start (geometry : AngularGeometry P) (p : Fin m)
    (last : p.val + 1 = m) (start : ℝ) (hstart : geometry.commonStart ≤ start)
    (sign : Bool) (j : Fin m) :
    ((terminalOpenTailNarrowing geometry p last start hstart).geometry.room sign j).start =
      start :=
  rfl

@[simp]
theorem terminalOpenTailNarrowing_domain (geometry : AngularGeometry P) (p : Fin m)
    (last : p.val + 1 = m) (start : ℝ) (hstart : geometry.commonStart ≤ start)
    (sign : Bool) (j : Fin m) :
    ((terminalOpenTailNarrowing geometry p last start hstart).geometry.room sign j).domain =
      ((Hilbert16.Separation.tailAngularNarrowing geometry p start hstart).geometry.room sign j).domain := by
  ext z
  simp [terminalOpenTailNarrowing, Hilbert16.Separation.tailAngularNarrowing,
    Hilbert16.Separation.tailAngularGeometry, Hilbert16.Separation.tailBandRoom,
    BandRoom.domain]

@[simp]
theorem terminalOpenTailNarrowing_good (geometry : AngularGeometry P) (p : Fin m)
    (last : p.val + 1 = m) (start : ℝ) (hstart : geometry.commonStart ≤ start)
    (sign : Bool) (j : Fin m) :
    ((terminalOpenTailNarrowing geometry p last start hstart).geometry.room sign j).good =
      (geometry.room sign j).good := by
  simp [terminalOpenTailNarrowing, Hilbert16.Separation.tailAngularNarrowing,
    Hilbert16.Separation.tailAngularGeometry, Hilbert16.Separation.tailBandRoom]

@[simp]
theorem terminalOpenTailNarrowing_side (geometry : AngularGeometry P) (p : Fin m)
    (last : p.val + 1 = m) (start : ℝ) (hstart : geometry.commonStart ≤ start)
    (sign : Bool) (j : Fin m) :
    ((terminalOpenTailNarrowing geometry p last start hstart).geometry.room sign j).side =
      (geometry.room sign j).side := by
  simp [terminalOpenTailNarrowing, Hilbert16.Separation.tailAngularNarrowing,
    Hilbert16.Separation.tailAngularGeometry, Hilbert16.Separation.tailBandRoom]

theorem terminalOpenTailNarrowing_collar_subset (geometry : AngularGeometry P) (p : Fin m)
    (last : p.val + 1 = m) (start : ℝ) (hstart : geometry.commonStart ≤ start)
    (sign : Bool) (j : Fin m) :
    ((terminalOpenTailNarrowing geometry p last start hstart).geometry.room sign j).collar ⊆
      ((Hilbert16.Separation.tailAngularNarrowing geometry p start hstart).geometry.room sign j).collar := by
  intro z hz
  refine ⟨(terminalOpenTailNarrowing_domain geometry p last start hstart sign j).subset hz.1, ?_⟩
  have hu : (geometry.room sign j).start < z.re := by
    rw [geometry.common_start]
    exact hstart.trans_lt hz.1.1
  have hle := terminalOpenBandRoom_collarWidth_le geometry p sign j hu
  have hlt : |signedHeight sign z - (geometry.room sign j).good z.re| <
      (terminalOpenBandRoom geometry p sign j).collarWidth z.re := by
    simpa [terminalOpenTailNarrowing, Hilbert16.Separation.tailAngularNarrowing,
      Hilbert16.Separation.tailAngularGeometry, Hilbert16.Separation.tailBandRoom] using hz.2
  exact hlt.trans_le hle

theorem terminalOpenTailNarrowing_coupledDomain (geometry : AngularGeometry P) (p : Fin m)
    (last : p.val + 1 = m) (start : ℝ) (hstart : geometry.commonStart ≤ start)
    (sign : Bool) :
    coupledDomain (terminalOpenTailNarrowing geometry p last start hstart).geometry sign p =
      coupledDomain (Hilbert16.Separation.tailAngularNarrowing geometry p start hstart).geometry sign p := by
  have h1 := Hilbert16.Separation.tailAngularGeometry_coupledDomain
    (terminalOpenGeometry geometry p last) p start hstart sign
  have h2 := Hilbert16.Separation.tailAngularGeometry_coupledDomain geometry p start hstart sign
  change coupledDomain
      (Hilbert16.Separation.tailAngularGeometry (terminalOpenGeometry geometry p last) start hstart)
      sign p =
    coupledDomain (Hilbert16.Separation.tailAngularGeometry geometry start hstart) sign p
  rw [h1, h2, terminalOpenGeometry_coupledDomain]

theorem terminalOpenTailNarrowing_terminalCoupledDomain_subset
    (geometry : AngularGeometry P) (p : Fin m) (last : p.val + 1 = m)
    (start : ℝ) (hstart : geometry.commonStart ≤ start) (sign : Bool) :
    terminalCoupledDomain (terminalOpenTailNarrowing geometry p last start hstart).geometry sign p ⊆
      terminalCoupledDomain (Hilbert16.Separation.tailAngularNarrowing geometry p start hstart).geometry sign p := by
  rintro z ⟨hcoupled, hterm⟩
  have hcoupled' : z ∈ coupledDomain
      (Hilbert16.Separation.tailAngularNarrowing geometry p start hstart).geometry sign p := by
    rwa [← terminalOpenTailNarrowing_coupledDomain geometry p last start hstart sign]
  refine ⟨hcoupled', ?_⟩
  obtain ⟨_, hcut⟩ :=
    (Hilbert16.Separation.tailAngularGeometry_coupledDomain geometry p start hstart sign).subset hcoupled'
  have hu : (geometry.room sign p).start < z.re := by
    rw [geometry.common_start]
    exact hstart.trans_lt hcut
  have hle := terminalOpenCollarWidth_le geometry sign p hu
  have hlt : signedHeight sign z <
      (geometry.room sign p).good z.re + terminalOpenCollarWidth geometry p z.re := by
    simpa [terminalOpenTailNarrowing, Hilbert16.Separation.tailAngularNarrowing,
      Hilbert16.Separation.tailAngularGeometry, Hilbert16.Separation.tailBandRoom,
      terminalOpenGeometry, terminalOpenBandRoom] using hterm
  change signedHeight sign z <
    (geometry.room sign p).good z.re + (geometry.room sign p).collarWidth z.re
  linarith

/-- The terminal coupled domain of `terminalOpenTailNarrowing` is unconditionally open. -/
theorem isOpen_terminalCoupledDomain_terminalOpenTailNarrowing
    (geometry : AngularGeometry P) (p : Fin m) (last : p.val + 1 = m)
    (start : ℝ) (hstart : geometry.commonStart ≤ start) (sign : Bool) :
    IsOpen (terminalCoupledDomain
      (terminalOpenTailNarrowing geometry p last start hstart).geometry sign p) := by
  unfold terminalCoupledDomain
  have hcoupled : IsOpen (coupledDomain
      (terminalOpenTailNarrowing geometry p last start hstart).geometry sign p) :=
    isOpen_coupledDomain _ sign p
  have hheight : Continuous (signedHeight sign) :=
    continuous_const.mul Complex.continuous_im
  have hcw : (((terminalOpenTailNarrowing geometry p last start hstart).geometry.room sign p).collarWidth) =
      terminalOpenCollarWidth geometry p := by
    simp [terminalOpenTailNarrowing, Hilbert16.Separation.tailAngularNarrowing,
      Hilbert16.Separation.tailAngularGeometry, Hilbert16.Separation.tailBandRoom,
      terminalOpenGeometry, terminalOpenBandRoom]
  have hgood : (((terminalOpenTailNarrowing geometry p last start hstart).geometry.room sign p).good) =
      (geometry.room sign p).good :=
    terminalOpenTailNarrowing_good geometry p last start hstart sign p
  have hterm : IsOpen {z : ℂ | signedHeight sign z <
      ((terminalOpenTailNarrowing geometry p last start hstart).geometry.room sign p).good z.re +
        ((terminalOpenTailNarrowing geometry p last start hstart).geometry.room sign p).collarWidth z.re} := by
    rw [hgood, hcw]
    exact isOpen_lt hheight
      (((geometry.room sign p).continuous_good.add
        (continuous_terminalOpenCollarWidth geometry p)).comp Complex.continuous_re)
  exact hcoupled.inter hterm

#print axioms BandRoom.isOpen_domain_TerminalOpenDomain
#print axioms AngularGeometry.collarWidth_eq_good_sub_next_lower
#print axioms isOpen_coupledDomain
#print axioms FreePath.continuous_rate
#print axioms continuous_terminalOpenCollarWidth
#print axioms terminalOpenTailNarrowing
#print axioms terminalOpenTailNarrowing_coupledDomain
#print axioms terminalOpenTailNarrowing_terminalCoupledDomain_subset
#print axioms isOpen_terminalCoupledDomain_terminalOpenTailNarrowing

end Hilbert16.Blueprint
