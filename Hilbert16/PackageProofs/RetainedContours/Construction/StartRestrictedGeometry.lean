import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint

private def restrictBandRoom {sign : Bool} (B : BandRoom sign) (s : ℝ)
    (h : B.start ≤ s) : BandRoom sign where
  start := s
  lower := B.lower
  good := B.good
  side := B.side
  upper := B.upper
  collarWidth := B.collarWidth
  sideWidth := B.sideWidth
  continuous_lower := B.continuous_lower
  continuous_good := B.continuous_good
  continuous_side := B.continuous_side
  continuous_upper := B.continuous_upper
  smooth_good := B.smooth_good.mono (Set.Ioi_subset_Ioi h)
  collar_positive := fun u hu => B.collar_positive u (lt_of_le_of_lt h hu)
  side_positive := fun u hu => B.side_positive u (lt_of_le_of_lt h hu)
  collar_small := fun u hu => B.collar_small u (lt_of_le_of_lt h hu)
  ordered := fun u hu => B.ordered u (lt_of_le_of_lt h hu)

private theorem restrictBandRoom_domain {sign : Bool} (B : BandRoom sign) (s : ℝ)
    (h : B.start ≤ s) :
    (restrictBandRoom B s h).domain = B.domain ∩ {z | s < z.re} := by
  ext z
  simp only [BandRoom.domain, Set.mem_setOf_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨hs, hlo, hup⟩
    exact ⟨⟨lt_of_le_of_lt h hs, hlo, hup⟩, hs⟩
  · rintro ⟨⟨_, hlo, hup⟩, hs⟩
    exact ⟨hs, hlo, hup⟩

private theorem restrictBandRoom_collar {sign : Bool} (B : BandRoom sign) (s : ℝ)
    (h : B.start ≤ s) :
    (restrictBandRoom B s h).collar = B.collar ∩ {z | s < z.re} := by
  ext z
  simp only [BandRoom.collar, Set.mem_setOf_eq, Set.mem_inter_iff,
    restrictBandRoom_domain]
  tauto

private theorem restrictBandRoom_fringe {sign : Bool} (B : BandRoom sign) (s : ℝ)
    (h : B.start ≤ s) :
    (restrictBandRoom B s h).fringe = B.fringe ∩ {z | s < z.re} := by
  ext z
  simp only [BandRoom.fringe, Set.mem_setOf_eq, Set.mem_inter_iff,
    restrictBandRoom_domain]
  tauto

private def restrictedRoom {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (s : ℝ) (hGs : G.commonStart ≤ s)
    (sign : Bool) (j : Fin m) : BandRoom sign :=
  restrictBandRoom (G.room sign j) s (by
    rw [G.common_start sign j]
    exact hGs)

private theorem restrictedRoom_start_lt {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (s : ℝ) (hGs : G.commonStart ≤ s)
    (sign : Bool) (j : Fin m) {u : ℝ} (hu : s < u) :
    (G.room sign j).start < u := by
  rw [G.common_start sign j]
  exact lt_of_le_of_lt hGs hu

private theorem restrictedRoom_domain {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (s : ℝ)
    (hGs : G.commonStart ≤ s) (sign : Bool) (j : Fin m) :
    (restrictedRoom G s hGs sign j).domain =
      (G.room sign j).domain ∩ {z | s < z.re} := by
  exact restrictBandRoom_domain (G.room sign j) s _

private theorem restrictedRoom_collar {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (s : ℝ)
    (hGs : G.commonStart ≤ s) (sign : Bool) (j : Fin m) :
    (restrictedRoom G s hGs sign j).collar =
      (G.room sign j).collar ∩ {z | s < z.re} := by
  exact restrictBandRoom_collar (G.room sign j) s _

private theorem restrictedRoom_fringe {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (s : ℝ)
    (hGs : G.commonStart ≤ s) (sign : Bool) (j : Fin m) :
    (restrictedRoom G s hGs sign j).fringe =
      (G.room sign j).fringe ∩ {z | s < z.re} := by
  exact restrictBandRoom_fringe (G.room sign j) s _

private theorem restrictedRoom_mem_domain {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (s : ℝ)
    (hGs : G.commonStart ≤ s) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (restrictedRoom G s hGs sign j).domain) :
    z ∈ (G.room sign j).domain := by
  rw [restrictedRoom_domain] at hz
  exact hz.1

private def restrictAngularGeometry {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (s : ℝ)
    (hGs : G.commonStart ≤ s) : AngularGeometry P where
  room := restrictedRoom G s hGs
  commonStart := s
  common_start := by intro sign j; rfl
  path_start := G.path_start.trans hGs
  determination := G.determination
  domain_inside := by
    intro sign j z hz
    exact G.domain_inside sign j
      (restrictedRoom_mem_domain G s hGs sign j z hz)
  path_domain := by
    intro sign j z hz
    exact G.path_domain sign j
      (restrictedRoom_mem_domain G s hGs sign j z hz)
  sideWeight := G.sideWeight
  sideWeight_positive := G.sideWeight_positive
  sideWeight_large := G.sideWeight_large
  dependency_dominance := G.dependency_dominance
  sidePower := G.sidePower
  sidePower_lower := G.sidePower_lower
  sidePower_upper := G.sidePower_upper
  epsilon := G.epsilon
  epsilon_positive := G.epsilon_positive
  constant := G.constant
  constant_positive := G.constant_positive
  bufferPower := G.bufferPower
  error := G.error
  jetOrder := G.jetOrder
  polylogPower := G.polylogPower
  reference_diverges := G.reference_diverges
  rate_diverges := G.rate_diverges
  gap_diverges := G.gap_diverges
  reference_positive := fun sign j i u hu =>
    G.reference_positive sign j i u (restrictedRoom_start_lt G s hGs sign j hu)
  real_rate_bounds := fun sign j i u hu =>
    G.real_rate_bounds sign j i u (restrictedRoom_start_lt G s hGs sign j hu)
  real_rate_order := fun sign j i l u hu hil =>
    G.real_rate_order sign j i l u (restrictedRoom_start_lt G s hGs sign j hu) hil
  real_gap_bounds := fun sign j i l u hu hil =>
    G.real_gap_bounds sign j i l u (restrictedRoom_start_lt G s hGs sign j hu) hil
  relative_gap_speed := fun sign j i h u hu =>
    G.relative_gap_speed sign j i h u (restrictedRoom_start_lt G s hGs sign j hu)
  reference_jet_bounds := fun sign j i r u hr hrN hu =>
    G.reference_jet_bounds sign j i r u hr hrN
      (restrictedRoom_start_lt G s hGs sign j hu)
  gap_jet_bounds := fun sign j i l r u hil hr hrN hu =>
    G.gap_jet_bounds sign j i l r u hil hr hrN
      (restrictedRoom_start_lt G s hGs sign j hu)
  second_rate_small := fun sign j i u hu =>
    G.second_rate_small sign j i u (restrictedRoom_start_lt G s hGs sign j hu)
  angular_width := fun sign j z hz =>
    G.angular_width sign j z (restrictedRoom_mem_domain G s hGs sign j z hz)
  angular_real := fun sign j i z hji hz =>
    G.angular_real sign j i z hji
      (restrictedRoom_mem_domain G s hGs sign j z hz)
  angular_imaginary := fun sign j i z hji hz =>
    G.angular_imaginary sign j i z hji
      (restrictedRoom_mem_domain G s hGs sign j z hz)
  angular_gap := fun sign j i l z hji hil hz =>
    G.angular_gap sign j i l z hji hil
      (restrictedRoom_mem_domain G s hGs sign j z hz)
  angular_speed := fun sign j i z hji hz =>
    G.angular_speed sign j i z hji
      (restrictedRoom_mem_domain G s hGs sign j z hz)
  vertical_real_speed := fun sign j i z hji hz =>
    G.vertical_real_speed sign j i z hji
      (restrictedRoom_mem_domain G s hGs sign j z hz)
  horizontal_phase := fun sign j => (G.horizontal_phase sign j).imp fun _ =>
    Exists.imp fun _ h z hz hU => h z (restrictedRoom_mem_domain G s hGs sign j z hz) hU
  free_path_jets := fun sign j l r z hjl hr hz =>
    G.free_path_jets sign j l r z hjl hr
      (restrictedRoom_mem_domain G s hGs sign j z hz)
  collar_width_lower := fun sign j u hu =>
    G.collar_width_lower sign j u (restrictedRoom_start_lt G s hGs sign j hu)
  collar_width_upper := fun sign j u hu =>
    G.collar_width_upper sign j u (restrictedRoom_start_lt G s hGs sign j hu)
  collar_width_quarter := fun sign j u hu =>
    G.collar_width_quarter sign j u (restrictedRoom_start_lt G s hGs sign j hu)
  side_width_lower := fun sign j u hu =>
    G.side_width_lower sign j u (restrictedRoom_start_lt G s hGs sign j hu)
  rates_positive := fun sign j u hu =>
    G.rates_positive sign j u (restrictedRoom_start_lt G s hGs sign j hu)
  good_equation := fun sign j u hu =>
    G.good_equation sign j u (restrictedRoom_start_lt G s hGs sign j hu)
  good_phase := fun sign j u hu =>
    G.good_phase sign j u (restrictedRoom_start_lt G s hGs sign j hu)
  sideDefining := G.sideDefining
  side_equation := fun sign j u hu =>
    G.side_equation sign j u (restrictedRoom_start_lt G s hGs sign j hu)
  side_approximation := fun sign j z hz =>
    G.side_approximation sign j z (restrictedRoom_mem_domain G s hGs sign j z hz)
  good_cost := fun sign j z hz => by
    rw [restrictedRoom_collar] at hz
    exact G.good_cost sign j z hz.1
  retained_buffer := fun sign j i z hji hz =>
    G.retained_buffer sign j i z hji
      (restrictedRoom_mem_domain G s hGs sign j z hz)
  side_buffer := fun sign j z hz => by
    rw [restrictedRoom_fringe] at hz
    exact G.side_buffer sign j z hz.1
  later_ratio := fun sign j i l z hji hil hz => by
    rw [restrictedRoom_fringe] at hz
    exact G.later_ratio sign j i l z hji hil hz.1
  later_join_cost := fun sign j i z hji hz => by
    rw [restrictedRoom_collar] at hz
    exact G.later_join_cost sign j i z hji hz.1
  exceptional_speed_bound := fun sign j hj z hz =>
    G.exceptional_speed_bound sign j hj z
      (restrictedRoom_mem_domain G s hGs sign j z hz)
  exceptional_large_speed := fun sign j hj u hu hlarge =>
    G.exceptional_large_speed sign j hj u
      (restrictedRoom_start_lt G s hGs sign j hu) hlarge
  entering_boundary := fun sign j hj u hu =>
    G.entering_boundary sign j hj u (lt_of_le_of_lt hGs hu)
  contours_nested := fun sign j hj u hu =>
    G.contours_nested sign j hj u (lt_of_le_of_lt hGs hu)
  inward_positive := fun sign j z hz hside =>
    G.inward_positive sign j z
      (restrictedRoom_mem_domain G s hGs sign j z hz) hside
  inward_buffer := fun sign j z hz hside =>
    G.inward_buffer sign j z
      (restrictedRoom_mem_domain G s hGs sign j z hz) hside
  entering_overlap := by
    intro sign j hj z hz
    rw [restrictedRoom_collar] at hz
    have hdom := G.entering_overlap sign j hj hz.1
    rw [restrictedRoom_domain]
    exact ⟨hdom, hz.2⟩
  fringe_overlap := by
    intro sign j hj z hz
    rw [restrictedRoom_fringe] at hz
    have hdom := G.fringe_overlap sign j hj hz.1
    rw [restrictedRoom_domain]
    exact ⟨hdom, hz.2⟩
  first_lower := fun j hj sign u hu =>
    G.first_lower j hj sign u (lt_of_le_of_lt hGs hu)
  root_ray := by
    intro j hj sign u hu
    change s < u at hu
    have hroot := G.root_ray j hj sign u
      (restrictedRoom_start_lt G s hGs sign j hu)
    rw [restrictedRoom_domain]
    exact ⟨hroot, by simpa using hu⟩

/-- A later common start retains all angular functions and constants.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem restrictedGeometry_exists {m k : ℕ} (F : FlagSignature m k)
    (P : FreePath F) (G : AngularGeometry P) (s : ℝ)
    (hGs : G.commonStart ≤ s) :
    ∃ Q : AngularGeometry P,
      Q.commonStart = s ∧ Q.determination = G.determination ∧
      Q.sideDefining = G.sideDefining ∧ Q.sideWeight = G.sideWeight ∧
      Q.sidePower = G.sidePower ∧ Q.epsilon = G.epsilon ∧
      Q.constant = G.constant ∧ Q.error = G.error ∧
      Q.jetOrder = G.jetOrder ∧ Q.polylogPower = G.polylogPower ∧
      Q.bufferPower = G.bufferPower ∧
      (∀ sign j, (Q.room sign j).start = s ∧
        (Q.room sign j).lower = (G.room sign j).lower ∧
        (Q.room sign j).good = (G.room sign j).good ∧
        (Q.room sign j).side = (G.room sign j).side ∧
        (Q.room sign j).upper = (G.room sign j).upper ∧
        (Q.room sign j).collarWidth = (G.room sign j).collarWidth ∧
        (Q.room sign j).sideWidth = (G.room sign j).sideWidth) ∧
      (∀ sign j, (Q.room sign j).domain =
        (G.room sign j).domain ∩ {z | s < z.re}) ∧
      (∀ sign j, (Q.room sign j).collar =
        (G.room sign j).collar ∩ {z | s < z.re}) ∧
      (∀ sign j, (Q.room sign j).fringe =
        (G.room sign j).fringe ∩ {z | s < z.re}) := by
  let Q := restrictAngularGeometry G s hGs
  refine ⟨Q, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_⟩
  · intro sign j
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro sign j
    exact restrictedRoom_domain G s hGs sign j
  · intro sign j
    exact restrictedRoom_collar G s hGs sign j
  · intro sign j
    exact restrictedRoom_fringe G s hGs sign j

end Hilbert16.PackageProofs.RetainedContours
