import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagGeometry
/-! # Reanchoring one-scale source paths without changing their contours -/

noncomputable section

namespace Hilbert16.Blueprint

/-- Reanchoring preserves every actual free and background function. -/
def FreePath.reanchor {m k : ℕ} {F : FlagSignature m k} (P : FreePath F)
    (anchor : ℝ) (hanchor : P.start < anchor) : FreePath F :=
  { P with anchor := anchor, anchor_after_start := hanchor }

/-- A band determination is unchanged as a local function under reanchoring. -/
def BandDetermination.reanchor {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (D : BandDetermination P) (anchor : ℝ) (hanchor : P.start < anchor) :
    BandDetermination (P.reanchor anchor hanchor) where
  domain := D.domain
  domain_open := D.domain_open
  background := D.background
  background_smooth := D.background_smooth
  logarithm := D.logarithm
  logarithm_smooth := D.logarithm_smooth
  free_identity := D.free_identity
  dependency_identity := D.dependency_identity

/-- A single-node geometry has no exceptional entering node, so its
complete contours and constants are independent of the anchor label.
Source: 02-flags.tex:288–294; 03-separation.tex:78–112. -/
def AngularGeometry.reanchor {P : FreePath singleFreeSignature} (G : AngularGeometry P)
    (anchor : ℝ) (hanchor : P.start < anchor) :
    AngularGeometry (P.reanchor anchor hanchor) where
  room := G.room
  commonStart := G.commonStart
  common_start := G.common_start
  path_start := G.path_start
  determination := fun sign j => (G.determination sign j).reanchor anchor hanchor
  domain_inside := G.domain_inside
  path_domain := G.path_domain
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
  reference_positive := G.reference_positive
  real_rate_bounds := G.real_rate_bounds
  real_rate_order := G.real_rate_order
  real_gap_bounds := G.real_gap_bounds
  relative_gap_speed := G.relative_gap_speed
  reference_jet_bounds := G.reference_jet_bounds
  gap_jet_bounds := G.gap_jet_bounds
  second_rate_small := G.second_rate_small
  angular_width := G.angular_width
  angular_real := G.angular_real
  angular_imaginary := G.angular_imaginary
  angular_gap := G.angular_gap
  angular_speed := G.angular_speed
  vertical_real_speed := G.vertical_real_speed
  horizontal_phase := G.horizontal_phase
  free_path_jets := G.free_path_jets
  collar_width_lower := G.collar_width_lower
  collar_width_upper := G.collar_width_upper
  collar_width_quarter := G.collar_width_quarter
  side_width_lower := G.side_width_lower
  rates_positive := G.rates_positive
  good_equation := G.good_equation
  good_phase := G.good_phase
  sideDefining := G.sideDefining
  side_equation := G.side_equation
  side_approximation := G.side_approximation
  good_cost := G.good_cost
  retained_buffer := G.retained_buffer
  side_buffer := G.side_buffer
  later_ratio := G.later_ratio
  later_join_cost := G.later_join_cost
  exceptional_speed_bound := G.exceptional_speed_bound
  exceptional_large_speed := by
    intro sign j hj
    have hlt := j.isLt
    omega
  entering_boundary := G.entering_boundary
  contours_nested := G.contours_nested
  inward_positive := G.inward_positive
  inward_buffer := G.inward_buffer
  entering_overlap := G.entering_overlap
  fringe_overlap := G.fringe_overlap
  first_lower := G.first_lower
  root_ray := G.root_ray

/-- Every original room and numerical constant is literally retained. -/
theorem AngularGeometry.reanchor_rooms {P : FreePath singleFreeSignature}
    (G : AngularGeometry P) (anchor : ℝ) (hanchor : P.start < anchor) :
    (G.reanchor anchor hanchor).room = G.room ∧
    (G.reanchor anchor hanchor).constant = G.constant ∧
    (G.reanchor anchor hanchor).epsilon = G.epsilon := ⟨rfl, rfl, rfl⟩

#print axioms AngularGeometry.reanchor
#print axioms AngularGeometry.reanchor_rooms

end Hilbert16.Blueprint
