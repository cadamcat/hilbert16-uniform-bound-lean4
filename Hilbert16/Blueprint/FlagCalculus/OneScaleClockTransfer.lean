import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-! # Transferring one-scale geometry to the same entire clock -/

noncomputable section

namespace Hilbert16.Blueprint

/-- The entire one-scale clock has arbitrary start and anchor labels.
Its actual functions are independent of both labels. -/
def sourceFreePath (start anchor : ℝ) (hanchor : start < anchor) :
    FreePath singleFreeSignature where
  domain := Set.univ
  domain_open := isOpen_univ
  start := start
  ray := by intros; trivial
  anchor := anchor
  anchor_after_start := hanchor
  freeLog z _ := Complex.exp z
  freeLog_analytic := fun z _ => analyticAt_pi_iff.mpr fun _ => analyticAt_cexp
  freeLog_real := by intro u hu i; simp
  referenceBackground := fun _ _ => 0
  referenceBackground_smooth := contDiff_const
  referenceLog := fun _ => Real.exp
  referenceLog_smooth := fun _ => Real.contDiff_exp
  free_agreement := fun _ u _ => (Complex.exp_ofReal_re u).symm
  dependent_agreement := by intro i u hu hi; exact (hi ⟨i, rfl⟩).elim
  smallestNode := 0
  smallest_last := rfl
  smallest_free := ⟨0, rfl⟩
  smallest_log := by intros; rfl
  uncappedAnchor := fun _ => none
  uncapped_positive := by intro i x h; cases h

/-- Literal band functions are retained on the same entire source clock. -/
def BandDetermination.sourceClockTransfer {q : ℕ}
    (D : BandDetermination (singleFreePath q))
    (start anchor : ℝ) (hanchor : start < anchor) :
    BandDetermination (sourceFreePath start anchor hanchor) where
  domain := D.domain
  domain_open := D.domain_open
  background := D.background
  background_smooth := D.background_smooth
  logarithm := D.logarithm
  logarithm_smooth := D.logarithm_smooth
  free_identity := D.free_identity
  dependency_identity := D.dependency_identity

/-- A source geometry transfers to the identical entire clock with any
admissible start and anchor labels. No newly introduced entering node exists
in one scale. Source: 02-flags.tex:288–294; 03-separation.tex:78–112. -/
def AngularGeometry.sourceClockTransfer {q : ℕ} (G : AngularGeometry (singleFreePath q))
    (start anchor : ℝ) (hanchor : start < anchor) (hstart : start ≤ G.commonStart) :
    AngularGeometry (sourceFreePath start anchor hanchor) where
  room := G.room
  commonStart := G.commonStart
  common_start := G.common_start
  path_start := hstart
  determination := fun sign j => (G.determination sign j).sourceClockTransfer start anchor hanchor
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

/-- All independent function values and original contour rooms survive
this transfer exactly. -/
theorem AngularGeometry.sourceClockTransfer_rooms {q : ℕ}
    (G : AngularGeometry (singleFreePath q)) (start anchor : ℝ)
    (hanchor : start < anchor) (hstart : start ≤ G.commonStart) :
    (G.sourceClockTransfer start anchor hanchor hstart).room = G.room ∧
    (G.sourceClockTransfer start anchor hanchor hstart).constant = G.constant ∧
    (G.sourceClockTransfer start anchor hanchor hstart).epsilon = G.epsilon := ⟨rfl, rfl, rfl⟩

#print axioms AngularGeometry.sourceClockTransfer
#print axioms AngularGeometry.sourceClockTransfer_rooms

end Hilbert16.Blueprint
