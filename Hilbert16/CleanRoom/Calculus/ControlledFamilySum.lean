import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LoweredFamily
/-! # A disjoint union of two controlled families
Source: 04-calculus.tex:46–77,745–786.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι κ : Type}

/-- The sum of two moduli controls both errors on their common range. -/
def addVanishingModuli (a b : VanishingModulus) : VanishingModulus where
  value u := a.value u + b.value u
  nonnegative u := add_nonneg (a.nonnegative u) (b.nonnegative u)
  tends_zero := by simpa only [add_zero] using a.tends_zero.add b.tends_zero

/-- Two families of one request and numerical threshold can be read
together. Each member keeps its own test. -/
def sumControlledFamilies (A : ControlledPacketTests F b R ι) (B : ControlledPacketTests F b R κ)
    (threshold : B.threshold = A.threshold) : ControlledPacketTests F b R (ι ⊕ κ) where
  test := Sum.elim A.test B.test
  ordinary_forward_strip i := by
    cases i with
    | inl i => exact A.ordinary_forward_strip i
    | inr i => exact B.ordinary_forward_strip i
  ordinary_room_width i := by
    cases i with
    | inl i => exact A.ordinary_room_width i
    | inr i => exact B.ordinary_room_width i
  startFloor := max A.startFloor B.startFloor
  start_floor i := by
    cases i with
    | inl i =>
      exact fun s j h => (sub_le_sub_left (le_max_left _ _) _).trans (A.start_floor i s j h)
    | inr i =>
      exact fun s j h => (sub_le_sub_left (le_max_right _ _) _).trans (B.start_floor i s j h)
  anchorFloor := max A.anchorFloor B.anchorFloor
  anchor_floor i := by
    cases i with
    | inl i => exact (neg_le_neg (le_max_left _ _)).trans (A.anchor_floor i)
    | inr i => exact (neg_le_neg (le_max_right _ _)).trans (B.anchor_floor i)
  polylogBound := max A.polylogBound B.polylogBound
  polylog_bound i := by
    cases i with
    | inl i => exact (A.polylog_bound i).trans (le_max_left _ _)
    | inr i => exact (B.polylog_bound i).trans (le_max_right _ _)
  bufferBound := max A.bufferBound B.bufferBound
  buffer_bound i := by
    cases i with
    | inl i => exact (A.buffer_bound i).trans (le_max_left _ _)
    | inr i => exact (B.buffer_bound i).trans (le_max_right _ _)
  free_rules := Sum.rec A.free_rules B.free_rules
  cap_control := by
    intro d e c successor earlier child free ε positive
    obtain ⟨a, aReady⟩ := A.cap_control d e c successor earlier child free ε positive
    obtain ⟨b, bReady⟩ := B.cap_control d e c successor earlier child free ε positive
    refine ⟨max a b, fun i u start cut => ?_⟩
    cases i with
    | inl i => exact aReady i u ((le_max_left _ _).trans start) cut
    | inr i => exact bReady i u ((le_max_right _ _).trans start) cut
  commonBound := max A.commonBound B.commonBound
  commonBound_positive := A.commonBound_positive.trans_le (le_max_left _ _)
  smallJets L := addVanishingModuli (A.smallJets L) (B.smallJets L)
  threshold := A.threshold
  logarithm_comparisons := A.logarithm_comparisons
  speed_comparisons := A.speed_comparisons
  gap_comparisons := A.gap_comparisons
  speed_gap_comparisons := A.speed_gap_comparisons
  comparisons_diverge i e he := by
    cases i with
    | inl i => exact A.comparisons_diverge i e he
    | inr i => exact B.comparisons_diverge i e (threshold ▸ he)
  ordinary_jet_bound i j a order u domain cut := by
    cases i with
    | inl i => exact (A.ordinary_jet_bound i j a order u domain cut).trans (le_max_left _ _)
    | inr i => exact (B.ordinary_jet_bound i j a order u domain cut).trans (le_max_right _ _)
  positive_jet_small L i j a positive order u domain cut near := by
    cases i with
    | inl i =>
      exact (A.positive_jet_small L i j a positive order u domain cut near).trans
        (le_add_of_nonneg_right ((B.smallJets L).nonnegative u))
    | inr i =>
      exact (B.positive_jet_small L i j a positive order u domain cut near).trans
        (le_add_of_nonneg_left ((A.smallJets L).nonnegative u))
  backgroundControl := Sum.elim A.backgroundControl B.backgroundControl
  background_domain i := by
    cases i with
    | inl i => exact A.background_domain i
    | inr i => exact B.background_domain i
  background_value i := by
    cases i with
    | inl i => exact A.background_value i
    | inr i => exact B.background_value i
  background_reference i := by
    cases i with
    | inl i => exact A.background_reference i
    | inr i => exact B.background_reference i
  background_bound i s j l := by
    cases i with
    | inl i => exact (A.background_bound i s j l).trans (le_max_left _ _)
    | inr i => exact (B.background_bound i s j l).trans (le_max_right _ _)
  geometry_bound i := by
    cases i with
    | inl i => exact (A.geometry_bound i).trans (le_max_left _ _)
    | inr i => exact (B.geometry_bound i).trans (le_max_right _ _)
  geometry_error := addVanishingModuli A.geometry_error B.geometry_error
  geometry_error_bound i u cut := by
    cases i with
    | inl i =>
      exact (A.geometry_error_bound i u cut).trans
        (le_add_of_nonneg_right (B.geometry_error.nonnegative u))
    | inr i =>
      exact (B.geometry_error_bound i u cut).trans
        (le_add_of_nonneg_left (A.geometry_error.nonnegative u))
  individual_return U opened base i := by
    cases i with
    | inl i => exact A.individual_return U opened base i
    | inr i => exact B.individual_return U opened base i
  ordinary_room_growth := by
    obtain ⟨a, growthA⟩ := A.ordinary_room_growth
    obtain ⟨b, growthB⟩ := B.ordinary_room_growth
    refine ⟨max a b, fun i s j z hz cut ready => ?_⟩
    cases i with
    | inl i =>
      exact (growthA i s j z hz cut ready).trans <|
        mul_le_mul_of_nonneg_right (le_max_left _ _) (ordinaryRoomGrowthFactor_nonneg (A.test i).geometry hz)
    | inr i =>
      exact (growthB i s j z hz cut (threshold ▸ ready)).trans <|
        mul_le_mul_of_nonneg_right (le_max_right _ _) (ordinaryRoomGrowthFactor_nonneg (B.test i).geometry hz)
  ordinary_room_drift := by
    obtain ⟨a, driftA⟩ := A.ordinary_room_drift
    obtain ⟨b, driftB⟩ := B.ordinary_room_drift
    refine ⟨max a b, fun i s j z hz cut height => ?_⟩
    cases i with
    | inl i => exact (driftA i s j z hz cut height).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    | inr i => exact (driftB i s j z hz cut height).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  ordinary_derivative_taylor := by
    obtain ⟨a, a0, taylorA⟩ := A.ordinary_derivative_taylor
    obtain ⟨b, _, taylorB⟩ := B.ordinary_derivative_taylor
    refine ⟨max a b, a0.trans (le_max_left _ _), fun i s j l u v inside => ?_⟩
    cases i with
    | inl i =>
      obtain ⟨jets, compare⟩ := taylorA i s j l u v inside
      exact ⟨fun p p0 pM => (jets p p0 pM).trans (le_max_left _ _),
        fun q p qM p0 pq => (compare q p qM p0 pq).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg _) _))⟩
    | inr i =>
      obtain ⟨jets, compare⟩ := taylorB i s j l u v inside
      exact ⟨fun p p0 pM => (jets p p0 pM).trans (le_max_right _ _),
        fun q p qM p0 pq => (compare q p qM p0 pq).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (abs_nonneg _) _))⟩

#print axioms sumControlledFamilies

end Hilbert16.CleanRoom
