import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.BackgroundLowerOrder
/-! # Finite request restriction at a lower Taylor order -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical
open scoped Topology

/-- A genuine controlled angular family serves a smaller finite Taylor
request on the same independent inputs, with a fixed common background
Taylor constant on a uniformly bounded strip. All local marks and
numerical path functions are retained by the test restriction. -/
def ControlledPacketTests.weakenLowerTaylor {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R O : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b O ι)
    (h : R.Refines O) (V : ℝ) (hV : 0 < V)
    (height : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → |z.im| < V) :
    ControlledPacketTests F b R ι :=
  have htaylor : R.taylorOrder ≤ O.taylorOrder := h.2.2.2.2.2.2.2.2.2.1
  have hjet : R.jetOrder ≤ O.jetOrder := h.2.2.2.2.2.2.2.2.1
  have hcut : ∀ i, (A.test i).workingAnchor - O.backstep ≤ (A.test i).workingAnchor - R.backstep :=
    fun _ => sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _
  have hsub : ∀ i sign j, (((A.test i).weaken h).geometry.room sign j).domain ⊆
      ((A.test i).geometry.room sign j).domain := fun i _ _ _ hz => (A.test i).weaken_domain_subset h hz
  let controls (i : ι) (sign : Bool) (j l : Fin m) :=
    Hilbert16.OneRateLayers.PathSupply.ControlledBackground.exists_lowerOrder
      (A.backgroundControl i sign j l) R.taylorOrder htaylor V hV
  let bound := ((O.taylorOrder : ℝ)+2)*A.commonBound*(1+V)^(O.taylorOrder+1)
  let common := max A.commonBound bound
  { test := fun i => (A.test i).weaken h
    ordinary_derivative_taylor := A.ordinary_derivative_taylor.restrict id (fun _ => rfl)
      (fun _ => rfl) hsub htaylor
    ordinary_forward_strip := fun i z hz hf hw =>
      A.ordinary_forward_strip i z (by
        rw [(A.test i).geometry_backstep]
        exact lt_of_le_of_lt (hcut i) hz) ((hcut i).trans hf) hw
    ordinary_room_width := fun i sign j z hz => A.ordinary_room_width i sign j z (hsub i sign j hz)
    anchorFloor := A.anchorFloor
    anchor_floor := A.anchor_floor
    startFloor := A.startFloor
    start_floor := fun i sign j hj => by
      have hfloor := A.start_floor i sign j hj
      rw [(A.test i).geometry.common_start, (A.test i).geometry_backstep] at hfloor
      exact hfloor.trans (hcut i)
    polylogBound := A.polylogBound
    polylog_bound := A.polylog_bound
    bufferBound := A.bufferBound
    buffer_bound := A.buffer_bound
    free_rules := A.free_rules
    cap_control := A.cap_control.reindex id (fun _ => rfl) hcut
    commonBound := common
    commonBound_positive := A.commonBound_positive.trans_le (le_max_left _ _)
    smallJets := A.smallJets
    threshold := A.threshold
    logarithm_comparisons := A.logarithm_comparisons
    speed_comparisons := A.speed_comparisons
    gap_comparisons := A.gap_comparisons
    speed_gap_comparisons := A.speed_gap_comparisons
    comparisons_diverge := A.comparisons_diverge
    ordinary_jet_bound := fun i j a ha u hu hf =>
      (A.ordinary_jet_bound i j a (ha.trans hjet) u hu ((hcut i).trans hf)).trans (le_max_left _ _)
    positive_jet_small := fun L i j a ha0 ha u hu hf hw =>
      A.positive_jet_small L i j a ha0 (ha.trans hjet) u hu ((hcut i).trans hf) hw
    backgroundControl := fun i sign j l => (controls i sign j l).choose
    background_domain := by
      intro i sign j l z hz
      rw [(controls i sign j l).choose_spec.1]
      exact ⟨A.background_domain i sign j l ⟨hsub i sign j hz.1, (hcut i).trans hz.2⟩,
        height i sign j z (hsub i sign j hz.1)⟩
    background_value := by
      intro i sign j l
      rw [(controls i sign j l).choose_spec.2.1]
      exact (A.background_value i sign j l).mono (hsub i sign j)
    background_reference := by
      intro i sign j l u
      rw [(controls i sign j l).choose_spec.2.2.1]
      exact A.background_reference i sign j l u
    background_bound := by
      intro i sign j l
      rw [(controls i sign j l).choose_spec.2.2.2]
      apply le_trans _ (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (A.background_bound i sign j l) (by positivity))
        (pow_nonneg (by linarith) _)
    geometry_bound := fun i => (A.geometry_bound i).trans (le_max_left _ _)
    geometry_error := A.geometry_error
    geometry_error_bound := fun i u hf => A.geometry_error_bound i u ((hcut i).trans hf)
    individual_return := A.individual_return
    ordinary_room_growth := let ⟨K, hK⟩ := A.ordinary_room_growth
      ⟨K, fun i sign j z hz hf hr => hK i sign j z (hsub i sign j hz) ((hcut i).trans hf) hr⟩
    ordinary_room_drift := let ⟨C, hC⟩ := A.ordinary_room_drift
      ⟨C, fun i sign j z hz hf hv => hC i sign j z (hsub i sign j hz) ((hcut i).trans hf) hv⟩ }


/-- The lower Taylor family has precisely the restricted original tests.
Consequently exact local flags may be restricted with no choice of new marks. -/
theorem ControlledPacketTests.weakenLowerTaylor_test {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R O : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b O ι)
    (h : R.Refines O) (V : ℝ) (hV : 0 < V)
    (height : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → |z.im| < V)
    (i : ι) : (A.weakenLowerTaylor h V hV height).test i = (A.test i).weaken h := rfl

#print axioms ControlledPacketTests.weakenLowerTaylor
#print axioms ControlledPacketTests.weakenLowerTaylor_test

end Hilbert16.Blueprint
