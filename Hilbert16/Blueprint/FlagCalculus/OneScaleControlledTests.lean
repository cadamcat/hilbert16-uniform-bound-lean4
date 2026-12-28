import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AngularControlTransport
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryRoomStrips
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.SingleFreeGlobalRules
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.FamilyCapControl
/-! # Controlled packet tests for one independent free scale -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- The sole logarithmic clock is the prescribed entire real exponential
on the forward ray. Source: 02-flags.tex:288–294. -/
theorem FreePath.single_reference_exp (P : FreePath singleFreeSignature) :
    P.referenceLog 0 =ᶠ[atTop] Real.exp := by
  have hs : P.smallestNode = 0 := Subsingleton.elim _ _
  filter_upwards [eventually_gt_atTop P.start] with u hu
  simpa only [hs] using P.smallest_log u hu

/-- Its actual real speed is the same exponential, by local agreement
before differentiation. Source: 02-flags.tex:288–294,366–407. -/
theorem FreePath.single_rate_exp (P : FreePath singleFreeSignature) :
    P.rate 0 =ᶠ[atTop] Real.exp := by
  have hs : P.smallestNode = 0 := Subsingleton.elim _ _
  filter_upwards [eventually_gt_atTop P.start] with u hu
  have heq : P.referenceLog 0 =ᶠ[𝓝 u] Real.exp :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds hu) (fun v hv => by
      change P.referenceLog 0 v = Real.exp v
      simpa only [hs] using P.smallest_log v hv)
  simpa only [FreePath.rate, Real.deriv_exp] using heq.deriv_eq

/-- The required clock and speed comparisons diverge on every selected
one-scale path; no relation between different paths is needed. -/
def oneScaleSourceThreshold : RateThreshold 1 :=
  ⟨[(.logarithm 0, 0), (.speed 0, 0)]⟩

/-- Original ordinary-family controls, original angular geometry and the
selected global free rules assemble into a complete packet-test family,
with literal zero backgrounds. All
constants here precede any subsequent numerical packet response.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–127. -/
def oneScaleControlledTests {n : ℕ} {b : Space n} {R : PacketRequest 1 n 1 b}
    {ι : Type} (tests : ι → PacketTest singleFreeSignature n b R)
    (hfree : ∀ i, FollowsFreeRules (tests i).path)
    (ordinary : ControlledFamily ι n b R.jetOrder)
    (same_ordinary : ∀ i, (tests i).ordinary = ordinary.test i)
    (ordinaryBound geometryBound : ℝ) (ordinary_positive : 0 < ordinaryBound)
    (jets : ∀ i j a, a ≤ R.jetOrder → ∀ u : ℝ,
      (u : ℂ) ∈ (tests i).ordinary.domain →
      ‖realJet a (fun v => ((tests i).ordinary.real_reference v j : ℂ)) u‖ ≤ ordinaryBound)
    (geometry_bound : ∀ i, (tests i).geometry.constant ≤ geometryBound)
    (geometryError : VanishingModulus)
    (geometry_error : ∀ i u, (tests i).geometry.error.value u ≤ geometryError.value u)
    (background_zero : ∀ i sign j l z, z ∈ ((tests i).geometry.room sign j).domain →
      ((tests i).geometry.determination sign j).background z l = 0)
    (reference_zero : ∀ i u l, (tests i).path.referenceBackground u l = 0)
    (polylogBound : ℕ) (polylog_bound : ∀ i, (tests i).geometry.polylogPower ≤ polylogBound)
    (bufferBound : ℕ) (buffer_bound : ∀ i, (tests i).geometry.bufferPower ≤ bufferBound)
    (strips : ∀ i, OrdinaryRoomStripData (tests i))
    (anchorFloor : ℝ) (anchor_floor : ∀ i, -anchorFloor ≤ (tests i).path.anchor)
    (growth : OrdinaryRoomGrowth tests oneScaleSourceThreshold)
    (drift : OrdinaryRoomDrift tests)
    (ordinaryTaylor : OrdinaryDerivativeTaylor (fun i => (tests i).ordinary)
      (fun i sign j => ((tests i).geometry.room sign j).domain) R.taylorOrder) :
    ControlledPacketTests singleFreeSignature b R ι where
  test := tests
  ordinary_forward_strip := fun i => (strips i).forward
  ordinary_room_width := fun i => (strips i).width
  anchorFloor := anchorFloor
  anchor_floor := anchor_floor
  startFloor := (singleScaleAngularControls tests polylogBound polylog_bound bufferBound buffer_bound).startFloor
  start_floor := (singleScaleAngularControls tests polylogBound polylog_bound bufferBound buffer_bound).start_floor
  polylogBound := (singleScaleAngularControls tests polylogBound polylog_bound bufferBound buffer_bound).polylogBound
  polylog_bound := (singleScaleAngularControls tests polylogBound polylog_bound bufferBound buffer_bound).polylog_bound
  bufferBound := bufferBound
  buffer_bound := buffer_bound
  free_rules := hfree
  cap_control := FamilyCapControl.all_free tests (fun j => ⟨j, rfl⟩)
  commonBound := max ordinaryBound (max geometryBound 1)
  commonBound_positive := lt_of_lt_of_le ordinary_positive (le_max_left _ _)
  smallJets := fun _ => ⟨ordinary.smallJetModulus, ordinary.modulus_nonnegative, ordinary.modulus_zero⟩
  threshold := oneScaleSourceThreshold
  logarithm_comparisons := by
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact ⟨(.logarithm 0, 0), by simp [oneScaleSourceThreshold], rfl⟩
  speed_comparisons := by
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact ⟨(.speed 0, 0), by simp [oneScaleSourceThreshold], rfl⟩
  gap_comparisons := by
    intro i j hij
    have heq : i = j := Subsingleton.elim _ _
    subst j
    exact (lt_irrefl _ hij).elim
  speed_gap_comparisons := by
    intro i j hij
    have heq : i = j := Subsingleton.elim _ _
    subst j
    exact (lt_irrefl _ hij).elim
  comparisons_diverge := by
    intro i e he
    have he' : e = (.logarithm 0, 0) ∨ e = (.speed 0, 0) := by
      simpa [oneScaleSourceThreshold] using he
    rcases he' with rfl | rfl
    · exact Real.tendsto_exp_atTop.congr' (tests i).path.single_reference_exp.symm
    · exact Real.tendsto_exp_atTop.congr' (tests i).path.single_rate_exp.symm
  ordinary_jet_bound := fun i j a ha u hu _ => (jets i j a ha u hu).trans (le_max_left _ _)
  positive_jet_small := by
    intro _ i j a ha horder u hu _ _
    rw [same_ordinary i] at hu ⊢
    exact ordinary.jet_bound i j a ha horder u hu
  backgroundControl := fun _ _ _ _ => zeroControlledBackground R.taylorOrder
  background_domain := fun _ _ _ _ => subset_univ _
  background_value := fun i sign j l z hz => (background_zero i sign j l z hz).symm
  background_reference := by
    intro i sign j l u
    change (0 : ℂ) = ((tests i).path.referenceBackground u l : ℂ)
    rw [reference_zero, Complex.ofReal_zero]
  background_bound := fun _ _ _ _ => (le_max_right geometryBound 1).trans (le_max_right _ _)
  geometry_bound := fun i => (geometry_bound i).trans
    ((le_max_left geometryBound 1).trans (le_max_right _ _))
  geometry_error := geometryError
  geometry_error_bound := fun i u _ => geometry_error i u
  individual_return := by
    intro W hW hb i
    obtain ⟨s, hs⟩ := ordinary.individual_return W hW hb i
    refine ⟨s, ?_⟩
    intro u hu
    rw [same_ordinary i]
    exact hs u hu
  ordinary_room_growth := growth
  ordinary_room_drift := drift
  ordinary_derivative_taylor := ordinaryTaylor

#print axioms FreePath.single_reference_exp
#print axioms FreePath.single_rate_exp
#print axioms oneScaleControlledTests

end Hilbert16.Blueprint
