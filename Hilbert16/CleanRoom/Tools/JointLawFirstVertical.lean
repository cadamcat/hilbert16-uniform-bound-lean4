import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.VerticalFreeJets
import Hilbert16.FlagPaths.TaylorPoly
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
/-! # Ordinary growth from the first vertical comparison

The first real slopes and the differentiated linear Taylor errors of a controlled family bound its ordinary growth in
the rooms without elapsed time. Source: `02-flags.tex:338–364`; `04-calculus.tex:46–62,110–127,746–784`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.RateFamilyPreparation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The first real slopes and differentiated linear Taylor errors have a
common bound on the actual rooms. The comparison is independent of the
request's value Taylor order.
Source: 02-flags.tex:338–364; 04-calculus.tex:46–62,110–127,746–784. -/
def FirstVerticalOrdinaryComparison (A : ControlledPacketTests F b R ι) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ i sign band j (u v : ℝ),
    (u : ℂ) + Complex.I * v ∈ ((A.test i).geometry.room sign band).domain →
    let ref := fun w => ((A.test i).ordinary.real_reference w j : ℂ)
    ‖realJet 1 ref u‖ ≤ K ∧
      ‖realJet 1 (fun y => (A.test i).ordinary.value ((u : ℂ) + Complex.I * y) j) v -
        realJet 1 (realTaylor 1 ref u) v‖ ≤ K * |v|

private theorem ordinaryRoomGrowth_of_first_vertical_rows (test : ι → PacketTest F n b R)
    (H : RateThreshold m) (N : ℕ) (buffer : ∀ i, (test i).geometry.bufferPower ≤ N)
    {heightBound K : ℝ} (nonneg : 0 ≤ K)
    (height : ∀ i sign band z, z ∈ ((test i).geometry.room sign band).domain → |z.im| ≤ heightBound)
    (comparison : ∀ i sign band j (u v : ℝ),
      (u : ℂ) + Complex.I * v ∈ ((test i).geometry.room sign band).domain →
      let ref := fun w => ((test i).ordinary.real_reference w j : ℂ)
      ‖realJet 1 ref u‖ ≤ K ∧
        ‖realJet 1 (fun y => (test i).ordinary.value ((u : ℂ) + Complex.I * y) j) v -
          realJet 1 (realTaylor 1 ref u) v‖ ≤ K * |v|) : OrdinaryRoomGrowth test H := by
  refine OrdinaryRoomGrowth.of_deriv_bound test H N buffer (K * max 0 heightBound + K) ?_
  intro i sign band z inside _ _
  let O := (test i).ordinary
  have domain : z ∈ O.domain := ((test i).room_ordinary_range inside).1
  have point : (z.re : ℂ) + Complex.I * z.im = z := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  let f := fun w => O.value w j
  let ref := fun w => (O.real_reference w j : ℂ)
  have differential : HasDerivAt O.value (deriv O.value z) z :=
    (O.holomorphic z domain).differentiableAt.hasDerivAt
  have component : deriv f z = deriv O.value z j :=
    ((ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt z
      differential).deriv
  have analytic : AnalyticOnNhd ℂ f O.domain :=
    fun w hw => (analyticAt_pi_iff.mp (O.holomorphic w hw)) j
  have vertical : realJet 1 (fun y => f ((z.re : ℂ) + Complex.I * y)) z.im =
      Complex.I * deriv f z := by
    have line : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := by rw [← mul_comm Complex.I, point]
    simpa only [← mul_comm Complex.I, pow_one, iteratedDeriv_one, point] using
      holomorphicLine_realJet O.domain_open analytic z.im Complex.I (z.re : ℂ) 1 (by rwa [line])
  have linear : realJet 1 (realTaylor 1 ref z.re) z.im = Complex.I * realJet 1 ref z.re := by
    norm_num [Hilbert16.FlagPaths.realJet_realTaylor, Finset.sum_range_succ]
  obtain ⟨slope, error⟩ := comparison i sign band j z.re z.im (point.symm ▸ inside)
  change ‖realJet 1 (fun y => f ((z.re : ℂ) + Complex.I * y)) z.im -
    realJet 1 (realTaylor 1 ref z.re) z.im‖ ≤ K * |z.im| at error
  rw [vertical, linear, ← mul_sub, norm_mul, Complex.norm_I, one_mul] at error
  rw [← component]
  exact ((norm_le_norm_sub_add _ _).trans (add_le_add error slope)).trans
    (add_le_add (mul_le_mul_of_nonneg_left
      ((height i sign band z inside).trans (le_max_right _ _)) nonneg) le_rfl)

/-- The linear differentiated Taylor comparison bounds ordinary growth
throughout the rooms without a further time threshold.
Source: 04-calculus.tex:46–62,110–127,746–784. -/
theorem ordinaryRoomGrowth_nil_of_first_vertical (A : ControlledPacketTests F b R ι)
    (control : FirstVerticalOrdinaryComparison A) :
    OrdinaryRoomGrowth A.test ⟨[]⟩ := by
  obtain ⟨K, nonneg, comparison⟩ := control
  exact ordinaryRoomGrowth_of_first_vertical_rows A.test _ A.bufferBound A.buffer_bound nonneg
    (controlledFamily_height_square A A.commonBound le_rfl) comparison

/-- The linear differentiated Taylor comparison gives numerical ordinary
growth without elapsed time comparisons.
Source: 04-calculus.tex:46–62,110–127,746–784. -/
theorem rateGapOrdinaryGrowth_of_first_vertical (A : ControlledPacketTests F b R ι)
    (control : FirstVerticalOrdinaryComparison A) :
    RateGapOrdinaryGrowth A :=
  ⟨⟨[]⟩, CommonFar.nil, ordinaryRoomGrowth_nil_of_first_vertical A control⟩

/-- Read the first vertical comparison, including the first slope, on
the actual tested angular rooms.
Source: 02-flags.tex:338–364; 04-calculus.tex:46–62,110–127,746–784. -/
theorem firstVerticalComparison_of_derivativeTaylor (A : ControlledPacketTests F b R ι) :
    FirstVerticalOrdinaryComparison A := by
  obtain ⟨K, nonnegative, control⟩ := A.ordinary_derivative_taylor
  refine ⟨K, nonnegative, ?_⟩
  intro i sign band j u v inside
  obtain ⟨jets, comparison⟩ := control i sign band j u v inside
  exact ⟨jets 1 le_rfl (le_max_left _ _),
    by simpa only [show 1 + 1 - 1 = (1 : ℕ) by decide, pow_one]
      using comparison 1 1 (le_max_left _ _) le_rfl le_rfl⟩

#print axioms ordinaryRoomGrowth_nil_of_first_vertical
#print axioms rateGapOrdinaryGrowth_of_first_vertical
#print axioms firstVerticalComparison_of_derivativeTaylor

end Hilbert16.CleanRoom.JointGrowth
