import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OrdinaryTaylorFromVerticalRemainder
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.VerticalFreeJets
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawAppendFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendMonomial
import Hilbert16.CleanRoom.Tools.JointLawCutoffCoverage
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawOperationFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
import Hilbert16.CleanRoom.Tools.JointLawOperationResponse
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.FlagPaths.TaylorPoly
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
/-! # Value Taylor control on the tested angular rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.InversePackets.DatumEstimates

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Once the finite plan pays the real jets through its Taylor order, the
actual differentiated comparison integrates to the full value comparison
across every lateral band, including at Taylor order zero.
Source: 02-flags.tex:338–364,581–630; 03-separation.tex:115–147;
04-calculus.tex:46–57,110–127,746–784. -/
theorem ordinaryTaylorAt_of_derivativeTaylor (A : ControlledPacketTests F b R ι) {M : ℕ}
    (order : M ≤ R.jetOrder) (taylor : M ≤ R.taylorOrder) : Nonempty (OrdinaryTaylorControl A M) := by
  by_cases zero : M = 0
  · obtain ⟨K, nonnegative, control⟩ := firstVerticalComparison_of_derivativeTaylor A
    refine ordinaryTaylorAt_of_vertical_remainder A order (K * A.commonBound ^ 2 + K) (by positivity) ?_
    intro i sign band j u v inside
    obtain ⟨slope, error⟩ := control i sign band j u v inside
    let ref := fun w => ((A.test i).ordinary.real_reference w j : ℂ)
    let val := fun y : ℝ => (A.test i).ordinary.value ((u : ℂ) + Complex.I * y) j
    have affine : realJet 1 (realTaylor 1 ref u) v = Complex.I * realJet 1 ref u := by
      norm_num [realJet_realTaylor, Finset.sum_range_succ]
    have constant : realTaylor 0 ref u = fun _ => ref u := by
      funext y
      simp [realTaylor_eq, realJet]
    change ‖realJet 1 val v - realJet 1 (realTaylor 1 ref u) v‖ ≤ K * |v| at error
    rw [affine] at error
    have linear : ‖Complex.I * realJet 1 ref u‖ ≤ K := by
      simpa only [norm_mul, Complex.norm_I, one_mul] using slope
    have height := controlledFamily_height_square A A.commonBound le_rfl i sign band
      ((u : ℂ) + Complex.I * v) inside
    have height' : |v| ≤ A.commonBound ^ 2 := by
      simpa [Complex.add_im, Complex.mul_im] using height
    change ‖deriv val v - deriv (realTaylor M ref u) v‖ ≤ _
    rw [zero, constant, deriv_const', sub_zero, pow_zero, mul_one]
    calc
      ‖deriv val v‖ = ‖realJet 1 val v‖ := rfl
      _ ≤ ‖realJet 1 val v - Complex.I * realJet 1 ref u‖ + ‖Complex.I * realJet 1 ref u‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ K * A.commonBound ^ 2 + K :=
        add_le_add (error.trans (mul_le_mul_of_nonneg_left height' nonnegative)) linear
  · obtain ⟨K, nonnegative, control⟩ := A.ordinary_derivative_taylor
    refine ordinaryTaylorAt_of_vertical_remainder A order K nonnegative ?_
    intro i sign band j u v inside
    obtain ⟨_, comparison⟩ := control i sign band j u v inside
    have positive : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr zero
    simpa only [realJet, Function.iterate_one, Nat.add_sub_cancel] using
      comparison M 1 (taylor.trans (le_max_right _ _)) le_rfl positive

#print axioms ordinaryTaylorAt_of_derivativeTaylor
end Hilbert16.CleanRoom.JointGrowth
