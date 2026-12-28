import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledSideCharge
import Hilbert16.CleanRoom.Calculus.ScheduledSideCost
import Hilbert16.CleanRoom.Calculus.ScheduledSideDomain
import Hilbert16.CleanRoom.Calculus.ScheduledSideGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledSideNumerics
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.RequestRooms.AngularRooms
/-! # The whole divisor is negligible on the good collar

The common angle parameters and the family bounds enter the
threshold. There is no change to the contours or to the delay.
Source: `02-flags.tex:305–322,581–634`, `03-separation.tex:379–433,799–899,1335–1374`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.InversePackets.DatumEstimates

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {p : Fin m} {M η : ℝ}

set_option maxHeartbeats 2100000 in
theorem sideThreshold (A : ControlledPacketTests F b R ι) (angular : A.InAngularRooms)
    (p : Fin m) (price : 0 ≤ M) (tol : 0 < η) :
    ∃ H, CommonFar A H ∧ ∀ i s z, z ∈ ((A.test i).geometry.room s p).collar →
      H.Ready (A.test i).path z.re → ∀ a S, SideGeometry (A.test i) p a S → a < z.re →
        let T := A.test i
        M * (sideCharge p T.geometry.sideWeight S z).re +
          M * (Real.exp 1 * Real.exp (T.path.referenceLog p z.re / 9)) ≤ η * T.path.joinCost p z.re := by
  obtain ⟨params, _, rooms⟩ := angular
  let D := A.commonBound
  have pos : 0 < D := A.commonBound_positive
  let C := D * |params.epsilon p|
  let N := ((Finset.univ.filter (p < ·)).card : ℝ)
  let K := M * (35 + 4 * |params.side| * N) + 1
  have k0 : 0 < K := by unfold K N; positivity
  let δ := η / K
  have d0 : 0 < δ := div_pos tol k0
  obtain ⟨t, small⟩ := sideGaugeSmall pos (by unfold C; positivity : 0 ≤ C) d0 A.polylogBound
  obtain ⟨H, common, time⟩ := controlledFamily_lateFloors A t d0
  refine ⟨H, common, ?_⟩
  intro i s z hz ready a S sc late T
  have start := T.geometry.commonStart_lt_of_mem_room hz.1
  obtain ⟨error, high, _⟩ := time i z.re (T.geometry.path_start.trans_lt start) ready
  have accurate : T.geometry.error.value z.re ≤ δ :=
    (A.geometry_error_bound i _ (T.cut_le_re_of_mem_room hz.1)).trans error
  let f := T.path.referenceLog p z.re
  let V := T.path.joinCost p z.re
  have r0 := T.geometry.rates_positive s p z.re hz.1.1
  have v0 : 0 ≤ V := div_nonneg (Real.exp_pos _).le r0.le
  have one : 1 ≤ f := (T.geometry.reference_positive s p p z.re hz.1.1).le
  have log : 1 ≤ 1 + Real.log f := by linarith [Real.log_nonneg one]
  have speed : T.path.rate p z.re ≤ D * f * (1 + Real.log f) ^ A.polylogBound :=
    (T.geometry.real_rate_bounds s p p z.re hz.1.1).2.trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (A.geometry_bound i) (zero_le_one.trans one))
        (pow_le_pow_right₀ log (A.polylog_bound i)) (pow_nonneg (zero_le_one.trans log) _)
        (mul_nonneg pos.le (zero_le_one.trans one)))
  obtain ⟨unit, left, gauge⟩ := small f _ (high p).1 r0 speed
  obtain ⟨own, others⟩ := sc.cost late hz accurate unit
  have mul : T.geometry.constant * T.geometry.epsilon p ≤ C :=
    mul_le_mul (A.geometry_bound i) (((rooms i).1 p).le.trans (le_abs_self _))
      (T.geometry.epsilon_positive p).le pos.le
  have mem : z ∈ closure (sideCut T p a) := subset_closure ⟨(collarSide (T := T) hz).2, late⟩
  have paid := gauge (S p z) (by linarith [sc.large z mem p le_rfl])
    (own.trans (add_le_add (mul_le_mul_of_nonneg_right mul v0) le_rfl)) (sc.height z mem)
  have weight := T.geometry.sideWeight_positive
  have le : T.geometry.sideWeight ≤ |params.side| := ((rooms i).2.1).le.trans (le_abs_self _)
  have sum := (mul_le_mul_of_nonneg_left others (by positivity : 0 ≤ 2 * T.geometry.sideWeight)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by norm_num : (0 : ℝ) ≤ 2))
      (show 0 ≤ N * (2 * (δ * V)) by unfold N; positivity))
  rw [sideCharge_re]
  have final : K * (δ * V) = η * V := by unfold δ; field_simp
  change 1 ≤ δ * V at unit
  change Real.exp 1 * Real.exp (f / 9) ≤ δ * V at left
  change (S p z / Complex.log (S p z)).re ≤ 2 * (δ * V) at paid
  change _ ≤ 2 * |params.side| * (N * (2 * (δ * V))) at sum
  change M * _ + M * (Real.exp 1 * Real.exp (f / 9)) ≤ η * V
  unfold K at final
  linarith only [mul_le_mul_of_nonneg_left sum price, mul_le_mul_of_nonneg_left left price,
    mul_le_mul_of_nonneg_left paid price, mul_le_mul_of_nonneg_left unit price, final, unit]

#print axioms sideThreshold

end Hilbert16.CleanRoom.Route
