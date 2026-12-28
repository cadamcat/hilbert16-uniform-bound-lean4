import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledLocalJets
import Hilbert16.CleanRoom.Calculus.ScheduledSlabInput
/-! # The vertical bounds for a weighted jet

On the left use the actual safe column of the selected response.
On the right use the full growth estimate at a time when the
owning scale dominates the fixed exceptional constant of this path.
Source: `03-separation.tex:149–172,435–499`,
`04-calculus.tex:561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {s : Bool} {j node : Fin m} {i : ι} {z : ℂ} {start : ℝ}
  {w : List (ComplexDerivativeSlot (n + k))}

private theorem comparisonPrice {g a b : ℂ} {P X K M : ℝ} (pos : 0 < K) (nonneg : 0 ≤ M) (large : 1 ≤ X)
    (weight : ‖g‖ ≤ Real.exp (P * X)) (raw : logPlusNorm a ≤ K * X) (term : ‖b‖ ≤ M) :
    ‖g * (a - b)‖ ≤ Real.exp ((P + (K + M)) * X) := by
  have bound : ‖a‖ ≤ Real.exp (K * X) := by
    refine (le_max_right 1 _).trans ?_
    exact (Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖a‖))).mp raw
  have X0 := zero_le_one.trans large
  have hK := Real.one_le_exp (mul_nonneg pos.le X0)
  have pay : 1 + M ≤ Real.exp (M * X) := by
    linarith [Real.add_one_le_exp (M * X), le_mul_of_one_le_right nonneg large]
  rw [norm_mul, add_mul, Real.exp_add, add_mul, Real.exp_add]
  refine mul_le_mul weight ?_ (norm_nonneg _) (Real.exp_pos _).le
  exact (norm_sub_le _ _).trans (by
    linarith [mul_le_mul_of_nonneg_left pay (Real.exp_pos (K * X)).le,
      le_mul_of_one_le_right nonneg hK])

theorem JetWeight.vertical (W : JetWeight F node) (B : DifferentiatedPacketBounds A E)
    (retained : j ≤ node) (hw : w ∈ R.derivatives)
    (label : (s, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ R.labels)
    (hz : z ∈ ((A.test i).geometry.room s j).belowSide)
    (time : BandClock (A.test i) z.re start) (ready : B.threshold.Ready (A.test i).path z.re)
    (endPoint : SafeColumn (E i) B.threshold B.constant z.re ∨
      (A.test i).path.enteringExceptional j ≤ (A.test i).path.scale j z.re)
    {M : ℝ} (nonneg : 0 ≤ M) (term : ‖terminalJet C (A.test i) w z‖ ≤ M) :
    ‖W.error (E i) s j w z‖ ≤ Real.exp
      ((4 * |W.power| + (B.constant * (Real.exp 1 + 1) + M)) * (A.test i).path.scale j z.re) := by
  let T := A.test i
  let L := ((T.geometry.determination s j).logarithm j z).re
  let X := T.path.scale j z.re
  have ref : 1 < T.path.referenceLog j z.re := T.geometry.reference_positive s j j z.re hz.1.1
  have one : 1 ≤ X := Real.one_le_exp (zero_le_one.trans ref.le)
  have upper : L ≤ T.path.referenceLog j z.re + 1 := by
    have le := (abs_le.mp (time.log_le hz.1 le_rfl)).2
    exact sub_le_iff_le_add'.mp le
  have factor : ‖W.factor T.path z‖ ≤ Real.exp (4 * |W.power| * X) := by
    refine (W.factor_le time hz.1 retained).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have rate : L ≤ X := upper.trans (Real.add_one_le_exp _)
    change 2 * |W.power| + |W.power| * L ≤ _
    nlinarith [abs_nonneg W.power, mul_le_mul_of_nonneg_left rate (abs_nonneg W.power),
      le_mul_of_one_le_right (abs_nonneg W.power) one]
  have scale : ((T.geometry.determination s j).scale j z).re ≤ Real.exp 1 * X := by
    refine (Complex.re_le_norm _).trans ?_
    unfold X FreePath.scale
    rw [BandDetermination.scale, Complex.norm_exp, mul_comm, ← Real.exp_add]
    exact Real.exp_le_exp.mpr upper
  have demand : T.MainDemandAt R s ⟨j.castSucc, 0⟩ z := Or.inl ⟨j, 0, rfl, label, hz⟩
  have window : T.InWindow B.threshold z.re := ⟨T.cut_le_re_of_mem_room hz.1, ready⟩
  apply comparisonPrice (mul_pos B.constant_positive (by positivity)) nonneg one factor _ term
  rcases endPoint with safe | paid
  · refine (safe.growth s j 0 w hw z hz rfl window demand).trans ?_
    rw [mul_assoc, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (scale.trans (le_add_of_nonneg_right (zero_le_one.trans one))) B.constant_positive.le
  · refine (B.raw_growth i s j 0 w hw z ⟨⟨hz, window⟩, demand⟩).trans ?_
    rw [← mul_add, mul_assoc, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add scale paid) B.constant_positive.le

#print axioms JetWeight.vertical

end Hilbert16.CleanRoom.Route
