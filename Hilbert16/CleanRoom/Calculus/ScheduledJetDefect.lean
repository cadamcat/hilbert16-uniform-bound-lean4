import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.OwningSymbols.Pending.SourceLossCut
import Hilbert16.Separation.RateDefects
/-! # The defect of a jet on one band

At a cutoff the loss estimate controls each retained scale directly.
At a join the same scale is a later factor, and the cost comparison
converts the join allowance to the cost of the source. Thus a fixed
power of any retained scale can multiply the actual path defect.
Source: `03-separation.tex:174–205,379–415`,
`04-calculus.tex:407–489,513–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

private theorem realLog_le_loss {P : FreePath F} (D : BandDetermination P) (l : Fin m) (z : ℂ) :
    (D.logarithm l z).re ≤ |(D.scale l z).re| + logPlusNorm (D.scale l z) := by
  refine le_add_of_nonneg_of_le (abs_nonneg _) ?_
  unfold logPlusNorm BandDetermination.scale
  rw [Complex.norm_exp]
  exact (Real.log_exp _).symm.le.trans (Real.log_le_log (Real.exp_pos _) (le_max_right _ _))

theorem sourceLogPrice (B : DifferentiatedPacketBounds A E)
    {ε K D : ℝ} {H : RateThreshold m} (D0 : 0 ≤ D)
    (cut : D * ε ≤ B.sourcePrecision) (join : D * ε ≤ B.sourcePrecision * B.sourcePrecision)
    (loss : NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData ε K H)
    (s : PacketSourceIndex B.toUniformPacketBounds) {z : ℂ} (active : z ∈ s.active)
    (ready : H.Ready (A.test s.member).path z.re) (l : Fin m) (later : s.band ≤ l) :
    D * (((A.test s.member).geometry.determination s.sign s.band).logarithm l z).re ≤
      s.term.precision * s.term.cost z + D * K := by
  have room := PacketSourceIndex.mem_room_of_mem_active active
  have base := PacketSourceIndex.ready_of_mem_active active
  have cost := (s.term.cost_positive z room base active.2).le
  have price : B.sourcePrecision ≤ s.term.precision := B.source_precision _ _ _ _ _ _ _ _ _
  have floor : B.sourcePrecision ≤ s.term.costLower := B.source_cost_lower _ _ _ _ _ _ _ _ _
  refine (mul_le_mul_of_nonneg_left (realLog_le_loss _ _ _) D0).trans ?_
  cases kind : s.term.mechanism with
  | cutoff =>
    have bound := loss.cutoff_scale_loss s (by rw [kind]; rfl) s.sign s.band l later z active ready room
    exact (mul_le_mul_of_nonneg_left bound D0).trans (by
      rw [mul_add, ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right (cut.trans price) cost) le_rfl)
  | join p before =>
    have bound := (loss.join_factor_loss s p (by rw [kind]; rfl) z active ready).2.2.2
      s.sign s.band l before later room
    have comp := s.term.cost_comparison z room base active.2
    rw [kind] at comp
    change s.term.costLower * (A.test s.member).path.joinCost p z.re ≤ s.term.cost z at comp
    have start := (A.test s.member).geometry.commonStart_lt_of_mem_room room
    have nonneg : 0 ≤ (A.test s.member).path.joinCost p z.re :=
      div_nonneg (Real.exp_pos _).le ((A.test s.member).geometry.rates_positive s.sign p z.re
        (by rwa [(A.test s.member).geometry.common_start])).le
    have cap := join.trans (mul_le_mul price floor B.sourcePrecision_positive.le s.term.precision_positive.le)
    refine (mul_le_mul_of_nonneg_left bound D0).trans ?_
    rw [mul_add, ← mul_assoc]
    refine add_le_add ((mul_le_mul_of_nonneg_right cap nonneg).trans ?_) le_rfl
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left comp s.term.precision_positive.le

set_option maxHeartbeats 2200000 in
theorem jetDefectEstimate (B : DifferentiatedPacketBounds A E) (rates : CommonFar A A.threshold)
    {D : ℝ} (D0 : 0 ≤ D) :
    ∃ (H : RateThreshold m) (M : ℝ), CommonFar A H ∧ 0 < M ∧
      (∀ i u, H.Ready (A.test i).path u → B.threshold.Ready (A.test i).path u) ∧
      ∀ i sign j a, RequestedSourceObject R sign j a → ∀ w ∈ R.derivatives,
      ∀ l, j ≤ l → ∀ z ∈ (A.test i).sourceRegion B.threshold sign j a,
        H.Ready (A.test i).path z.re →
        Real.exp (D * (((A.test i).geometry.determination sign j).logarithm l z).re) *
          ‖pathDefect ((a.evaluation (E i)).jet w) z‖ ≤ M := by
  let c := B.sourcePrecision
  have c0 : 0 < c := B.sourcePrecision_positive
  let ε := min c (c * c) / (D + 1)
  have ε0 : 0 < ε := by unfold ε; positivity
  have paid : D * ε ≤ min c (c * c) := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ε0.le).trans ?_
    exact (mul_div_cancel₀ _ (show D + 1 ≠ 0 by positivity)).le
  obtain ⟨K, H, _, names, base, loss⟩ := sourceLossCut_exists B ε ε0
  let P := B.constant * Real.exp (D * K)
  have P0 : 0 < P := mul_pos B.constant_positive (Real.exp_pos _)
  refine ⟨H, (B.sourceCount + 1 : ℝ) * P, ?_, by positivity,
    fun _ _ h e he => h e (base e he), ?_⟩
  · intro e he
    obtain ⟨t, ht, eq⟩ := names e he
    rw [eq]
    exact rates t ht
  intro i sign j a ha w hw l later z region ready
  let S := B.sources i sign j a ha w hw .path
  let x := (((A.test i).geometry.determination sign j).logarithm l z).re
  have point (q : Fin S.count) : Real.exp (D * x) * ‖(S.source q).value z‖ ≤ P := by
    let s : PacketSourceIndex B.toUniformPacketBounds := ⟨i, sign, j, a, ha, w, hw, .path, q⟩
    change Real.exp (D * x) * ‖s.term.value z‖ ≤ P
    by_cases zero : s.term.value z = 0
    · simpa only [zero, norm_zero, mul_zero] using P0.le
    have active : z ∈ s.active := ⟨region, zero⟩
    have price : D * x ≤ s.term.precision * s.term.cost z + D * K :=
      sourceLogPrice B D0 (paid.trans (min_le_left _ _)) (paid.trans (min_le_right _ _)) loss s active ready l later
    have estimate := s.term.estimate z (PacketSourceIndex.mem_room_of_mem_active active)
      (PacketSourceIndex.ready_of_mem_active active)
    refine (mul_le_mul_of_nonneg_left estimate (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul (B.source_prefactor i sign j a ha w hw .path q)
      (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le B.constant_positive.le
  change Real.exp (D * x) * ‖liftedDefect (a.evaluation (E i)) w .path z‖ ≤ _
  rw [S.exact_sum z region]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun q _ => point q)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have count : S.count ≤ B.sourceCount := B.source_count i sign j a ha w hw .path
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr count).trans (le_add_of_nonneg_right zero_le_one)) P0.le

#print axioms sourceLogPrice
#print axioms jetDefectEstimate

end Hilbert16.CleanRoom.Route
