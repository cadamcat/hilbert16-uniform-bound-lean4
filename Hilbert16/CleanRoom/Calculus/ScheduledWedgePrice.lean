import Hilbert16.CleanRoom.Calculus.ScheduledJetGap
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledJetPrice
import Hilbert16.CleanRoom.Calculus.PositiveInsideGap
/-! # Growth in the first good-contour domain

At the first band there is no entering exceptional term. Above a
numerical threshold one power of the real part of the owning scale
in the logarithmic estimate absorbs the free weight. The estimates
hold simultaneously for both halves of the domain.
Source: `03-separation.tex:149–172,435–481`,
`04-calculus.tex:34–77,540–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates
open private comparisonPrice from Hilbert16.CleanRoom.Calculus.ScheduledJetPrice

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {j node : Fin m} {w : List (ComplexDerivativeSlot (n + k))}

theorem JetWeight.factorBelow (W : JetWeight F node) (A : ControlledPacketTests F b R ι)
    (retained : j ≤ node) :
    ∃ H, CommonFar A H ∧ ∀ i s z, z ∈ ((A.test i).geometry.room s j).domain →
      H.Ready (A.test i).path z.re →
      BandClock (A.test i) z.re 0 ∧ 1 ≤ (((A.test i).geometry.determination s j).scale j z).re ∧
        ‖W.factor (A.test i).path z‖ ≤ Real.exp (1 * (((A.test i).geometry.determination s j).scale j z).re) := by
  obtain ⟨H, named, time⟩ := bandClockThreshold A 0
  obtain ⟨p, pay⟩ := exists_log_absorb A.bufferBound (Real.exp |W.power|) W.power one_pos one_pos
  obtain ⟨q, scale⟩ := exists_level_scale_ge (m := m) (F := F) (b := b) A.bufferBound 1
  let L := rateGapLevelThreshold m (max p q)
  refine ⟨⟨H.comparisons ++ L.comparisons⟩, named.append (rateGapLevelThreshold_commonFar A _), ?_⟩
  intro i s z domain ready
  obtain ⟨rh, rl⟩ := (RateThreshold.ready_append H L).mp ready
  let T := A.test i
  have clock := time i _ (T.geometry.commonStart_lt_of_mem_room domain) rh
  refine ⟨clock, scale _ (le_max_right _ _) T (A.buffer_bound i) s j z domain rl, ?_⟩
  let x := T.path.referenceLog j z.re
  let y := T.path.referenceLog node z.re
  let Z := ((T.geometry.determination s j).scale j z).re
  have x0 : 0 ≤ x := zero_le_one.trans (T.geometry.reference_positive s j j z.re domain.1).le
  have y0 : 0 ≤ y := zero_le_one.trans (T.geometry.reference_positive s j node z.re domain.1).le
  have buffer : Real.exp x / (1 + x) ^ A.bufferBound ≤ Z := by
    refine le_trans ?_ (T.geometry.retained_buffer s j j z le_rfl domain)
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos (by linarith : 0 < 1 + x) _)
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + x) (A.buffer_bound i))
  have large : p ≤ x := (le_max_left _ _).trans (rateGapLevelThreshold_log_ge rl j)
  have bound := pay x y Z large (clock.ordered retained) y0 buffer
  rw [neg_mul, one_mul, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
    one_mul, mul_comm] at bound
  rw [one_mul]
  exact (W.compare T.geometry s j z retained domain clock.accurate.le).1.trans bound

end Hilbert16.CleanRoom.Route
