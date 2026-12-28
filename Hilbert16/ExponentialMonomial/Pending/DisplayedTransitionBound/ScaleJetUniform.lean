import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.WeightedFactorUniform
import Hilbert16.ExponentialMonomial.ScaleJets
import Hilbert16.ExponentialMonomial.ScaleModulus
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.CurrentScaleValueAtInput
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Uniform small fringe losses for scales in retained rooms -/

noncomputable section

open Classical
open scoped BigOperators

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Q : PacketRequest m n k b} {ι : Type}

/-- Uniform background jets turn the scale jet polynomials into any prescribed
positive loss in the owning phase, also for a later room on the same fringe. -/
theorem currentRoom_scale_fringe_subJetBound
    (A : ControlledPacketTests F b Q ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (η : ℝ) (hη : 0 < η) :
    ∃ (H : RateThreshold m) (D : ℝ), 1 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (idx : ι) (sign : Bool) (j : Fin m)
        (word : List (ComplexDerivativeSlot (n + k))), word ∈ Q.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room sign j).fringe,
        B.threshold.Ready (A.test idx).path z.re → H.Ready (A.test idx).path z.re →
        ∀ (band : Fin m), j ≤ band → z ∈ ((A.test idx).geometry.room sign band).belowSide →
        ∀ (s : CurrentRoom C sign band), s.lift = (E idx).lift sign band →
          (A.test idx).input z ∈ s.domain →
        ∀ l : Fin m, band ≤ l →
        SubJetBound (s.scaleValue l) ((A.test idx).input z) word
          (D * Real.exp (η * (((A.test idx).geometry.determination sign j).scale j z).re)) := by
  obtain ⟨Kb, hKb⟩ := B.background_jets
  let B0 := max 1 Kb
  have hB0 : 1 ≤ B0 := le_max_left _ _
  let κ := 1 + ∑ w ∈ Q.derivatives, scaleJetConst F w.length
  have hκ0 : 0 ≤ ∑ w ∈ Q.derivatives, scaleJetConst F w.length :=
    Finset.sum_nonneg fun w _ => zero_le_one.trans (one_le_scaleJetConst F w.length)
  have hκ : 1 ≤ κ := by dsimp [κ]; linarith
  have hκw : ∀ w ∈ Q.derivatives, scaleJetConst F w.length ≤ κ := by
    intro w hw
    have hle := Finset.single_le_sum
      (fun v (_ : v ∈ Q.derivatives) => zero_le_one.trans (one_le_scaleJetConst F v.length)) hw
    dsimp [κ]
    linarith
  let r := Q.derivatives.sup List.length
  let q := 2 * (r + 1)
  let P := q ^ m
  let D := (κ * B0 * Real.exp 1) ^ P
  have hbase : 1 ≤ κ * B0 * Real.exp 1 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hκ hB0) (Real.one_le_exp (by norm_num))
  have hD : 1 ≤ D := one_le_pow₀ hbase
  let T := 5040 * A.commonBound * (P : ℝ) / η
  let H : RateThreshold m := ⟨(scaleModulusThreshold A).comparisons ++
    (List.finRange m).map fun j => (RateExpression.logarithm j, T)⟩
  refine ⟨H, D, hD, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact scaleModulusThreshold_expressions A e he
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
      obtain ⟨v, hv, heq⟩ := A.logarithm_comparisons j
      exact ⟨v, hv, heq.symm⟩
  · intro idx sign j word hw z hz hb hr band hjband hzband s hs hxs l hl
    have hrs : (scaleModulusThreshold A).Ready (A.test idx).path z.re :=
      fun e he => hr e (List.mem_append_left _ he)
    let f := (A.test idx).path.referenceLog j z.re
    let u := (((A.test idx).geometry.determination sign j).scale j z).re
    have hf : 0 ≤ f := zero_le_one.trans
      ((A.test idx).geometry.reference_positive sign j j z.re hz.1.1).le
    have hlog : T ≤ f := hr (.logarithm j, T)
      (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩))
    have hpay : 5040 * A.commonBound * (P : ℝ) ≤ η * f := by
      simpa only [mul_comm f η] using (div_le_iff₀ hη).mp hlog
    have hloss := belowSide_reference_loss_le (A.test idx).geometry
      (BandRoom.fringe_subset_belowSide _ hz) (A.geometry_bound idx) hη.le hpay
    have hbg : ∀ a, band ≤ a → SubJetBound
        ((C.background sign band a).value (s.background a)) ((A.test idx).input z) word B0 := by
      intro a _ v hv
      let rep : RepresentativeAt (C.background sign band a)
          (((E idx).background sign band a).lift) ((A.test idx).input z) :=
        ⟨s.background a, ((s.mem_domain _).mp hxs).2 a,
          (s.background_lift a).trans (hs.trans ((E idx).background_lift sign band a).symm)⟩
      rw [← evaluation_jet_at_representative ((E idx).background sign band a) hzband.1 rep v]
      exact (hKb idx sign band a v (Q.derivatives_sublist word hw v hv) z hzband hb).trans
        (le_max_right _ _)
    have hval : ∀ a, band ≤ a → ‖s.scaleValue a ((A.test idx).input z)‖ ≤ Real.exp (f + 1) := by
      intro a ha
      rw [CurrentRoom.scaleValue_at_input (E idx) s hs hzband.1 hxs a]
      exact (scaleModulus_norm_le A idx ha hzband.1 ((A.test idx).cut_le_re_of_mem_room hzband.1) hrs).trans
        (Real.exp_le_exp.mpr (by
          have hgap := scaleModulusThreshold_gap A idx hrs hjband
          dsimp [f]
          linarith))
    have hjet := currentRoom_scale_subJetBound s hxs word hB0
      (Real.one_le_exp (by linarith : 0 ≤ f + 1)) band hbg hval l hl
    have hexp : (2 * (word.length + 1)) ^ (m - l.val) ≤ P := by
      calc
        _ ≤ q ^ (m - l.val) := by
          dsimp [q]
          gcongr
          exact Finset.le_sup hw
        _ ≤ q ^ m := Nat.pow_le_pow_right (by dsimp [q]; omega) (Nat.sub_le _ _)
    refine hjet.mono ?_
    have hΛ : 1 ≤ scaleJetConst F word.length * B0 * Real.exp (f + 1) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_scaleJetConst F word.length) hB0)
        (Real.one_le_exp (by linarith))
    calc
      _ ≤ (scaleJetConst F word.length * B0 * Real.exp (f + 1)) ^ P :=
        pow_le_pow_right₀ hΛ hexp
      _ ≤ (κ * B0 * Real.exp (f + 1)) ^ P := by
        gcongr
        exact hκw word hw
      _ = D * Real.exp ((P : ℝ) * f) := by
        dsimp [D]
        rw [Real.exp_add, mul_comm (Real.exp f) (Real.exp 1)]
        rw [← mul_assoc, mul_pow, ← Real.exp_nat_mul]
      _ ≤ D * Real.exp (η * u) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hloss) (zero_le_one.trans hD)

end Hilbert16.ExponentialMonomial
