import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateGapScaling
import Hilbert16.ExponentialMonomial.Pending.FringeDeterminationBudget
import Hilbert16.ExponentialMonomial.Pending.FringeScaleLowerBound
import Hilbert16.ExponentialMonomial.Pending.RateGapBudgetSmall
import Hilbert16.ExponentialMonomial.ScaleModulus
/-! # Exponential decay of the actual adjacent scale differences -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

/-- Apply the descending small-budget estimate at half the original decay
rate. Its omitted half remains as a common exponential factor by scaling. -/
theorem fringe_determination_scales_exp_decay
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {Q : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b Q ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : UniformPacketBounds A E) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (idx : ι) (sign : Bool) (j : Fin m) (hnext : j.val + 1 < m) (z : ℂ),
        z ∈ ((A.test idx).geometry.room sign j).fringe →
        B.threshold.Ready (A.test idx).path z.re → H.Ready (A.test idx).path z.re →
        ∀ l : Fin m, j < l →
          ‖((A.test idx).geometry.determination sign j).scale l z -
            ((A.test idx).geometry.determination sign ⟨j.val + 1, hnext⟩).scale l z‖ ≤
          Real.exp (-(B.fringePrecision / 2) *
            (((A.test idx).geometry.determination sign j).scale j z).re) := by
  classical
  obtain ⟨T, -, hsmall⟩ := rateGapBudget_uniform_small F B.constant
    (B.fringePrecision / 2) A.commonBound B.constant_positive.le
    (by have := B.fringePrecision_positive; positivity) A.commonBound_positive
  let H : RateThreshold m := ⟨(scaleModulusThreshold A).comparisons ++
    (List.finRange m).map fun j => (RateExpression.logarithm j, T)⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact scaleModulusThreshold_expressions A e he
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
      obtain ⟨v, hv, heq⟩ := A.logarithm_comparisons j
      exact ⟨v, hv, heq.symm⟩
  · intro idx sign j hnext z hz hb hr l hjl
    have hrs : (scaleModulusThreshold A).Ready (A.test idx).path z.re :=
      fun e he => hr e (List.mem_append_left _ he)
    have hT : T ≤ (A.test idx).path.referenceLog j z.re := hr (.logarithm j, T)
      (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩))
    let next : Fin m := ⟨j.val + 1, hnext⟩
    let u := (((A.test idx).geometry.determination sign j).scale j z).re
    let δ := Real.exp (-(B.fringePrecision / 2) * u)
    let M := B.constant * δ
    let N := fun q : Fin m => ‖((A.test idx).geometry.determination sign next).scale q z‖
    have hu : 0 ≤ u := by
      exact ((A.test idx).geometry.scale_re_positive le_rfl hz.1).le
    have hδ : 0 ≤ δ := Real.exp_nonneg _
    have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := B.fringePrecision_positive
      dsimp [u]
      nlinarith)
    have hM : 0 ≤ M := mul_nonneg B.constant_positive.le hδ
    have hzN := (A.test idx).geometry.fringe_overlap sign j hnext hz
    have hjN : j ≤ next := by rw [Fin.le_def]; dsimp [next]; omega
    have hNl : next ≤ l := by rw [Fin.le_def]; exact hjl
    have hnorm : ∀ q : Fin m, next ≤ q → 0 ≤ N q ∧
        N q ≤ Real.exp ((A.test idx).path.referenceLog j z.re + 1) := by
      intro q hq
      refine ⟨norm_nonneg _, ?_⟩
      exact (scaleModulus_norm_le A idx hq hzN ((A.test idx).cut_le_re_of_mem_room hzN) hrs).trans (Real.exp_le_exp.mpr (by
        have hgap := scaleModulusThreshold_gap A idx hrs hjN
        linarith))
    have hbudget : rateGapBudget F M N l ≤ 1 :=
      hsmall _ hT u (fringe_scale_lower_bound (A.test idx).geometry hz (A.geometry_bound idx))
        next N hnorm l hNl
    have hscale := rateGapBudget_mul_le F hM hδ hδ1 N (fun q => norm_nonneg _) l
    have heq : B.constant * Real.exp (-B.fringePrecision * u) = δ * M := by
      dsimp [M, δ]
      calc
        _ = B.constant * Real.exp (-(B.fringePrecision / 2) * u +
            -(B.fringePrecision / 2) * u) := by congr 2 <;> ring
        _ = _ := by rw [Real.exp_add]; ring
    calc
      _ ≤ rateGapBudget F (B.constant * Real.exp (-B.fringePrecision * u)) N l :=
        fringe_determination_scale_gap_budget_le B idx sign j hnext hz hb l
      _ = rateGapBudget F (δ * M) N l := by rw [heq]
      _ ≤ δ * rateGapBudget F M N l := hscale
      _ ≤ δ := (mul_le_mul_of_nonneg_left hbudget hδ).trans_eq (mul_one δ)

end Hilbert16.ExponentialMonomial
