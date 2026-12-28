import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Widths1
noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
open Set Hilbert16.Blueprint Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- A larger reference power only shrinks the reciprocal width bound. -/
theorem one_div_reference_antitone {j : Fin m} {u : ℝ} {W₀ W₁ : ℕ}
    (hbase : (1 : ℝ) ≤ 1 + P.referenceLog j u) (hrate : 0 < P.rate j u)
    (hle : W₀ ≤ W₁) {bound : ℝ}
    (hlow : 1 / ((1 + P.referenceLog j u) ^ W₀ * P.rate j u) ≤ bound) :
    1 / ((1 + P.referenceLog j u) ^ W₁ * P.rate j u) ≤ bound := by
  have hpow : (1 + P.referenceLog j u) ^ W₀ ≤ (1 + P.referenceLog j u) ^ W₁ :=
    pow_le_pow_right₀ hbase hle
  have hden : (1 + P.referenceLog j u) ^ W₀ * P.rate j u ≤
      (1 + P.referenceLog j u) ^ W₁ * P.rate j u :=
    mul_le_mul_of_nonneg_right hpow hrate.le
  have hpos₀ : 0 < (1 + P.referenceLog j u) ^ W₀ * P.rate j u :=
    mul_pos (pow_pos (by linarith) W₀) hrate
  have hpos₁ : 0 < (1 + P.referenceLog j u) ^ W₁ * P.rate j u :=
    mul_pos (pow_pos (by linarith) W₁) hrate
  exact ((one_div_le_one_div hpos₁ hpos₀).mpr hden).trans hlow

variable {Tag : Type} {n : ℕ} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}

/-- A higher numerical threshold, using only the family's comparison
expressions, is ready only after this member's common start. -/
theorem exists_member_room_ready_threshold {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) (base : RateThreshold m)
    (hbase : ∀ e ∈ base.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ u, H.Ready (A.test i).path u → base.Ready (A.test i).path u) ∧
      (∀ u, (A.test i).path.start < u → H.Ready (A.test i).path u →
        ∀ sign j, ((A.test i).geometry.room sign j).start < u) := by
  let P := (A.test i).path
  let G := (A.test i).geometry
  let j0 := P.smallestNode
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (((P.referenceLog_smooth j0).continuous.continuousOn) :
      ContinuousOn (P.referenceLog j0) (Icc P.start G.commonStart))
  let level := M + 1
  let H := raiseComparisonThreshold base A.threshold level
  refine ⟨H, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hbase e he
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      exact ⟨t, ht, rfl⟩
  · intro u hu
    exact raiseComparisonThreshold_ready_base hu
  · intro u hstart hready sign j
    rw [G.common_start]
    by_contra hle
    have huI : u ∈ Icc P.start G.commonStart := ⟨hstart.le, le_of_not_gt hle⟩
    have hlogle : P.referenceLog j0 u ≤ M := hM (mem_image_of_mem _ huI)
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons j0
    have hlevel := raiseComparisonThreshold_level hready he
    rw [hexpr] at hlevel
    change level ≤ P.referenceLog j0 u at hlevel
    linarith


end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
