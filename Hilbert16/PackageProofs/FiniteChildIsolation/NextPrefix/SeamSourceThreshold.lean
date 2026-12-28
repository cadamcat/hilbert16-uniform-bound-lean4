import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Thresholds
/-!
# A family comparison threshold for the seam loss

The smallest reference logarithm is the exponential of the real path
parameter. A single allowed comparison makes the common vanishing loss
smaller than half the fixed join precision on every ready path point.
Source: 03-separation.tex:91–112,270–294,379–411.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem exists_seam_loss_threshold {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (L : VanishingModulus) {β : ℝ} (hβ : 0 < β) :
    ∃ H₀ : RateThreshold m, familyGate A H₀ ∧
      ∀ H : RateThreshold m, ThresholdAbove A H H₀ → ∀ i u,
        (A.test i).path.start < u → H.Ready (A.test i).path u → L.value u ≤ β / 2 := by
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    have hm : 0 < m := by
      have hlast := (A.test i₀).path.smallest_last
      omega
    let last : Fin m := ⟨m - 1, by omega⟩
    have hlast : ∀ i, (A.test i).path.smallestNode = last := by
      intro i
      apply Fin.ext
      have h := (A.test i).path.smallest_last
      dsimp [last]
      omega
    obtain ⟨e, he, heq⟩ := A.logarithm_comparisons last
    have hsmall : ∀ᶠ u : ℝ in atTop, L.value u < β / 2 :=
      L.tends_zero.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨U, hU⟩ := Filter.eventually_atTop.1 hsmall
    let H₀ : RateThreshold m := ⟨[(.logarithm last, Real.exp U)]⟩
    have hgate : familyGate A H₀ := by
      intro e' he'
      change e' ∈ [(.logarithm last, Real.exp U)] at he'
      rcases List.mem_singleton.mp he' with he'
      subst e'
      exact ⟨e, he, heq.symm⟩
    refine ⟨H₀, hgate, ?_⟩
    intro H hAbove i u hpath hready
    have hclockReady : H₀.Ready (A.test i).path u := hAbove i u hready
    have hclock : Real.exp U ≤ (A.test i).path.referenceLog last u := by
      have h := hclockReady (.logarithm last, Real.exp U) (by simp [H₀])
      simpa [RateExpression.eval] using h
    have hlog : (A.test i).path.referenceLog last u = Real.exp u := by
      rw [← hlast i]
      exact (A.test i).path.smallest_log u hpath
    rw [hlog] at hclock
    exact (hU u (Real.exp_le_exp.mp hclock)).le
  · refine ⟨⟨[]⟩, ?_, ?_⟩
    · intro e he
      simp at he
    · intro H hAbove i
      exact (hι ⟨i⟩).elim

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
