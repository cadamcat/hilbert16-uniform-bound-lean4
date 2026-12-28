import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamSourceBounds
/-!
# Multiplication of a source with a controlled logarithmic loss

The product retains the original mechanism and cost while spending a fixed
fraction of its positive precision on the multiplier.
Source: 03-separation.tex:174–205,379–411,1065–1116; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem packetSource_retainedProduct {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (s : PacketSource E sign j H) (f : ℂ → ℂ) (lam : ℝ)
    (hl : 0 < lam) (hl1 : lam ≤ 1) (c : ℝ)
    (hf : ∀ z ∈ (T.geometry.room sign j).domain, H.Ready T.path z.re →
      s.value z ≠ 0 →
      logPlusNorm (f z) ≤ (1 - lam) * s.precision * s.cost z + c) :
    ∃ s' : PacketSource E sign j H,
      s'.mechanism = s.mechanism ∧ s'.value = (fun z => f z * s.value z) ∧
      s'.cost = s.cost ∧ s'.costLower = s.costLower ∧
      s'.precision = lam * s.precision ∧ s'.prefactor = s.prefactor * Real.exp c := by
  refine ⟨PacketSource.mk s.mechanism (fun z => f z * s.value z) ?_ s.cost s.costLower
    s.costLower_positive ?_ ?_ (s.prefactor * Real.exp c)
    (mul_pos s.prefactor_positive (Real.exp_pos c)) (lam * s.precision)
    (mul_pos hl s.precision_positive) ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro z hz
    exact s.support (fun h => hz (by simp [h]))
  · intro z hz hready hne
    exact s.cost_comparison z hz hready (fun h => hne (by simp [h]))
  · intro z hz hready hne
    exact s.cost_positive z hz hready (fun h => hne (by simp [h]))
  · intro z hz hready
    by_cases hv : s.value z = 0
    · simp only [hv, mul_zero, norm_zero]
      exact le_of_lt (mul_pos (mul_pos s.prefactor_positive (Real.exp_pos c))
        (Real.exp_pos _))
    · have hfnorm : ‖f z‖ ≤ Real.exp ((1 - lam) * s.precision * s.cost z + c) :=
        (norm_le_exp_logPlusNorm (f z)).trans (Real.exp_le_exp.mpr (hf z hz hready hv))
      rw [norm_mul]
      calc
        ‖f z‖ * ‖s.value z‖ ≤
            Real.exp ((1 - lam) * s.precision * s.cost z + c) *
              (s.prefactor * Real.exp (-s.precision * s.cost z)) :=
          mul_le_mul hfnorm (s.estimate z hz hready) (norm_nonneg _) (Real.exp_pos _).le
        _ = s.prefactor *
              Real.exp (((1 - lam) * s.precision * s.cost z + c) +
                (-s.precision * s.cost z)) := by
          rw [show Real.exp ((1 - lam) * s.precision * s.cost z + c) *
                (s.prefactor * Real.exp (-s.precision * s.cost z)) =
              s.prefactor * (Real.exp ((1 - lam) * s.precision * s.cost z + c) *
                Real.exp (-s.precision * s.cost z)) by ring,
            ← Real.exp_add]
        _ = (s.prefactor * Real.exp c) *
              Real.exp (-(lam * s.precision) * s.cost z) := by
          rw [show ((1 - lam) * s.precision * s.cost z + c) +
                (-s.precision * s.cost z) = -(lam * s.precision) * s.cost z + c by ring,
            Real.exp_add]
          ring


end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
