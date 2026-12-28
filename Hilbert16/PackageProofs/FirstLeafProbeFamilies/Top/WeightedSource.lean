import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstSeamPins
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SeamValues
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SourceBand
/-!
# Bounded cutoff multiples of the original sources

Multiplication by a cutoff of norm at most one retains the original
mechanism, cost, precision and prefactor, and can only shrink support.
Source: 03-separation.tex:174–205,270–294.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
  {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}

/-- The same actual source multiplied by a bounded cutoff. -/
def probeWeightedSource (S : PacketSource E sign j H) (χ : ℂ → ℂ)
    (hχ : ∀ z, ‖χ z‖ ≤ 1) : PacketSource E sign j H where
  mechanism := S.mechanism
  value := fun z => χ z * S.value z
  support := fun z hz => S.support ((mul_ne_zero_iff.mp hz).2)
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := fun z hz hu hn =>
    S.cost_comparison z hz hu (mul_ne_zero_iff.mp hn).2
  cost_positive := fun z hz hu hn =>
    S.cost_positive z hz hu (mul_ne_zero_iff.mp hn).2
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := by
    intro z hz hu
    calc
      ‖χ z * S.value z‖ = ‖χ z‖ * ‖S.value z‖ := norm_mul _ _
      _ ≤ 1 * ‖S.value z‖ := mul_le_mul_of_nonneg_right (hχ z) (norm_nonneg _)
      _ ≤ S.prefactor * Real.exp (-S.precision * S.cost z) := by
        simpa only [one_mul] using S.estimate z hz hu

theorem probeWeightedSource_support (S : PacketSource E sign j H) (χ : ℂ → ℂ)
    (hχ : ∀ z, ‖χ z‖ ≤ 1) :
    Function.support (probeWeightedSource S χ hχ).value ⊆ Function.support S.value :=
  fun _ hz => (mul_ne_zero_iff.mp hz).2

/-- The actual first cutoff has norm at most one on the entire plane. -/
theorem probeFirstCutoff_norm_le {s : Bool} (B : BandRoom s) (w : ℝ → ℝ) (z : ℂ) :
    ‖probeFirstCutoff B w z‖ ≤ 1 := by
  obtain ⟨a, ha, heq⟩ := probeSeamValue_range s
    (fun u => B.good u + w u / 4) (fun u => w u / 2) z
  change ‖probeSeamValue s _ _ z‖ ≤ 1
  rw [← heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1]
  exact ha.2

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
