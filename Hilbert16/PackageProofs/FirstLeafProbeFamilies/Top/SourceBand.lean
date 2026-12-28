import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Supported sources restricted to their original band

Restricting an actual source to its owning band retains its mechanism,
cost and quantitative metadata. Its values on that band are unchanged.
Source: 03-separation.tex:174–205,270–294.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
  {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}

/-- The same actual source, extended by zero off its original band. -/
def probeSourceOnBand (S : PacketSource E sign j H) : PacketSource E sign j H := by
  classical
  let value : ℂ → ℂ := fun z => if z ∈ (T.geometry.room sign j).domain then S.value z else 0
  exact {
    mechanism := S.mechanism
    value := value
    support := by
      intro z hn
      change value z ≠ 0 at hn
      by_cases hz : z ∈ (T.geometry.room sign j).domain
      · apply S.support
        simpa only [Function.mem_support, value, ite_eq_left hz] using hn
      · simp [value, hz] at hn
    cost := S.cost
    costLower := S.costLower
    costLower_positive := S.costLower_positive
    cost_comparison := by
      intro z hz hu hn
      exact S.cost_comparison z hz hu (by simpa only [value, if_pos hz] using hn)
    cost_positive := by
      intro z hz hu hn
      exact S.cost_positive z hz hu (by simpa only [value, if_pos hz] using hn)
    prefactor := S.prefactor
    prefactor_positive := S.prefactor_positive
    precision := S.precision
    precision_positive := S.precision_positive
    estimate := by
      intro z hz hu
      simpa only [value, if_pos hz] using S.estimate z hz hu }

/-- Restriction adds the original band to the actual support condition. -/
theorem probeSourceOnBand_support (S : PacketSource E sign j H) :
    Function.support (probeSourceOnBand S).value ⊆ (T.geometry.room sign j).domain := by
  classical
  intro z hn
  by_contra hz
  simp [probeSourceOnBand, hz] at hn

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
