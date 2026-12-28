import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TerminalPieceSourcesClock
import Hilbert16.PackageProofs.TerminalIsolation.SourceRoomRestriction
import Hilbert16.PackageProofs.TerminalIsolation.SupportedSourceProducts
/-! # The originals of coupled piece sources

Multiplication and restriction preserve the original mechanism and
cost. The precision of the supported product is half the original
precision, even when the bounds of the family use a smaller rate.
Source: 03-separation.tex:174–205,379–411,1065–1116.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint
open Hilbert16.PackageProofs.TerminalIsolation
  (exists_supported_half_source_product packetSource_restrictTo
    packetSource_restrictTo_value_of_mem packetSource_restrictTo_value_of_not_mem)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}

/-- The selected product inherits its rate, baseline and support directly
from its original source. -/
theorem exists_supported_half_source_product_on_with_origin
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {H₀ H : RateThreshold m} (s : PacketSource E sign j H₀)
    (ready : ∀ u, H.Ready T.path u → H₀.Ready T.path u) (D : Set ℂ)
    (f : ℂ → ℂ) (p₀ K₀ C₂ : ℝ) (p₀pos : 0 < p₀)
    (precision : p₀ ≤ s.precision) (prefactor : s.prefactor ≤ K₀) (lower : p₀ ≤ s.costLower)
    (loss : ∀ z ∈ D, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
      s.value z ≠ 0 → logPlusNorm (f z) ≤ (p₀ / 2) * s.cost z + C₂) :
    ∃ s' : PacketSource E sign j H,
      s'.mechanism = s.mechanism ∧
      (∀ z ∈ D, z ∈ (T.geometry.room sign j).domain → s'.value z = f z * s.value z) ∧
      Function.support s'.value ⊆ (T.geometry.room sign j).domain ∧
      (p₀ / 2 ≤ s'.precision ∧ s'.prefactor ≤ K₀ * Real.exp C₂ ∧ p₀ / 2 ≤ s'.costLower) ∧
      s'.cost = s.cost ∧ s'.precision = (1 / 2 : ℝ) * s.precision ∧ s'.costLower = s.costLower ∧
      ∀ z, s'.value z ≠ 0 → z ∈ D ∧ s.value z ≠ 0 := by
  classical
  obtain ⟨s', hmech, hvalue, hcost, hlower, hprecision, _, hsupp, hprec', hpref', hlow'⟩ :=
    exists_supported_half_source_product (packetSource_restrictTo D s) ready f p₀ K₀ C₂ p₀pos
      precision prefactor lower (fun z hz hr hn => by
        by_cases hD : z ∈ D
        · rw [packetSource_restrictTo_value_of_mem s hD] at hn
          exact loss z hD hz hr hn
        · exact absurd (packetSource_restrictTo_value_of_not_mem s hD) hn)
  refine ⟨s', hmech, ?_, hsupp, ⟨hprec', hpref', hlow'⟩, hcost, hprecision, hlower, ?_⟩
  · intro z hz hroom
    rw [hvalue]
    simp only [hroom, if_true, packetSource_restrictTo_value_of_mem s hz]
  · intro z active
    have hroom := hsupp active
    simp only [hvalue, hroom, if_true] at active
    have nonzero := (mul_ne_zero_iff.mp active).2
    by_cases hz : z ∈ D
    · rw [packetSource_restrictTo_value_of_mem s hz] at nonzero
      exact ⟨hz, nonzero⟩
    · exact (nonzero (packetSource_restrictTo_value_of_not_mem s hz)).elim

#print axioms exists_supported_half_source_product_on_with_origin

end Hilbert16.CleanRoom
