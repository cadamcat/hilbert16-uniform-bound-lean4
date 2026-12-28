import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
/-! # Retention of an original packet source

Source: 03-separation.tex:174–205; 04-calculus.tex:403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A source keeps both relative factors and the mechanism, cost and activity
of one original source, on its actual threshold and room. -/
def SourceFactorRetained {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    (B : DifferentiatedPacketBounds A E) {a : ι} {sign : Bool} {j : Fin m}
    {H : RateThreshold m} (s : PacketSource (E a) sign j H) (theta : ℝ) : Prop :=
  ∃ base : PacketSourceIndex B.toUniformPacketBounds,
    base.member = a ∧ base.sign = sign ∧ base.band = j ∧
    HEq s.mechanism base.term.mechanism ∧ s.cost = base.term.cost ∧
    theta * base.term.precision ≤ s.precision ∧
    theta * base.term.costLower ≤ s.costLower ∧
    ∀ z ∈ ((A.test a).geometry.room sign j).domain,
      H.Ready (A.test a).path z.re → s.value z ≠ 0 → z ∈ base.active

end Hilbert16.IndependentDerivatives
