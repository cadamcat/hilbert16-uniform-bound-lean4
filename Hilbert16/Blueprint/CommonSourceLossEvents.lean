import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Common numerical loss cuts for fixed source responses

One numerical threshold serves every response of an already selected
recipe. Each response retains its own sources and normalization functions.
-/

namespace Hilbert16.Blueprint

/-- A numerical loss tail common to all fixed responses of one recipe.
The comparison expressions belong to the original controlled family.
On its ready paths the same threshold readies each response and its fixed
baseline bounds. Source: 04-calculus.tex:795–813,1006–1030,1080–1087. -/
def CommonSourceLossEvent {Tag : Type} {m n d k : ℕ} {F : FlagSignature m k}
    {b : Space n} {c : Space d} {R : PacketRequest m n k b}
    {ι : Type} (A : ControlledPacketTests F b R ι)
    {σ : Type} {C : PacketCore Tag F d c} {O : σ → PacketRequest m d k c}
    (T : ∀ a, ControlledPacketTests F c (O a) ι)
    (E : ∀ a i, PacketEvaluation C ((T a).test i))
    (B : ∀ a, SourceControlledPacketBounds (T a) (E a)) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → EventuallyInFamilyThreshold A (fun K H =>
    0 ≤ K ∧ ∀ a,
      (∀ i u, H.Ready (A.test i).path u →
        H.Ready ((T a).test i).path u ∧
          (B a).threshold.Ready ((T a).test i).path u) ∧
      NumericalSourceLossBounds (T a) (E a) (B a).toUniformPacketBounds
        (B a).fixedSourceLossData epsilon K H)

end Hilbert16.Blueprint
