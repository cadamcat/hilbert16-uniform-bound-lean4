import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
/-!
# Old packet estimates with their selected finite truncations

Finite coefficient lists precede the controlled family. The numerical
response uses those same lists for raw and background transitions.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- An actual old source estimate selection, retaining the truncations
already fixed by its old packet plans. This is old input data, before
any implicit root or new packet is constructed.
Source: 04-calculus.tex:34–42,101–127,141–158,245–277,1080–1105. -/
structure PlannedPacketEstimates (D : PacketData C) where
  response : ∀ (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (D.plan R).working ι),
    A.Covers (D.plan R).comparisons →
    ∀ E : ∀ i, PacketFlagEvaluation C (A.test i), FlagPacketResponse A E
  transition : ∀ R ι A h E t ht,
    ((response R ι A h E).bounds.transition t ht).truncation = (D.plan R).truncation t ht
  /-- The response uses the chosen truncation for the same background transition.
  See 04-calculus.tex:141–158 and 04-calculus.tex:288–304. -/
  background : ∀ R ι A h E l sign j t ht matchAt,
    ((response R ι A h E).bounds.background_transition l sign j t ht matchAt).truncation =
      (D.plan R).backgroundTruncation l sign j t ht matchAt

end Hilbert16.Blueprint
