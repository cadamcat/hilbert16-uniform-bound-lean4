import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
/-! # The composite of two starts

The thickness reads two composite comparisons: the start of the active
block followed by an admitted chart, and the start of the physical prefix
followed by the replay with its stored width. A composite of two starts is
a start on the composed clock, and the local relations which the two
comparisons satisfy along their admitted regimes hold together along the
admitted regimes of the composite, when the second comparison compares
along its free room.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The composite of two starts is a start on the composed clock, and the
local relations of the two comparisons hold together along the admitted
regimes of the composite when the second one compares along its free room. -/
def ComposedStart (source : RootCertificate P A) : Prop :=
  ∀ {E D J : Endpoint source} (g : Retention E D) (q : Retention D J) (s t : ℕ → ℕ),
    g.Starts s → q.Starts t → q.MatchesAlongFree →
      (g.compose q).Starts (s ∘ t) ∧
      ∀ (test₁ : Space (D.n+D.k) → Prop) (test₂ : Space (J.n+J.k) → Prop),
        g.AlongFree test₁ → q.AlongFree test₂ →
          (g.compose q).AlongFree fun z => test₂ z ∧ test₁ (q.project z)

end Hilbert16.CleanRoom.Retention
