import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Calculus.RetestAffineChoice
import Hilbert16.CleanRoom.Calculus.RetestSeries
/-! # Comparison through every pair of actual matched operations -/

noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Retention

open private Hilbert16.CleanRoom.Retention.narrow from Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing

/-- A local property along admitted retained free inputs of any regime. -/
def AlongFree {E D : Endpoint source} (g : Retention E D) (test : Space (D.n+D.k) → Prop) : Prop :=
  ∀ W : PacketRegimeWitness D.field.core, ∀ᶠ a in atTop, g.FreeAdmitted (W.point a) →
    ∀ᶠ x in 𝓝 (W.point a), test x

end Retention

end Hilbert16.CleanRoom
