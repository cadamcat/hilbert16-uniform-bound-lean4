import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.RetainedOrder
/-!
# Retesting the chart before a new ordinary substitution

Start with the refined primitive determinations, and retain every
operation in order. Added bounded residuals can be centered at their
limits and placed before the old ordinary coordinates.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts Hilbert16.FlagSequences

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The starting point of the chronological list. -/
def Endpoint.first (E : Endpoint source) : Endpoint source :=
  match E.path with
  | [] => E
  | p :: _ => p.before

namespace Retention

variable {E D : Endpoint source} (p : Retention E D)

/-- Every fixed old expression re-evaluates on the new chart. Its
ordinary derivatives have the same germs there because the equality
is local on independent inputs. Source: `04-calculus.tex:1121–1135`. -/
def Formulas : Prop :=
  ∀ f, Stage.wellFormed E.slots E.anchors f →
    Stage.wellFormed D.slots D.anchors (p.raise f) ∧
    ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (D.anchors.point a),
      D.history.value (p.raise f) x = E.history.value f (p.project x)

end Retention

end Hilbert16.CleanRoom
