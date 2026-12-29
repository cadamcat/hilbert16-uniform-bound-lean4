import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Refinement
/-! # Leading normalization commutes with retesting a chart -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.FlagSequences

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}
  {i : Fin (E.d + 1)}

/-- The order of normalization is the first nonzero paired
exponent of the actual slot. Source: `05-elimination.tex:687–705`. -/
def Endpoint.firstExponent (Z : Endpoint source) (i : Fin (Z.d + 1))
    (h : ¬ (Z.slots i).core.tree.array.IsZero) : Retest.FlagExponent Z.m :=
  (first_paired_exponent (Z.slots i).core h).choose

def Endpoint.division (Z : Endpoint source) (i : Fin (Z.d + 1))
    (h : ¬ (Z.slots i).core.tree.array.IsZero) : PacketFormula (Z.d + 1) Z.n Z.m Z.k :=
  .mul (.base i) (.monomial (-exponentCoordinates Z.m (Z.firstExponent i h)))

namespace Retention

namespace arrays

end arrays

/-- The normalized expression uses the same exponents on the
retained nodes and has the same value wherever it is retested.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:687–705`. -/
def Leading (p : Retention E D) : Prop :=
  ∀ (i : Fin (E.d + 1)) (h : ¬ (E.slots i).core.tree.array.IsZero),
    ∃ h' : ¬ (D.slots (p.slot i)).core.tree.array.IsZero,
      D.firstExponent (p.slot i) h' = raiseExponent p.node (E.firstExponent i h) ∧
      D.division (p.slot i) h' = p.raise (E.division i h) ∧
      ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (D.anchors.point a),
        D.history.value (D.division (p.slot i) h') x =
          E.history.value (E.division i h) (p.project x)

end Retention
end Hilbert16.CleanRoom
