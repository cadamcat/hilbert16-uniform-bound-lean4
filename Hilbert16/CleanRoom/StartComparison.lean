import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.EliminationCharts.PacketPerturbationRegimes
/-!
# The comparison of the first charts after a front run

A retest may begin with cofinal selections and product cuts of the
retested inputs. The first charts are compared after this front run, on
the room it leaves: locally along every regime whose retained free inputs
lie in the old free room, together with one erasure identifying the real
marks wherever a point of that room projects into the old room. The source
compares at the anchored inputs, in ordinary neighbourhoods which may be
shrunk and on domains which may be narrowed, so no comparison on the whole
domain of an uncut first chart is asked. An uncut primitive match of the
first charts is this comparison after an empty front run.
Source: `03-separation.tex:91–93`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:233–239,254–262`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D : Endpoint source}

/-- On the real domain the scales of a field are its real scale function. -/
theorem RealPacketField.scale_eq_real {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (x : Space (n + k))
    (hx : x ∈ P.core.realDomain) : P.scale x = P.core.realScaleFunction x := by
  funext i
  rw [RealPacketField.scale, dif_pos hx, P.core.realScale_identity x hx i]

namespace Retention

/-- Only the free inputs of the retained chart need be admitted in
advance; the ordinary inputs approach its base along a regime. -/
def FreeAdmitted (g : Retention E D) (x : Space (D.n+D.k)) : Prop :=
  E.field.freeInput (g.project x) ∈ E.field.core.freeDomain

/-- Comparison near each sufficiently late point of any regime, provided
the retained free inputs belong to the old free room. -/
def MatchesAlongFree (g : Retention E D) : Prop :=
  ∀ W : PacketRegimeWitness D.field.core, ∀ᶠ a in atTop,
    g.FreeAdmitted (W.point a) →
      ∀ᶠ x in 𝓝 (W.point a), x ∈ D.field.core.realDomain ∧
        g.project x ∈ E.field.core.realDomain ∧ D.input x = E.input (g.project x) ∧ g.matchesAt x

end Retention

/-- The instructions allowed in front of the compared first charts:
cofinal selections and product cuts of the retested inputs. -/
def Instruction.Front : Instruction → Prop
  | .select | .narrow .. => True
  | _ => False

/-- `Q` is reached from the first chart of `I` by a front run of
selections, product cuts and point corrections. -/
def Endpoint.FrontOf (Q I : Endpoint source) : Prop :=
  Q.Earlier I ∧ ∀ i ∈ Q.instructions, i.Front ∨ i = .adjust

namespace Retention

/-- The first charts agree locally along every regime whose retained free
inputs lie in the old free room, and one erasure identifies their real
marks at every point of the later room which projects into the old room. -/
def FrontMatch (g : Retention E D) : Prop :=
  g.MatchesAlongFree ∧ ∃ erase : Fin (E.m+1) → D.Tag → E.Tag,
    ∀ x ∈ D.field.core.realDomain, g.project x ∈ E.field.core.realDomain →
      erase 0 (D.field.core.realLift x) = E.field.core.realLift (g.project x)

/-- The first chart of the start is compared, with the same insertion,
with the chart which a front run of selections and product cuts reaches
from the first chart of the retest. -/
def FirstCompared {X I : Endpoint source} (p : Retention X I) : Prop :=
  ∃ (Q : Endpoint source) (g : Retention X.first Q),
    Q.FrontOf I ∧ g.FrontMatch ∧ p.sameInsertion g

end Retention

end Hilbert16.CleanRoom
