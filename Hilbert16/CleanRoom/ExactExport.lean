import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformDatumLaw
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.ZeroDimensional
/-! # The exact chart obtained by simultaneous elimination -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The final scalar, map, and anchor sequence are taken from the
same reached history. Source: `05-elimination.tex:623–626,1098–1125`. -/
def Endpoint.exactChart (source : RootCertificate P A) (E : Endpoint source.prepared)
    (through : E.history.Through) (dim : E.n ≤ n) (zero : E.field.core.tree.array.IsZero) :
    ExactZeroChart P A where
  Tag := E.Tag
  scaleCount := E.m
  freeCount := E.k
  ordinaryCount := E.n
  signature := E.F
  point := E.b
  field := E.field
  positive := E.history.positive 0
  chart := E.mapToRoot source through
  ordinary_le := dim
  zero_data := zero

theorem Endpoint.exactChart_field (source : RootCertificate P A) (E : Endpoint source.prepared)
    (through : E.history.Through) (dim : E.n ≤ n) (zero : E.field.core.tree.array.IsZero) :
    (E.exactChart source through dim zero).field = E.slots 0 := rfl

theorem exact_of_recursion (source : RootCertificate P A) (pos : P.Positive)
    (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (zero : ∀ a, P.value (A.point a) = 0)
    (assertion : Packages.EliminationRecursion source) : Nonempty (ExactZeroChart P A) := by
  apply Reached.elim (exact_at_root source pos record zero assertion)
  intro E hE
  exact ⟨E.exactChart source hE.1 hE.2.1 hE.2.2⟩

/-- The initial chart already suffices when its formal array
vanishes, or when there are no ordinary coordinates and the
leading coefficient is therefore constant.
Source: `05-elimination.tex:687–708`. -/
theorem exact_immediate (source : RootCertificate P A) (pos : P.Positive)
    (zero : ∀ a, P.value (A.point a) = 0)
    (immediate : P.core.tree.array.IsZero ∨ n = 0) : Nonempty (ExactZeroChart P A) := by
  have vanished : P.core.tree.array.IsZero := by
    rcases immediate with h | dim
    · exact h
    · exact zero_data_no_ordinary P source.1.uniform.law A dim zero
  exact ⟨{ Tag := T, scaleCount := m, freeCount := k, ordinaryCount := n, signature := F, point := b,
           field := P, positive := pos, chart := AnchoredPacketMap.identity P A, ordinary_le := le_rfl,
           zero_data := vanished }⟩

#print axioms exact_immediate
#print axioms Endpoint.exactChart_field
#print axioms exact_of_recursion

end Hilbert16.CleanRoom
