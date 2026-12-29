import Hilbert16.CleanRoom.Admissibility
/-!
# Realization of a deferred numerical floor

A realization specifies a saturated extension, its reference inputs
and the current monomial. The numerical comparison uses a reference
unit. On that same chart every regular unit of positive limiting
value with moderate divisors can multiply the monomial before the tolerances are chosen.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I V : Endpoint source}

/-- Bounded additions are written first and centered at their
ordinary limits. The last slots remain available for solving the
old regular equations. Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:35–48,84–98,593–605`. -/
structure FloorPlan (I : Endpoint source) where
  extension : FlagSaturation (packetOrdinaryFlag I.field.core I.anchors)
  free : Fin I.k ↪o Fin extension.freeCount
  preserves : ∀ i, extension.oldNode (I.F.freeNode i) = extension.signature.freeNode (free i)
  ordinary : extension.OrdinaryAddedBackgrounds
  retained : ∀ i, (extension.retainedOrdinary i).val = (extension.ordinaryCount - I.n) + i.val
  centered : ∀ j, j ∉ range extension.retainedOrdinary → extension.flag.ordinaryLimit j = 0
  exponent : Space extension.scaleCount
  strict : 0 < exponentOfCoordinates extension.scaleCount exponent
  remainder : Option (ℝ × Space extension.ordinaryCount)

namespace FloorPlan

variable (R : FloorPlan I)

/-- Reference width for the numerical test. The additional bounded
coordinate in the promotion of a numerical floor, when needed,
is part of this extension. The continuation below also tests all
other regular units with moderate divisors. Source: `05-elimination.tex:593–605,836–845`. -/
def width : Width (I.d + 1) R.extension.ordinaryCount R.extension.scaleCount
    R.extension.freeCount :=
  ⟨R.exponent, R.strict, match R.remainder with
    | none => .const 1
    | some (c,v) => .logUnit c v⟩

/-- The numerical realization has no named scalar operands. It therefore
has the same formula on a retest with additional named scalars. -/
def widthAt (d : ℕ) : Width (d+1) R.extension.ordinaryCount R.extension.scaleCount
    R.extension.freeCount :=
  ⟨R.exponent,R.strict,match R.remainder with
    | none => .const 1
    | some (c,v) => .logUnit c v⟩

@[simp] theorem widthAt_self : R.widthAt I.d=R.width := rfl

end FloorPlan
end Hilbert16.CleanRoom
