import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.StartComparison
/-!
# Segments of the finite calculation

A segment starts on the active chart, possibly retested with passive
additions. Its list expands to precisely the remaining instructions of
the completed history. Its physical map and records are evaluations of
the suffix maps. New free residuals and bounded residuals are distinguished
from the exogenous variables by their positions.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The retention between a stage and itself. -/
def Retention.identity (X : Endpoint source) : Retention X X where
  node := (OrderIso.refl _).toOrderEmbedding
  free := (OrderIso.refl _).toOrderEmbedding
  ordinary := Function.Embedding.refl _
  slot := (OrderIso.refl _).toOrderEmbedding
  zero := rfl
  base _ := rfl
  original _ := rfl
  oldFree _ := rfl
  freeNode _ := rfl
  dependent _ h := h
  coefficients _ _ _ := rfl
  unused _ _ j hj := (hj ⟨j,rfl⟩).elim

/-- An unchanged start or the same construction retested in order. The
retest may begin with cofinal selections and product cuts of its inputs;
the first charts are compared after them, on the room they leave.
Source: `03-separation.tex:91–93`, `04-calculus.tex:1121–1125`,
`05-elimination.tex:233–239,254–262,598–605`. -/
def Retention.Starts {X I : Endpoint source} (p : Retention X I) (s : ℕ → ℕ) : Prop :=
  (∃ _ : X = I, HEq p (Retention.identity X) ∧ s = id) ∨
    (p.Chronological s ∧ p.Formulas ∧ p.Leading ∧ p.FirstCompared)

/-- A list on an active chart. Both the retested initial prefix and the
final stage are actual endpoints of the construction. The clock of
the retest indexes the old anchors. Source: `05-elimination.tex:35–58,
254–269,653–673`. -/
structure Segment (X I E : Endpoint source) where
  retention : Retention X I
  clock : ℕ → ℕ
  initial : retention.Starts clock
  earlier : I.Earlier E
  sameFlag : I.m = E.m
  sameFree : I.k = E.k
  changes : List (Change I.m I.k)
  expands : I.instructions ++ changes.flatMap Change.instructions = E.instructions

namespace Segment

variable {X I E : Endpoint source} (C : Segment X I E)

def atStart : Space (E.n + E.k) → Space (I.n + I.k) := I.inputAt E C.earlier

def index (a : ℕ) : ℕ := C.clock (I.indexAt E C.earlier a)

def oldFree (j : Fin X.k) : Fin E.k := Fin.cast C.sameFree (C.retention.free j)

/-- A bounded record is read directly from the independent ordinary
coordinates or from a positive expression on this chart. A name in
the stored list is unnecessary. The value in both cases is the
actual output of the prefix map.
Source: `05-elimination.tex:84–98,108–118,413–418,935–937`. -/
def boundedOutput (i : Fin (I.n + I.k)) : Prop :=
  ∃ f : PacketFormula (E.d + 1) E.n E.m E.k,
    Stage.wellFormed E.slots E.anchors f ∧
    ((∃ j, f = .ordinary j) ∨ ∃ ok : (E.history.packet f).isSome,
      ((E.history.packet f).get ok).Positive) ∧
    ∀ x ∈ E.field.core.realDomain, C.atStart x i = E.history.value f x

end Segment

/-- The variable coordinates at fixed original free inputs. The first
block is active, the second is exogenous, and the final block is the
original independent free block. All records are additional slots of
the augmented start, outside the two original blocks.
Source: `05-elimination.tex:84–98,334–352,935–937`. -/
structure Layout {X I E : Endpoint source} (C : Segment X I E) (e r : ℕ) where
  perm : Fin ((X.n + e) + X.k) ≃ Fin (E.n + E.k)
  old : ∀ j, perm (Fin.natAdd (X.n + e) j) = Fin.natAdd E.n (C.oldFree j)
  records : Fin r ↪ Fin (I.n + I.k)
  exogenous : Fin e ↪ Fin (I.n + I.k)
  added : ∀ l, l ∈ range records ∨ l ∈ range exogenous ↔ l ∉ range C.retention.position
  disjoint : Disjoint (range records) (range exogenous)
  /-- An exogenous input is never replaced along the change list.
  Its retained position is the one used by the independent layout.
  Source: `05-elimination.tex:84–98,233–245`. -/
  passive : ∀ i, Change.preserves C.changes (InputPlace.ofIndex (exogenous i))
    (InputPlace.ofIndex (perm (Fin.castAdd X.k (Fin.natAdd X.n i))))
  free_records : ∀ i j, records i = Fin.natAdd I.n j →
    ∀ x ∈ E.field.core.realDomain, C.atStart x (records i) =
      E.field.freeInput x (Fin.cast C.sameFree j)
  bounded_records : ∀ i j, records i = Fin.castAdd I.k j →
    C.boundedOutput (records i)

namespace Layout

variable {X I E : Endpoint source} {C : Segment X I E} {e r : ℕ} (L : Layout C e r)

def anchor (a : ℕ) : Space (X.n + e) :=
  fun i => E.anchors.point a (L.perm (Fin.castAdd X.k i))

end Layout

end Hilbert16.CleanRoom
