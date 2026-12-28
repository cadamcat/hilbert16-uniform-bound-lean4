import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
/-!
# Segments of the finite calculation

A segment starts on the active chart, possibly retested with passive
additions. Its list expands to precisely the remaining instructions of
the completed history. Its physical map and records are evaluations of
the suffix maps. New free residuals and bounded residuals are distinguished
from the exogenous variables by their positions.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination


variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

def sourceBlock {a e : ℕ} (x : Space (a + e)) : Space a := fun i => x (Fin.castAdd e i)

def unknownBlock {a e : ℕ} (x : Space (a + e)) : Space e := fun i => x (Fin.natAdd a i)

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

/-- The initial prefix keeps the original finite calculation, with only
its optional first cofinal selection. Source: `05-elimination.tex:233–239,254–262,598–605`. -/
def Retention.LiteralStart {X I : Endpoint source} (p : Retention X I) (s : ℕ → ℕ) : Prop :=
  (∃ _ : X = I, HEq p (Retention.identity X) ∧ s = id) ∨
    (p.chronological s ∧ p.Formulas ∧ p.Leading ∧
      ∃ (g : Retention X.first I.first) (u : ℕ → ℕ),
        g.Primitive u ∧ p.sameInsertion g)

theorem Retention.LiteralStart.starts {X I : Endpoint source} {p : Retention X I} {s : ℕ → ℕ}
    (h : p.LiteralStart s) : p.Starts s := by
  rcases h with unchanged | ⟨steps, formulas, leading, primitive⟩
  · exact Or.inl unchanged
  · exact Or.inr ⟨steps.general, formulas, leading,
      Retention.firstCompared_of_primitive primitive⟩

theorem Retention.LiteralStart.count {X I : Endpoint source} {p : Retention X I} {s : ℕ → ℕ}
    (h : p.LiteralStart s) : X.d = I.d := by
  rcases h with ⟨rfl, _, _⟩ | ⟨steps, _, _, _⟩
  · rfl
  · exact steps.count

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

theorem retained_changes : I.Retained E (C.changes.flatMap Change.instructions) := by
  have h := E.retained_suffixes I C.earlier
  rw [← C.expands, List.drop_left] at h
  exact h

theorem read_retained {i : Fin (I.n + I.k)} {j : Fin (E.n + E.k)}
    (keep : Change.preserves C.changes (InputPlace.ofIndex i) (InputPlace.ofIndex j))
    (x : Space (E.n + E.k)) : C.atStart x i = x j := by
  obtain ⟨_, _, through⟩ := C.retained_changes
  have read := (through _ _ keep.instructions (InputPlace.valid_index i)).2 x
  rw [InputPlace.read_index, InputPlace.read_index] at read
  exact read

#print axioms read_retained

def input (x : Space (E.n + E.k)) : Space (X.n + X.k) :=
  C.retention.project (C.atStart x)

def index (a : ℕ) : ℕ := C.clock (I.indexAt E C.earlier a)

def oldFree (j : Fin X.k) : Fin E.k := Fin.cast C.sameFree (C.retention.free j)
def oldNode (i : Fin X.m) : Fin E.m := Fin.cast C.sameFlag (C.retention.node i)

/-- The distinguished name is first read through the initial retest,
then through the actual append-preserving suffix. -/
def outputSlot (C : Segment X I E) (j : Fin (X.d + 1)) (_h : X.d ≤ E.d) : Fin (E.d + 1) :=
  Fin.castLE (Nat.succ_le_succ C.earlier.d_le) (C.retention.slot j)

/-- The selected sequence hits the earlier chart on the nose. All
inputs, old free coordinates, current scales and old slot values are
read through the same map. Source: `05-elimination.tex:35–48,383–400,
618–649`. -/
structure Hits (C : Segment X I E) : Prop where
  slots : X.d ≤ E.d
  analytic : AnalyticOnNhd ℝ C.input E.field.core.realDomain
  inside : MapsTo C.input E.field.core.realDomain X.field.core.realDomain
  current : ∀ x ∈ E.field.core.realDomain, ∀ i,
    E.field.scale x (C.oldNode i) = X.field.scale (C.input x) i
  explicit : ∀ x ∈ E.field.core.realDomain, ∀ j,
    X.field.freeInput (C.input x) j = E.field.freeInput x (C.oldFree j)
  values : ∀ i x, x ∈ E.field.core.realDomain →
    (E.slots (C.outputSlot i slots)).value x = (X.slots i).value (C.input x)
  strict : StrictMono C.index
  exact_hit : ∀ a, C.input (E.anchors.point a) = X.anchors.point (C.index a)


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

theorem boundedOutput_coordinate (i : Fin (I.n + I.k)) (j : Fin E.n)
    (read : ∀ x ∈ E.field.core.realDomain, C.atStart x i = x (Fin.castAdd E.k j)) :
    C.boundedOutput i :=
  ⟨.ordinary j,trivial,.inl ⟨j,rfl⟩,read⟩

theorem boundedOutput_slot (i : Fin (I.n + I.k)) (j : Fin (E.d + 1))
    (read : ∀ x ∈ E.field.core.realDomain, C.atStart x i = (E.slots j).value x) :
    C.boundedOutput i :=
  ⟨.base j,trivial,.inr ⟨rfl,E.history.positive j⟩,read⟩

#print axioms boundedOutput_coordinate
#print axioms boundedOutput_slot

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

/-- Retention at every change gives the exact coordinate reading
throughout the room of the completed chart. -/
theorem unchanged (x : Space (E.n + E.k)) (_hx : x ∈ E.field.core.realDomain) (i : Fin e) :
    C.atStart x (L.exogenous i) = x (L.perm (Fin.castAdd X.k (Fin.natAdd X.n i))) :=
  C.read_retained (L.passive i) x

#print axioms unchanged

/-- Substitute the specified independent coordinates into the chart.
The old free inputs are taken at their retained values. -/
def assemble (a : ℕ) (z : Space (X.n + e)) : Space (E.n + E.k) :=
  fun i => Fin.append z (X.field.freeInput (X.anchors.point (C.index a))) (L.perm.symm i)

def anchor (a : ℕ) : Space (X.n + e) :=
  fun i => E.anchors.point a (L.perm (Fin.castAdd X.k i))

def domain (a : ℕ) : Set (Space (X.n + e)) := L.assemble a ⁻¹' E.field.core.realDomain

def physical (a : ℕ) (z : Space (X.n + e)) : Space X.n :=
  X.field.ordinaryInput (C.input (L.assemble a z))

/-- The square problem uses the physical output and the unchanged
exogenous inputs. Source: `05-elimination.tex:84–98,334–381`. -/
def square (a : ℕ) (z : Space (X.n + e)) : Space (X.n + e) :=
  Fin.append (L.physical a z) (unknownBlock z)

def record (x : Space (E.n + E.k)) : Space r :=
  fun j => C.atStart x (L.records j)

def output (a : ℕ) (z : Space (X.n + e)) : Space r := L.record (L.assemble a z)

def activeOrdinary : ℕ :=
  (Finset.univ.filter fun i : Fin X.n => (L.perm (Fin.castAdd X.k (Fin.castAdd e i))).val < E.n).card

theorem active_le : L.activeOrdinary ≤ X.n := by
  simpa only [activeOrdinary, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin X.n))
      (fun i => (L.perm (Fin.castAdd X.k (Fin.castAdd e i))).val < E.n)

/-- The assembled point is the very hit of the construction. -/
theorem assemble_anchor (h : C.Hits) (a : ℕ) :
    L.assemble a (L.anchor a) = E.anchors.point a := by
  funext i
  obtain ⟨i,rfl⟩ := L.perm.surjective i
  simp only [assemble, Equiv.symm_apply_apply]
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.append_left]
    rfl
  · intro j
    rw [Fin.append_right, ← h.exact_hit, h.explicit _ (E.anchors.admissible a), L.old]
    rfl

end Layout

#print axioms Layout.assemble_anchor

end Hilbert16.CleanRoom
