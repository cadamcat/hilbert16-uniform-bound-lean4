import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.ClosedStartCore
/-! # Two clauses of the block of a coarse family

A start may correct its anchors in front, before its first operation outside a
front run of selections, product cuts and point corrections; such a correction
may move the inputs which the start adds. The corrections after that operation
are asked to keep them, or, read along the clock of a family, to hold them at
their values at every earlier stage after which every correction is late. And
the start ends with a restriction whenever its
chart does: a step maps a restriction only to a restriction.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:84–98,233–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- An operation outside every front run: neither a selection, a product cut
nor a point correction. -/
def Instruction.Late (i : Instruction) : Prop := ¬ i.Front ∧ i ≠ .adjust

/-- A correction which follows an operation outside every front run. -/
def Endpoint.LateAt (D : Endpoint source) (c : ℕ) : Prop :=
  ∃ c' < c, ∃ i, D.instructions[c']? = some i ∧ i.Late

/-- Every correction of the new chart after its front run keeps the inputs
which the retest adds. -/
def Retention.LateCorrectionsKeep {E D : Endpoint source} (p : Retention E D) : Prop :=
  ∀ c, D.instructions[c]? = some .adjust → D.LateAt c → ∀ a,
    (D.atStep c).KeepsInputsAt (D.atStep (c+1)) (D.n - E.n) p.freshFree a

/-- Along the indices `σ` of the later chart, its anchors hold the first `e`
ordinary inputs and the free inputs at `fresh` at their values at the earlier
stage, for all large indices. -/
def Endpoint.AddedAlong (D E : Endpoint source) (h : D.Earlier E) (e : ℕ) (fresh : Set ℕ) (σ : ℕ → ℕ) :
    Prop :=
  ∀ᶠ a in atTop,
    (∀ (l : Fin D.n) (l' : Fin E.n), l'.val = l.val → l.val < e →
      E.anchors.point (σ a) (Fin.castAdd E.k l') = D.anchors.point (D.indexAt E h (σ a)) (Fin.castAdd D.k l)) ∧
    ∀ (j : Fin D.k) (j' : Fin E.k), j'.val = j.val → j.val ∈ fresh →
      E.anchors.point (σ a) (Fin.natAdd E.n j') = D.anchors.point (D.indexAt E h (σ a)) (Fin.natAdd D.n j)

/-- Along the clock, the anchors of the new chart hold the inputs which the
retest adds at their values at every earlier stage after which every correction
is late. -/
def Retention.LateAddedAlong {E D : Endpoint source} (p : Retention E D) (clock : ℕ → ℕ) : Prop :=
  ∀ (W : Endpoint source) (h : W.Earlier D),
    (∀ c, W.path.length ≤ c → D.instructions[c]? = some .adjust → D.LateAt c) →
    W.AddedAlong D h (D.n - E.n) p.freshFree clock

/-- The new chart ends with a restriction whenever the old chart does. -/
def Retention.LastKind {X D : Endpoint source} (p : Retention X D) : Prop :=
  ∀ l, X.instructions.getLast? = some (.restrict l) → ∃ l', D.instructions.getLast? = some (.restrict l')

/-- A step maps a restriction only to a restriction. -/
theorem Retention.step.restrict_left {E D : Endpoint source} {g : Retention E D}
    {i j : Instruction} (h : g.step i j) {l : ℕ} (hi : i = .restrict l) : ∃ l', j = .restrict l' := by
  subst hi
  rcases h with ⟨_, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, _, _, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  all_goals first | exact ⟨_, rfl⟩ | cases h

/-- The identity keeps its own last instruction. -/
theorem Retention.identity_lastKind (X : Endpoint source) : (Retention.identity X).LastKind :=
  fun l h => ⟨l, h⟩

#print axioms Retention.step.restrict_left
#print axioms Retention.identity_lastKind

end Hilbert16.CleanRoom
