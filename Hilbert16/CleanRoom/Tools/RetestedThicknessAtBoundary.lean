import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.FreeInsertionChanges
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetestedBoundaryWidth
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.PrefixSupport
/-! # Admitting the actual retested thickness

The dimensions of the stored expression are read from the
actual operation. The old regularity then supplies the width at
the new paired boundary. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:233–269,750–766`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E J K : Endpoint source} {p : Retention E K} {s : ℕ → ℕ}

private theorem Move.instruction_ne_absorb {N L d N' M K : ℕ} {a : Space N} {c : Space L}
    (move : Move a c) (f : PacketFormula d N' M K) : move.instruction ≠ .absorb f := by
  cases move <;> intro eq <;> cases eq

private theorem ActualStep.absorb_dimensions {U V : Endpoint source} {instr : Instruction}
    (act : ActualStep U V instr) {d N M K : ℕ} (f : PacketFormula d N M K)
    (eq : instr = .absorb f) : d = U.d+1 ∧ N = U.n ∧ M = U.m ∧ K = U.k := by
  cases act with
  | absorb U g _ _ _ _ =>
    obtain ⟨hd,hN,hM,hK,_⟩ := Instruction.absorb.inj eq
    exact ⟨hd.symm,hN.symm,hM.symm,hK.symm⟩
  | move U M _ _ => exact False.elim (M.instruction_ne_absorb f eq)
  | solve | adjust | narrow | select => cases eq

private theorem same_width_store {U : Endpoint source} {d N M K : ℕ}
    (w : StageWidth U) (v : Width d N M K) (same : HEq w v)
    (dim : d = U.d+1 ∧ N = U.n ∧ M = U.m ∧ K = U.k) :
    Instruction.absorb w.formula = .absorb v.formula := by
  obtain ⟨hd,hN,hM,hK⟩ := dim
  subst d N M K
  rw [eq_of_heq same]

theorem Segment.width_store_dimensions (B : Segment X I E) {i : ℕ} {c : Change I.m I.k}
    (old : B.changes[i]? = some c) {d N M K : ℕ} (width : Width d N M K)
    (head : c.instructions[0]? = some (.absorb width.formula)) :
    d = (B.stage i).d + 1 ∧ N = (B.stage i).n ∧ M = (B.stage i).m ∧ K = (B.stage i).k := by
  have positive := (List.getElem?_eq_some_iff.mp head).1
  have first : E.instructions[B.boundary i]? = some (.absorb width.formula) := by
    rw [B.instruction_inside old le_rfl (by rw [B.boundary_succ old]; omega),Nat.sub_self]
    exact head
  have step := E.each_actual (B.boundary i) (.absorb width.formula) first
  exact step.absorb_dimensions width.formula rfl

theorem Segment.head_at_own_width (B : Segment X I E) {i : ℕ} {c : Change I.m I.k}
    (old : B.changes[i]? = some c) {d N M K : ℕ} (width : Width d N M K)
    (head : c.instructions[0]? = some (.absorb width.formula))
    (w : StageWidth (B.stage i)) (same : HEq w width) :
    c.instructions[0]? = some (.absorb w.formula) := by
  have dim := B.width_store_dimensions old width head
  rw [same_width_store w width same dim]
  exact head

set_option backward.isDefEq.respectTransparency false in
/-- The actual new thickness is valid on its matched stage even
if the original stored width came from a scaling. -/
theorem Retention.chronological.retested_thickness_admission (chron : p.chronological s)
    (B : Segment X I E) (C : Segment X J K)
    (aligned : J.path.length + E.path.length = K.path.length + I.path.length)
    (pairs : List.Forall₂ (FreeRetestedChange source) B.changes C.changes)
    {i : ℕ} {c : Change I.m I.k} (old : B.changes[i]? = some c)
    {d N : ℕ} {b' : Space N} {u : Space 1} {v : ThicknessFloor d N J.m J.k}
    (new : C.changes[i]? = some (.thickness b' u v))
    {d₀ N₀ M₀ K₀ : ℕ} (width : Width d₀ N₀ M₀ K₀)
    (head : c.instructions[0]? = some (.absorb width.formula))
    (w : StageWidth (B.stage i)) (same : HEq w width) (regular : w.Regular (B.stage i)) :
    C.validChange i (.thickness b' u v) := by
  exact chron.retested_boundary_width B C aligned pairs old new w regular v.width
    (B.head_at_own_width old width head w same) rfl

set_option backward.isDefEq.respectTransparency false in
/-- The structural operations and the grouped thicknesses are
admitted at their actual retested boundaries. A thickness has the
stored width of the corresponding thickness or scaling. -/
theorem Retention.StageReceipts.retested_nonpromotion_admission {skip : ℕ} (receipt : p.StageReceipts skip)
    (B : Segment X I E) (C : Segment X J K) (offset : J.path.length = I.path.length + skip)
    (pairs : List.Forall₂ (FreeRetestedChange source) B.changes C.changes)
    {i : ℕ} {c : Change I.m I.k} {c' : Change J.m J.k}
    (old : B.changes[i]? = some c) (new : C.changes[i]? = some c')
    (valid : B.validChange i c) (kind : c'.StructuralOrThickness) : C.validChange i c' := by
  cases c' <;> try exact True.intro
  case scaling => exact False.elim kind
  case promotion => exact False.elim kind
  case thickness b u v =>
    obtain ⟨ho,ro⟩ := List.getElem?_eq_some_iff.mp old
    obtain ⟨hn,rn⟩ := List.getElem?_eq_some_iff.mp new
    have paired := (List.forall₂_iff_get.mp pairs).2 i ho hn
    have left : B.changes.get ⟨i,ho⟩ = c := ro
    have right : C.changes.get ⟨i,hn⟩ = .thickness b u v := rn
    rw [left,right] at paired
    have nonstructural : ¬ c.Structural := fun test => paired.2.2.2.1.mp test
    have transfer {d N M K : ℕ} (width : Width d N M K)
        (head : c.instructions[0]? = some (.absorb width.formula))
        (w : StageWidth (B.stage i)) (same : HEq w width) (reg : w.Regular (B.stage i)) :
        C.validChange i (.thickness b u v) :=
      receipt.retested_boundary_width B C offset pairs old new w reg v.width
        (B.head_at_own_width old width head w same) rfl
    cases c <;> try exact False.elim (nonstructural trivial)
    case promotion => exact False.elim (Bool.noConfusion (show true = false from paired.2.2.1))
    case thickness a z t =>
      obtain ⟨w,same,reg⟩ := valid
      exact transfer t.width rfl w same reg
    case scaling d a z ν strict l positive correction =>
      rename_i N
      obtain ⟨_,w,same,reg,_⟩ := valid
      let raw : Width d (N+1) I.m I.k := ⟨ν,strict,.const 1⟩
      exact transfer (raw.corrected correction) rfl w same reg

#print axioms Retention.chronological.retested_thickness_admission
#print axioms Retention.StageReceipts.retested_nonpromotion_admission

end Hilbert16.CleanRoom
