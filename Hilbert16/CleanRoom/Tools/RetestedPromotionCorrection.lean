import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.FreeInsertionChanges
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionThicknessEquation
import Hilbert16.CleanRoom.Tools.RetestedBoundaryWidth
import Hilbert16.CleanRoom.Tools.RetestedCorrectionAdmission
import Hilbert16.CleanRoom.Tools.RetestedThicknessAtBoundary
/-! # The correction in the first store of a retested promotion

The relative correction is read from the exact stored log unit
of the matched promotion. It retains positivity and its two unit
limiting germs. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:103–115,295–308,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E J K : Endpoint source} {p : Retention E K}

private def PacketFormula.promotionCorrection {d n m k : ℕ}
    (unit : PacketFormula d n m k) : Option (PacketFormula d n m k) :=
  match unit with
  | .mul _ f => some f
  | _ => none

private theorem Promotion.read_correction {d l M K : ℕ} (v : Promotion l M K)
    (c : Option (PacketFormula d (l+1) M K)) :
    (v.width.corrected c).unit.promotionCorrection = c := by
  cases c <;> rfl

private theorem Retention.read_raised_correction {U V : Endpoint source} (g : Retention U V)
    (v : StageWidth U) :
    (g.raiseWidth v).unit.promotionCorrection = v.unit.promotionCorrection.map g.raise := by
  change (g.raise v.unit).promotionCorrection = v.unit.promotionCorrection.map g.raise
  generalize v.unit = unit
  cases unit <;> rfl

private theorem correction_of_same_width {U : Endpoint source} (w : StageWidth U) {d N M K : ℕ}
    (v : Width d N M K) (dims : d = U.d+1 ∧ N = U.n ∧ M = U.m ∧ K = U.k)
    (same : HEq w v) :
    (Correction U w.unit.promotionCorrection ↔ Correction U v.unit.promotionCorrection) ∧
      w.unit.promotionCorrection.isSome = v.unit.promotionCorrection.isSome := by
  obtain ⟨hd,hN,hM,hK⟩ := dims
  subst d N M K
  rw [eq_of_heq same]
  exact ⟨Iff.rfl,rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual matched first store pays the corrected unit test
and preserves whether the width uses a correction. -/
theorem Retention.StageReceipts.retested_promotion_correction {skip : ℕ} (receipt : p.StageReceipts skip)
    (B : Segment X I E) (C : Segment X J K) (offset : J.path.length = I.path.length + skip)
    (pairs : List.Forall₂ (FreeRetestedChange source) B.changes C.changes)
    (calculus : Packages.FormulaPacketClosure source)
    {i d l d' l' : ℕ} {a : Space l} {a' : Space l'}
    {v : Promotion l I.m I.k} {v' : Promotion l' J.m J.k}
    {c : Option (PacketFormula d (l+1) I.m I.k)} {c' : Option (PacketFormula d' (l'+1) J.m J.k)}
    (old : B.changes[i]? = some (.promotion d a v c))
    (new : C.changes[i]? = some (.promotion d' a' v' c'))
    (w : StageWidth (B.stage i)) (width : HEq w (v.width.corrected c))
    (test : Correction (B.stage i) c) :
    Correction (C.stage i) c' ∧ c.isSome = c'.isSome := by
  have sourceDims := B.width_store_dimensions old (v.width.corrected c) rfl
  have targetDims := C.width_store_dimensions new (v'.width.corrected c') rfl
  have head := B.head_at_own_width old (v.width.corrected c) rfl w width
  obtain ⟨g,s,same,_,raised⟩ := receipt.matched_boundary_width B C offset pairs old new _ _ head rfl
  have ⟨oldTest,oldPresent⟩ := correction_of_same_width w (v.width.corrected c) sourceDims width
  have ⟨newTest,newPresent⟩ := correction_of_same_width (g.raiseWidth w) (v'.width.corrected c') targetDims raised
  rw [v.read_correction c] at oldTest oldPresent
  rw [v'.read_correction c',g.read_raised_correction w] at newTest newPresent
  refine ⟨newTest.mp (same.raise_correction calculus _ (oldTest.mpr test)),?_⟩
  rw [Option.isSome_map] at newPresent
  exact oldPresent.symm.trans newPresent

#print axioms Retention.StageReceipts.retested_promotion_correction

end Hilbert16.CleanRoom
