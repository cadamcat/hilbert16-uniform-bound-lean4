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
import Hilbert16.CleanRoom.Tools.RetestedLogSensitivity
import Hilbert16.CleanRoom.Tools.RetestedPromotionCorrection
import Hilbert16.CleanRoom.Tools.RetestedResidualGrouping
import Hilbert16.CleanRoom.Tools.RetestedThicknessAtBoundary
/-! # The direct and feedback slots of the matched promotion

In a retest with unchanged ordinary arity the feedback direction
keeps its ordinary slot. The direct direction follows the retained
residual, in the ordinary or free coordinates as appropriate.
Source: `05-elimination.tex:100–135,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E J K : Endpoint source} {p : Retention E K}

private theorem fin_heq_of_val {N M : ℕ} (size : N = M) {i : Fin N} {j : Fin M}
    (val : i.val = j.val) : HEq i j := by
  subst M
  exact heq_of_eq (Fin.ext val)

private theorem eq_of_fin_heq {N : ℕ} {i j : Fin N} (eq : HEq i j) : i = j :=
  eq_of_heq eq

theorem Retention.retained_promotion_slots {U V : Endpoint source} (g : Retention U V)
    (ordinary : V.n = U.n) (positions : ∀ i, (g.ordinary i).val = i.val)
    {l l' M M' K K' : ℕ} (v : Promotion l M K) (v' : Promotion l' M' K')
    (nU : l+1 = U.n) (nV : l'+1 = V.n) (kU : K = U.k) (kV : K' = V.k)
    {f : Fin K ↪o Fin K'} (free : HEq g.free f)
    (residual : match v.residual,v'.residual with
      | .bounded i,.bounded j => i.val = j.val
      | .free i,.free j => f i = j
      | _,_ => False) :
    ∃ (ξ z : Fin (U.n+U.k)),
      HEq ξ v.directSlot ∧ HEq z (Fin.castAdd K (Fin.last l)) ∧
      HEq (g.position ξ) v'.directSlot ∧ HEq (g.position z) (Fin.castAdd K' (Fin.last l')) := by
  subst K K'
  have sameL : l = l' := by omega
  subst l'
  have ef : g.free = f := eq_of_heq free
  let z := Fin.castAdd U.k (Fin.cast nU (Fin.last l))
  have hz : HEq z (Fin.castAdd U.k (Fin.last l)) := fin_heq_of_val (by omega) rfl
  have hz' : HEq (g.position z) (Fin.castAdd V.k (Fin.last l)) := by
    apply fin_heq_of_val (by omega)
    simp only [z,Retention.position,Fin.addCases_left,Fin.val_castAdd,positions,Fin.val_cast]
  cases hv : v.residual <;> cases hv' : v'.residual <;>
    simp only [hv,hv'] at residual <;> try exact False.elim residual
  · rename_i i j
    let ξ := Fin.castAdd U.k (Fin.cast nU i.castSucc)
    refine ⟨ξ,z,?_,hz,?_,hz'⟩
    · apply fin_heq_of_val (by omega)
      simp [ξ,Promotion.directSlot,hv]
    · apply fin_heq_of_val (by omega)
      simpa only [ξ,Retention.position,Fin.addCases_left,Fin.val_castAdd,positions,Fin.val_cast,
        Fin.val_castSucc,Promotion.directSlot,hv'] using residual
  · rename_i i j
    let ξ := Fin.natAdd U.n i
    refine ⟨ξ,z,?_,hz,?_,hz'⟩
    · apply fin_heq_of_val (by omega)
      simp [ξ,Promotion.directSlot,hv] <;> omega
    · apply fin_heq_of_val (by omega)
      simp [ξ,Retention.position,Promotion.directSlot,hv',ef,residual,nV]

set_option backward.isDefEq.respectTransparency false in
/-- The sensitivities in the actual paired direct and feedback
coordinates keep both tests on the physical clock. -/
theorem Retention.StageReceipts.retested_promotion_sensitivity {skip : ℕ} (receipt : p.StageReceipts skip)
    (B : Segment X I E) (C : Segment X J K) (offset : J.path.length = I.path.length + skip)
    (ordinary : K.n = E.n) (q : Retention I J) (insertion : p.sameInsertion q)
    (pairs : List.Forall₂ (FreeRetestedChange source) B.changes C.changes)
    (calculus : Packages.FormulaPacketClosure source)
    {i d l d' l' : ℕ} {a : Space l} {a' : Space l'}
    {v : Promotion l I.m I.k} {v' : Promotion l' J.m J.k}
    {c : Option (PacketFormula d (l+1) I.m I.k)} {c' : Option (PacketFormula d' (l'+1) J.m J.k)}
    (old : B.changes[i]? = some (.promotion d a v c))
    (new : C.changes[i]? = some (.promotion d' a' v' c'))
    (residual : RetestedResidual q.free (.promotion d a v c) (.promotion d' a' v' c'))
    (w : StageWidth (B.stage i)) (width : HEq w (v.width.corrected c))
    (test : Correction (B.stage i) c)
    {ξ z : Fin ((B.stage i).n+(B.stage i).k)}
    (direct : HEq ξ v.directSlot) (feedback : HEq z (Fin.castAdd I.k (Fin.last l)))
    (sens : LogSensitivity (B.stage i) w ξ z (if c.isSome then 1/2 else 1))
    (w' : StageWidth (C.stage i)) (width' : HEq w' (v'.width.corrected c'))
    {ξ' z' : Fin ((C.stage i).n+(C.stage i).k)}
    (direct' : HEq ξ' v'.directSlot) (feedback' : HEq z' (Fin.castAdd J.k (Fin.last l'))) :
    LogSensitivity (C.stage i) w' ξ' z' (if c'.isSome then 1/2 else 1) := by
  obtain ⟨_,nU,_,kU⟩ := B.width_store_dimensions old (v.width.corrected c) rfl
  obtain ⟨_,nV,_,kV⟩ := C.width_store_dimensions new (v'.width.corrected c') rfl
  have head := B.head_at_own_width old (v.width.corrected c) rfl w width
  obtain ⟨g,s,same,keep,literal⟩ := receipt.matched_boundary_width B C offset pairs old new _ _ head rfl
  have count := keep.2.2.2
  rw [ordinary,Nat.sub_self] at count
  have lower : (B.stage i).n ≤ (C.stage i).n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding g.ordinary
  have arity : (C.stage i).n = (B.stage i).n := by omega
  have positions (j : Fin ((B.stage i).n)) : (g.ordinary j).val = j.val := by
    simpa only [count,Nat.zero_add] using keep.2.2.1.1 j
  obtain ⟨x,y,hx,hy,hx',hy'⟩ := g.retained_promotion_slots arity positions v v' nU nV kU kV
    (f := q.free) (keep.2.1.trans insertion.2.1.symm)
    (by
      cases hv : v.residual <;> cases hv' : v'.residual <;>
        simpa only [RetestedResidual,hv,hv'] using residual)
  have dx : x = ξ := eq_of_fin_heq (hx.trans direct.symm)
  have dy : y = z := eq_of_fin_heq (hy.trans feedback.symm)
  have dx' : g.position ξ = ξ' := eq_of_fin_heq ((heq_of_eq (congrArg g.position dx.symm)).trans (hx'.trans direct'.symm))
  have dy' : g.position z = z' := eq_of_fin_heq ((heq_of_eq (congrArg g.position dy.symm)).trans (hy'.trans feedback'.symm))
  have widthEq : g.raiseWidth w = w' := eq_of_heq (literal.trans width'.symm)
  obtain ⟨_,presence⟩ := receipt.retested_promotion_correction B C offset pairs calculus old new w width test
  have transported := same.raise_width_sensitivity w sens
  rw [dx',dy',widthEq,presence] at transported
  exact transported

#print axioms Retention.retained_promotion_slots
#print axioms Retention.StageReceipts.retested_promotion_sensitivity

end Hilbert16.CleanRoom
