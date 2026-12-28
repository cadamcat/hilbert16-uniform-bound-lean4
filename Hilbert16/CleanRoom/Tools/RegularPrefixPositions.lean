import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RegularPrefixLayout
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # The passive positions of the completed regular prefix

The same passive insertion identifies the added independent
coordinates of the beginning and end of a dimension-preserving
regular block. The ordinary additions occupy its first block,
and all free additions keep their own indices. Source:
`05-elimination.tex:233–245,636–673,870–898`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y J K E : Endpoint source} {C : Segment X J K} {S : Segment Y K E} (M : Layout S e r)

private theorem embedding_cast {a b c d : ℕ} (ha : a=b) (hc : c=d)
    {f : Fin a ↪o Fin c} {g : Fin b ↪o Fin d} (same : HEq f g) (i : Fin a) :
    g (Fin.cast ha i) = Fin.cast hc (f i) := by
  subst b d
  obtain rfl := eq_of_heq same
  rfl

private theorem embedding_cast_range {a b c d : ℕ} (ha : a=b) (hc : c=d)
    {f : Fin a ↪o Fin c} {g : Fin b ↪o Fin d} (same : HEq f g) (j : Fin c) :
    Fin.cast hc j ∈ range g ↔ j ∈ range f := by
  subst b d
  obtain rfl := eq_of_heq same
  rfl

/-- The old free input embedding is the same in the physical suffix
and its composition with the matched regular prefix. -/
theorem regular_prefix_oldFree (oldFree : X.k=Y.k)
    (ins : S.retention.sameInsertion C.retention) (j : Fin X.k) :
    S.oldFree (Fin.cast oldFree j) = (C.extend S.suffix).oldFree j := by
  have read := embedding_cast oldFree C.sameFree ins.2.1 j
  change Fin.cast S.sameFree (S.retention.free (Fin.cast oldFree j)) =
    Fin.cast (C.sameFree.trans S.sameFree) (C.retention.free j)
  rw [read,Fin.cast_cast]

set_option backward.isDefEq.respectTransparency false in
/-- The selected identical passive insertion supplies the concrete
preserved-position tests of the composed layout. -/
theorem of_retested_regular_prefix (ordinary : X.n=Y.n) (oldFree : X.k=Y.k) (dim : J.n=K.n)
    (pass : S.retention.Passive) (ins : S.retention.sameInsertion C.retention)
    (structural : ∀ c ∈ C.changes, c.Structural)
    (keep : ∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) :
    ∃ L : Layout (C.extend S.suffix) e r,
      HEq L.perm M.perm ∧
      (∀ j, Fin.cast (congrArg₂ Nat.add dim C.sameFree) (L.records j) = M.records j) ∧
      (∀ j, Fin.cast (congrArg₂ Nat.add dim C.sameFree) (L.exogenous j) = M.exogenous j) ∧
      (∀ x, L.record x = M.record x) := by
  let eq := congrArg₂ Nat.add dim C.sameFree
  have left (j : Fin J.n) : Fin.cast eq (Fin.castAdd J.k j) = Fin.castAdd K.k (Fin.cast dim j) := rfl
  have right (j : Fin J.k) : Fin.cast eq (Fin.natAdd J.n j) = Fin.natAdd K.n (Fin.cast C.sameFree j) := by
    apply Fin.ext
    simp only [Fin.val_cast,Fin.val_natAdd,dim]
  have positions : ∀ j : Fin (J.n+J.k), j ∉ range C.retention.position ↔ Fin.cast eq j ∉ range S.retention.position := by
    intro j
    induction j using Fin.addCases with
    | left j =>
      rw [left,Retention.position_ordinary_not_range,Retention.position_ordinary_not_range,
        ins.2.2.1.ordinary_not_range,pass.ordinary_not_range]
      simp only [Fin.val_cast,ordinary,dim]
    | right j =>
      rw [right,Retention.position_free_not_range,Retention.position_free_not_range]
      exact not_congr (embedding_cast_range oldFree C.sameFree ins.2.1 j).symm
  have preserved : ∀ j : Fin (J.n+J.k), j ∉ range C.retention.position →
      Change.preserves C.changes (InputPlace.ofIndex j) (InputPlace.ofIndex (Fin.cast eq j)) := by
    intro j outside
    induction j using Fin.addCases with
    | left j =>
      rw [left,InputPlace.ofIndex_left,InputPlace.ofIndex_left]
      have small := (ins.2.2.1.ordinary_not_range j).mp ((Retention.position_ordinary_not_range j).mp outside)
      exact Change.preserves_of_each _ _ (keep _ small)
    | right j =>
      rw [right,InputPlace.ofIndex_right,InputPlace.ofIndex_right]
      exact Change.structural_preserves_free _ structural j.val
  exact M.of_regular_prefix ordinary oldFree dim positions preserved (regular_prefix_oldFree oldFree ins)

#print axioms regular_prefix_oldFree
#print axioms of_retested_regular_prefix

end Hilbert16.CleanRoom.Layout
