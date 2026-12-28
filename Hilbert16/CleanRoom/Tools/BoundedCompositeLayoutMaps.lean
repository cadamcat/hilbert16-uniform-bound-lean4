import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.LiftedMemberLayout
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
/-! # The coordinates of a member of the bounded composite

The independent coordinates of the original chart are those of the end of the
lift, read through the layout of the plain prefix and then that of the lift;
the old free inputs go to the old free inputs. The old free inputs of a member
made of the replayed continuation and a member of the smaller family are those
of the smaller member at the old free inputs of the lift: the retests of the
continuation insert as the lift, the smaller block and the realization do.
Source: `05-elimination.tex:84–98,334–352,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Heterogeneously equal order embeddings take equal values at equal points. -/
theorem orderEmbedding_heq_val {a a' c c' : ℕ} {f : Fin a ↪o Fin c} {g : Fin a' ↪o Fin c'} (h : HEq f g)
    (ha : a = a') (hc : c = c') (x : Fin a) (y : Fin a') (hxy : x.val = y.val) : (g y).val = (f x).val := by
  subst ha hc
  cases eq_of_heq h
  rw [Fin.ext hxy]

/-- The old free inputs of the member made of the replayed continuation and a
member of the smaller family are those of the smaller member at the old free
inputs of the lift. -/
theorem Segment.bounded_composite_oldFree {X W' U D X' J I' V' J₁ K E : Endpoint source}
    (C : Segment X X W') (plainC : C.retention = Retention.identity X) (VV : Segment W' U D)
    {q₁ : Retention X X'} (R₁ : Segment X X' U) (ret₁ : R₁.retention = C.retention.compose q₁)
    (ins₁ : VV.retention.sameInsertion q₁)
    {q₂ : Retention X' J} (R₂ : Segment X J I') (B : Segment D I' V')
    (ret₂ : R₂.retention = (R₁.extend VV.suffix).retention.compose q₂) (ins₂ : B.retention.sameInsertion q₂)
    {p : Retention J J₁} {out : Retention I' K} (G : Segment X J₁ K) (retG : G.retention = R₂.retention.compose p)
    (ins₃ : out.sameInsertion p) (C' : Segment D K E)
    (freeC : ∀ z, C'.retention.free z = out.free (B.retention.free z)) (j : Fin X.k) :
    (G.extend C'.suffix).oldFree j = C'.oldFree (VV.oldFree (C.oldFree j)) := by
  have e₁ : (G.extend C'.suffix).retention.free j = p.free (q₂.free (q₁.free j)) := by
    change G.retention.free j = _
    rw [retG]
    change p.free (R₂.retention.free j) = _
    rw [ret₂]
    change p.free (q₂.free (R₁.retention.free j)) = _
    rw [ret₁, plainC]
    rfl
  have v₁ : (VV.retention.free (Fin.cast C.sameFree (C.retention.free j))).val = (q₁.free j).val :=
    orderEmbedding_heq_val ins₁.2.1 C.sameFree R₁.sameFree j _ (by rw [plainC]; rfl)
  have v₂ : (B.retention.free (VV.oldFree (C.oldFree j))).val = (q₂.free (q₁.free j)).val :=
    orderEmbedding_heq_val ins₂.2.1 (R₁.extend VV.suffix).sameFree R₂.sameFree _ _ v₁.symm
  have v₃ : (out.free (B.retention.free (VV.oldFree (C.oldFree j)))).val =
      (p.free (q₂.free (q₁.free j))).val :=
    orderEmbedding_heq_val ins₃.2.1 R₂.sameFree G.sameFree _ _ v₂.symm
  apply Fin.ext
  change ((G.extend C'.suffix).retention.free j).val = (C'.retention.free (VV.oldFree (C.oldFree j))).val
  rw [e₁, freeC, v₃]

/-- The independent coordinates of the original chart read through the layout
of the plain prefix and that of the lift: the old free inputs go to the old free
inputs of the lift at the old free inputs of the prefix. -/
theorem Layout.bounded_composite_free {X W' U D : Endpoint source} {C : Segment X X W'} {VV : Segment W' U D}
    {rC q : ℕ} (Cl : Layout C 0 rC) (M : Layout VV 0 q) (j : Fin X.k) :
    (Cl.perm.trans M.perm) (Fin.natAdd X.n j) = Fin.natAdd D.n (VV.oldFree (C.oldFree j)) := by
  rw [Equiv.trans_apply]
  change M.perm (Cl.perm (Fin.natAdd (X.n + 0) j)) = _
  rw [Cl.old j]
  exact M.old (C.oldFree j)

#print axioms orderEmbedding_heq_val
#print axioms Segment.bounded_composite_oldFree
#print axioms Layout.bounded_composite_free

end Hilbert16.CleanRoom
