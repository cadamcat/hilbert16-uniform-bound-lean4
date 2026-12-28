import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StageStart
/-! # The names of a member read through the chain of a lift and a smaller block

A member of the composed family is compared with the original chart by the
composite of the start of the lift replayed on the original chart, the start of
the smaller block replayed on that, and the realization of the composed start.
Each of these has the insertion and the slots of the comparison it replays: the
start of the lift, the start of the smaller block and the realization of the
smaller start. So the old nodes, the old free inputs and the old slots of the
member are those of the prefix read through the lift and the smaller member.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:35–48,233–269,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem heq_apply_eq {a c a' c' : ℕ} (ha : a = a') (hc : c = c')
    {f : Fin a ↪o Fin c} {g : Fin a' ↪o Fin c'} (h : HEq f g) {y : Fin a} {y' : Fin a'}
    (hy : y.val = y'.val) : (f y).val = (g y').val := by
  subst ha hc
  cases eq_of_heq h
  cases Fin.ext hy
  rfl

/-- The old names of a member read through the chain of the lift and a member
of the smaller family. -/
theorem Segment.chain_names {X W' U' D X' J I' J₁ K G : Endpoint source}
    (C : Segment X X W') (hitsC : C.Hits) (VV : Segment W' U' D) (hitsV : VV.Hits)
    (S : Segment D K G) (hitsS : S.Hits) (V : Segment X J₁ G)
    {q₁ : Retention X X'} {q₂ : Retention X' J} {p : Retention J J₁} {BD : Retention D I'}
    {out : Retention I' K}
    (ret : V.retention = ((C.retention.compose q₁).compose q₂).compose p)
    (nodeS : ∀ z, S.retention.node z = out.node (BD.node z))
    (freeS : ∀ z, S.retention.free z = out.free (BD.free z))
    (slotS : ∀ z, S.retention.slot z = out.slot (BD.slot z))
    (ins₁ : VV.retention.sameInsertion q₁) (ins₂ : BD.sameInsertion q₂) (ins₃ : out.sameInsertion p)
    (slots₁ : VV.retention.SlotsAlong q₁) (slots₂ : BD.SlotsAlong q₂)
    (slots₃ : ∀ x : Fin (J.d+1), ∃ y : Fin (I'.d+1), y.val = x.val ∧ (out.slot y).val = (p.slot x).val)
    (hm₁ : X'.m = U'.m) (hm₂ : X'.m = D.m) (hm₃ : J.m = I'.m) (hm₄ : J₁.m = K.m)
    (hk₁ : X'.k = U'.k) (hk₂ : X'.k = D.k) (hk₃ : J.k = I'.k) (hk₄ : J₁.k = K.k) :
    (∀ i, V.oldNode i = S.oldNode (VV.oldNode (C.oldNode i))) ∧
      (∀ j, V.oldFree j = S.oldFree (VV.oldFree (C.oldFree j))) ∧
      ∀ (i : Fin (X.d+1)) (h : X.d ≤ G.d),
        (V.outputSlot i h).val =
          (S.outputSlot (VV.outputSlot (C.outputSlot i hitsC.slots) hitsV.slots) hitsS.slots).val := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    apply Fin.ext
    unfold Segment.oldNode
    simp only [Fin.val_cast]
    rw [ret, nodeS]
    change (p.node (q₂.node (q₁.node (C.retention.node i)))).val = _
    apply heq_apply_eq hm₃ hm₄ ins₃.1
    apply heq_apply_eq hm₂ hm₃ ins₂.1
    simp only [Fin.val_cast]
    exact heq_apply_eq C.sameFlag hm₁ ins₁.1 rfl
  · intro j
    apply Fin.ext
    unfold Segment.oldFree
    simp only [Fin.val_cast]
    rw [ret, freeS]
    change (p.free (q₂.free (q₁.free (C.retention.free j)))).val = _
    apply heq_apply_eq hk₃ hk₄ ins₃.2.1
    apply heq_apply_eq hk₂ hk₃ ins₂.2.1
    simp only [Fin.val_cast]
    exact heq_apply_eq C.sameFree hk₁ ins₁.2.1 rfl
  · intro i h
    unfold Segment.outputSlot
    simp only [Fin.val_castLE]
    rw [ret, slotS]
    change (p.slot (q₂.slot (q₁.slot (C.retention.slot i)))).val = _
    obtain ⟨j₁, hj₁, hv₁⟩ := slots₁ (C.retention.slot i)
    have e₁ : j₁ = Fin.castLE (Nat.succ_le_succ C.earlier.d_le) (C.retention.slot i) :=
      Fin.ext (by simpa using hj₁)
    subst e₁
    obtain ⟨j₂, hj₂, hv₂⟩ := slots₂ (q₁.slot (C.retention.slot i))
    have e₂ : j₂ = Fin.castLE (Nat.succ_le_succ VV.earlier.d_le)
        (VV.retention.slot (Fin.castLE (Nat.succ_le_succ C.earlier.d_le) (C.retention.slot i))) :=
      Fin.ext (by simp only [Fin.val_castLE]; rw [hj₂, hv₁])
    subst e₂
    obtain ⟨y, hy, hv₃⟩ := slots₃ (q₂.slot (q₁.slot (C.retention.slot i)))
    have e₃ : y = BD.slot (Fin.castLE (Nat.succ_le_succ VV.earlier.d_le)
        (VV.retention.slot (Fin.castLE (Nat.succ_le_succ C.earlier.d_le) (C.retention.slot i)))) :=
      Fin.ext (by rw [hy, hv₂])
    subst e₃
    exact hv₃.symm

#print axioms Segment.chain_names

end Hilbert16.CleanRoom
