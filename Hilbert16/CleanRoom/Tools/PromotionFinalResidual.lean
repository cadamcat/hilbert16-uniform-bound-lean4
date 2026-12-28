import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChronology
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.CenteredChainFloor
import Hilbert16.CleanRoom.Tools.PromotionPhysicalChainData
import Hilbert16.CleanRoom.Tools.PromotionPhysicalFloor
import Hilbert16.CleanRoom.Tools.PromotionPhysicalLowerPlan
import Hilbert16.CleanRoom.Tools.PromotionResidualCount
import Hilbert16.CleanRoom.Tools.ResidualGraphTrace
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The unique exogenous coordinate of the physical promotion

The scalar expansion introduces one independent residual. Its
index on the lower numerical chart is outside all retained
active inputs, so it is exactly the sole exogenous input of
the measured lower layout. Source:
`05-elimination.tex:103–155,836–845,1009–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V G J E : Endpoint source} {B : Segment X I V} {δ : NumericalWidth} {v : ℕ → ℕ}
  (S : PhysicalLowerPlan (G := G) B δ v) (h : ChainShape S.physical)
  {C : Segment X J E} (L : Layout C 1 r) (p : Retention I J)

private theorem free_embedding_read {a a' b b' : ℕ} (dom : a = a') (cod : b = b')
    {f : Fin a ↪o Fin b} {g : Fin a' ↪o Fin b'} (same : HEq f g)
    (i : Fin a) (j : Fin a') (eq : i.val = j.val) : (f i).val = (g j).val := by
  subst a' b'
  rw [eq_of_heq same,Fin.ext eq]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The selected residual's lower independent position is fresh
relative to the active retained chart. -/
theorem physical_residual_fresh (positive : 0 < G.n) (gn : G.n = I.n+1) (gk : I.k = G.k)
    (jn : J.n = S.lower.extension.ordinaryCount) (jk : J.k = S.lower.extension.freeCount)
    (ordinary : HEq p.ordinary S.lower.extension.retainedOrdinary) (free : HEq p.free S.lower.free)
    (sg : Bool) (i : Fin (J.n+J.k))
    (index : i.val = (h.physicalPromotion positive S.ordinaryCount sg).residual.index.val) :
    i ∉ range p.position := by
  let q := h.physicalPromotion positive S.ordinaryCount sg
  have size : S.lower.extension.ordinaryCount-I.n = S.physical.extension.ordinaryCount-G.n := by
    have := S.ordinaryCount
    omega
  rintro ⟨j,hj⟩
  have read : (p.position j).val = q.residual.index.val := (congrArg Fin.val hj).trans index
  cases eq : q.residual with
  | bounded a =>
    have actual := h.physicalPromotion_bounded_terminal positive S.ordinaryCount sg eq
    have fresh := h.ordinaryFresh _ actual
    have small : a.val < S.lower.extension.ordinaryCount-I.n := by
      by_contra! hlarge
      have lo : G.n ≤ S.physical.extension.ordinaryCount := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding S.physical.extension.retainedOrdinary
      have hlarge' : S.physical.extension.ordinaryCount-G.n ≤ a.val := by rwa [← size]
      let z : Fin G.n := ⟨a.val-(S.physical.extension.ordinaryCount-G.n),by have := a.isLt; have := S.ordinaryCount; omega⟩
      apply fresh
      refine ⟨z,Fin.ext ?_⟩
      rw [S.physical.retained]
      change S.physical.extension.ordinaryCount-G.n+(a.val-(S.physical.extension.ordinaryCount-G.n)) = a.val
      omega
    rw [eq,Residual.index] at read
    induction j using Fin.addCases with
    | left j =>
      have actualOrd : (p.ordinary j).val = (S.lower.extension.retainedOrdinary j).val := by
        have read {a b b' : ℕ} {f : Fin a ↪ Fin b} {g : Fin a ↪ Fin b'}
            (e : b=b') (same : HEq f g) (j : Fin a) : (f j).val = (g j).val := by
          subst b'
          rw [eq_of_heq same]
        exact read jn ordinary j
      simp only [Retention.position,Fin.addCases_left,Fin.val_castAdd] at read
      rw [actualOrd,S.lower.retained] at read
      omega
    | right j =>
      simp only [Retention.position,Fin.addCases_right,Fin.val_natAdd,Fin.val_castAdd] at read
      omega
  | free a =>
    have terminal := h.physicalPromotion_free_terminal positive S.ordinaryCount sg eq
    have fresh : S.physical.extension.signature.freeNode a ∉ range S.physical.extension.oldNode :=
      (h.graph.1 a).mpr terminal
    rw [eq,Residual.index] at read
    induction j using Fin.addCases with
    | left j =>
      simp only [Retention.position,Fin.addCases_left,Fin.val_natAdd,Fin.val_castAdd] at read
      have := (p.ordinary j).isLt
      omega
    | right j =>
      simp only [Retention.position,Fin.addCases_right,Fin.val_natAdd] at read
      let j' := Fin.cast gk j
      have one := free_embedding_read rfl jk free j j rfl
      have two := free_embedding_read gk S.freeCount S.free j j' rfl
      have val : (S.physical.free j').val = a.val := by rw [← two,← one]; omega
      have same : S.physical.free j' = a := Fin.ext val
      apply fresh
      exact ⟨G.F.freeNode j',by rw [S.physical.preserves,same]⟩

/-- The actual measured layout's only exogenous index is the
prescribed physical promotion residual. -/
theorem physical_residual_layout (positive : 0 < G.n) (gn : G.n = I.n+1) (gk : I.k = G.k)
    (jn : J.n = S.lower.extension.ordinaryCount) (jk : J.k = S.lower.extension.freeCount)
    (ordinary : HEq p.ordinary S.lower.extension.retainedOrdinary) (free : HEq p.free S.lower.free)
    (sg : Bool) (added : ∀ i, i ∈ range L.exogenous ↔ i ∉ range p.position) :
    HEq (L.exogenous 0) (h.physicalPromotion positive S.ordinaryCount sg).residual.index := by
  let q := h.physicalPromotion positive S.ordinaryCount sg
  let i := Fin.cast (congrArg₂ Nat.add jn.symm (S.freeCount.symm.trans jk.symm)) q.residual.index
  have fresh := physical_residual_fresh S h p positive gn gk jn jk ordinary free sg i rfl
  obtain ⟨j,eq⟩ := (added i).mpr fresh
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [eq]
  have cast_heq {a b : ℕ} (eq : a=b) (j : Fin a) : HEq (Fin.cast eq j) j := by subst b; rfl
  exact cast_heq _ _

#print axioms physical_residual_fresh
#print axioms physical_residual_layout

end Hilbert16.CleanRoom.FloorPlan
