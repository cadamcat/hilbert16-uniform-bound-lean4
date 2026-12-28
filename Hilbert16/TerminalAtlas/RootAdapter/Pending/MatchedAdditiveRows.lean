import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.GeomArguments
import Hilbert16.AdditiveA.Pending.RetestClockKind
import Hilbert16.AdditiveA.Pending.RetestLead
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.RetestPrimaryClock
import Hilbert16.OneRateLayers.Pending.RetestScaleRow
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestedExponentInsertion
/-! # The rows and argument slots of an additive map on a refined chart

The additive construction reads the two clock rows and the rows of their
logarithms. On a refined chart these rows are the old ones extended by
zero. The small arguments keep their slots, the block slots move along the
retained nodes, and a slot of an inserted node has the default exponent.
Source: `06-additive.tex:1209–1300`, `04-calculus.tex:1107–1124`,
`07-regular.tex:652–665`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.FlagSequences Hilbert16.CleanRoom
open private additiveGeomExponent_slotBlock additiveGeomExponent_slotScalar from
  Hilbert16.AdditiveA.Pending.PrefixLeadJets.GeomArguments

section Extension

variable {m M : ℕ} (node : Fin m ↪o Fin M)

/-- Zero extension of a row along the retained nodes, as a linear map. -/
def extendRow : Space m →ₗ[ℝ] Space M where
  toFun := extendScaleCoefficient node
  map_add' v w := by
    funext j
    by_cases kept : j ∈ range node
    · obtain ⟨i, rfl⟩ := kept
      simp
    · simp [extendScaleCoefficient_new node _ j kept]
  map_smul' c v := by
    funext j
    by_cases kept : j ∈ range node
    · obtain ⟨i, rfl⟩ := kept
      simp
    · simp [extendScaleCoefficient_new node _ j kept]

@[simp] theorem extendRow_old (v : Space m) (i : Fin m) : extendRow node v (node i) = v i :=
  extendScaleCoefficient_old node v i

theorem extendRow_new (v : Space m) (j : Fin M) (fresh : j ∉ range node) : extendRow node v j = 0 :=
  extendScaleCoefficient_new node v j fresh

/-- A cut of the refined nodes and the matching cut of the old ones lie on
the same side of the first index of an extended row. -/
theorem firstIndex_extendRow_cut {v : Space m} (positive : 0 < exponentOfCoordinates m v) (j J : ℕ)
    (cut : ∀ i : Fin m, i.val < j ↔ (node i).val < J) :
    J ≤ flagFirstIndex (extendRow node v) ↔ j ≤ flagFirstIndex v := by
  let i : Fin m := ⟨flagFirstIndex v, flagFirstIndex_lt_of_pos_local positive⟩
  have active : v i ≠ 0 := (flagFirstIndex_pos_local positive).ne'
  have first : flagFirstIndex (extendRow node v) = (node i).val := by
    have existsActive : ∃ j : ℕ, ∃ hj : j < M, extendRow node v ⟨j, hj⟩ ≠ 0 :=
      ⟨(node i).val, (node i).isLt, by simpa using active⟩
    unfold flagFirstIndex
    rw [dite_eq_left existsActive]
    refine le_antisymm (Nat.find_le ⟨(node i).isLt, by simpa using active⟩) ?_
    by_contra! earlier
    obtain ⟨hj, nonzero⟩ := Nat.find_spec existsActive
    apply nonzero
    by_cases kept : (⟨Nat.find existsActive, hj⟩ : Fin M) ∈ range node
    · obtain ⟨l, image⟩ := kept
      rw [← image, extendRow_old]
      have before : l < i := node.lt_iff_lt.mp (by rw [image]; exact earlier)
      exact flagFirstIndex_zero_of_lt_local l.isLt before
    · exact extendRow_new node v _ kept
  rw [first]
  simpa only [not_lt] using ((cut i).not).symm

end Extension

section Slots

/-- The five scalar arguments and the six blocks of node arguments. -/
def additiveSlotEquiv (m : ℕ) : Fin 5 ⊕ (Fin 6 × Fin m) ≃ Fin (5 + 6 * m) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

theorem additiveSlotEquiv_block {m : ℕ} (blk : Fin 6) (u : Fin m) :
    additiveSlotEquiv m (.inr (blk, u)) = slotBlock blk u := by
  apply Fin.ext
  simp only [additiveSlotEquiv, slotBlock, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    finSumFinEquiv_apply_right, finProdFinEquiv_apply_val, Fin.val_natAdd]
  ring

theorem additiveSlotEquiv_scalar {m : ℕ} (t : Fin 5) :
    additiveSlotEquiv m (.inl t) = ⟨t.val, by omega⟩ := by
  apply Fin.ext
  simp [additiveSlotEquiv]

variable {m M : ℕ} (node : Fin m ↪o Fin M)

/-- The scalar slots stay and the block slots follow the retained nodes. -/
def additiveRetainedSlots : Fin (5 + 6 * m) ↪ Fin (5 + 6 * M) :=
  ((additiveSlotEquiv m).symm.toEmbedding.trans
    ((Function.Embedding.refl _).sumMap
      ((Function.Embedding.refl _).prodMap node.toEmbedding))).trans (additiveSlotEquiv M).toEmbedding

theorem additiveRetainedSlots_equiv (s : Fin 5 ⊕ (Fin 6 × Fin m)) :
    additiveRetainedSlots node (additiveSlotEquiv m s) =
      additiveSlotEquiv M (Sum.map id (Prod.map id node) s) := by
  simp only [additiveRetainedSlots, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Equiv.symm_apply_apply]
  rfl

@[simp] theorem additiveRetainedSlots_block (blk : Fin 6) (u : Fin m) :
    additiveRetainedSlots node (slotBlock blk u) = slotBlock blk (node u) := by
  rw [← additiveSlotEquiv_block, additiveRetainedSlots_equiv]
  exact additiveSlotEquiv_block blk (node u)

theorem additiveRetainedSlots_scalar (t : Fin 5) :
    additiveRetainedSlots node ⟨t.val, by omega⟩ = ⟨t.val, by omega⟩ := by
  rw [← additiveSlotEquiv_scalar, additiveRetainedSlots_equiv]
  exact additiveSlotEquiv_scalar t

/-- Every slot is a scalar slot or a block slot of a node. -/
theorem additiveSlot_cases (t : Fin (5 + 6 * m)) :
    (∃ s : Fin 5, t = ⟨s.val, by omega⟩) ∨ ∃ (blk : Fin 6) (u : Fin m), t = slotBlock blk u := by
  obtain ⟨s, rfl⟩ := (additiveSlotEquiv m).surjective t
  rcases s with s | ⟨blk, u⟩
  · exact Or.inl ⟨s, additiveSlotEquiv_scalar s⟩
  · exact Or.inr ⟨blk, u, additiveSlotEquiv_block blk u⟩

/-- A slot outside the retained slots is a block slot of an inserted node. -/
theorem additiveSlot_fresh {t : Fin (5 + 6 * M)} (fresh : t ∉ range (additiveRetainedSlots node)) :
    ∃ (blk : Fin 6) (u : Fin M), u ∉ range node ∧ t = slotBlock blk u := by
  rcases additiveSlot_cases t with ⟨s, rfl⟩ | ⟨blk, u, rfl⟩
  · exact (fresh ⟨_, additiveRetainedSlots_scalar node s⟩).elim
  · refine ⟨blk, u, ?_, rfl⟩
    rintro ⟨v, rfl⟩
    exact fresh ⟨slotBlock blk v, additiveRetainedSlots_block node blk v⟩

end Slots

variable {a m n k M N L : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {F' : FlagSignature M L} {b : Space n} {b' : Space N}
  {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' N b'}

/-- The rows read by the additive construction are kept along the retained
nodes. Source: `07-regular.tex:652–665`, `04-calculus.tex:1107–1117`. -/
structure AdditiveRows (hmodel : IsAdditiveModel model) (A : PrimitiveFlagMap model D)
    (A' : PrimitiveFlagMap model D') (node : Fin m ↪o Fin M) : Prop where
  lead : additiveOuterLeadNode hmodel A' = node (additiveOuterLeadNode hmodel A)
  coefficient : additiveOuterLeadCoeff hmodel A' = additiveOuterLeadCoeff hmodel A
  outer : (A'.primary (additiveOuterPrimaryIndex hmodel A')).coefficient =
    extendRow node (A.primary (additiveOuterPrimaryIndex hmodel A)).coefficient
  row : ∀ i, i ∉ range F.freeNode → F'.coefficient (node i) = extendRow node (F.coefficient i)
  kind : (∃ r, A.clockExpression 0 = .primary r) ↔ ∃ r', A'.clockExpression 0 = .primary r'
  inner : ∀ r r', A.clockExpression 0 = .primary r → A'.clockExpression 0 = .primary r' →
    primaryLead (A'.primary r') = node (primaryLead (A.primary r)) ∧
      (A'.primary r').coefficient = extendRow node (A.primary r).coefficient

/-- A retest that keeps the dependent nodes keeps the additive rows. -/
theorem AdditiveRows.of_retest (hmodel : IsAdditiveModel model) {A : PrimitiveFlagMap model D}
    {A' : PrimitiveFlagMap model D'} (R : PrimitiveRetest A A')
    (dependent : ∀ i, i ∉ range F.freeNode → R.oldNode i ∉ range F'.freeNode) :
    AdditiveRows hmodel A A' R.oldNode := by
  have inserted (v : Space m) :
      exponentCoordinates M (R.insertion.map (exponentOfCoordinates m v)) = extendRow R.oldNode v := by
    rw [R.toRetestCoordinates.insertion_map_eq_raiseExponent, raiseExponent,
      exponentCoordinates_ofCoordinates, exponentCoordinates_ofCoordinates]
    rfl
  have one := additiveMap_clockExpression_one hmodel A
  have one' := additiveMap_clockExpression_one hmodel A'
  obtain ⟨lead, coefficient⟩ := retest_primaryLead R 1 one one'
  refine ⟨lead, coefficient, ?_, ?_, retest_clock_kind R 0, ?_⟩
  · exact (retest_primary_clock R 1 one one').1.trans (inserted _)
  · intro i free
    exact (retest_scale_row R.toRetestCoordinates i free (dependent i free)).1.trans (inserted _)
  · intro r r' old new
    exact ⟨(retest_primaryLead R 0 old new).1, (retest_primary_clock R 0 old new).1.trans (inserted _)⟩

variable {hmodel : IsAdditiveModel model} {A : PrimitiveFlagMap model D}
  {A' : PrimitiveFlagMap model D'} {node : Fin m ↪o Fin M}

/-- The two inner clocks have the same kind. -/
theorem AdditiveRows.inner_cases (rows : AdditiveRows hmodel A A' node) :
    (∃ v v', A.clockExpression 0 = .ordinary v ∧ A'.clockExpression 0 = .ordinary v') ∨
      ∃ r r', A.clockExpression 0 = .primary r ∧ A'.clockExpression 0 = .primary r' := by
  rcases old : A.clockExpression 0 with r | v
  · obtain ⟨r', new⟩ := rows.kind.mp ⟨r, old⟩
    exact Or.inr ⟨r, r', rfl, new⟩
  · rcases new : A'.clockExpression 0 with r' | v'
    · obtain ⟨r, bad⟩ := rows.kind.mpr ⟨r', new⟩
      rw [old] at bad
      cases bad
    · exact Or.inl ⟨v, v', rfl, rfl⟩

theorem AdditiveRows.outerRow (rows : AdditiveRows hmodel A A' node) :
    F'.coefficient (additiveOuterLeadNode hmodel A') =
      extendRow node (F.coefficient (additiveOuterLeadNode hmodel A)) := by
  rw [rows.lead]
  exact rows.row _ (primaryLead_not_free_local _)

theorem AdditiveRows.innerRow (rows : AdditiveRows hmodel A A' node) {r : Fin A.primaryCount}
    {r' : Fin A'.primaryCount} (old : A.clockExpression 0 = .primary r)
    (new : A'.clockExpression 0 = .primary r') :
    F'.coefficient (primaryLead (A'.primary r')) =
      extendRow node (F.coefficient (primaryLead (A.primary r))) := by
  rw [(rows.inner r r' old new).1]
  exact rows.row _ (primaryLead_not_free_local _)

/-- A node with a nonzero outer clock coefficient is dependent. -/
theorem outer_used_dependent {u : Fin m}
    (used : (A.primary (additiveOuterPrimaryIndex hmodel A)).coefficient u ≠ 0) :
    u ∉ range F.freeNode :=
  (A.primary (additiveOuterPrimaryIndex hmodel A)).primary_logs u used

/-- A node in the row of the outer leading node is dependent. -/
theorem outerRow_used_dependent {u : Fin m}
    (used : F.coefficient (additiveOuterLeadNode hmodel A) u ≠ 0) : u ∉ range F.freeNode :=
  (A.primary (additiveOuterPrimaryIndex hmodel A)).polynomial_logs _
    (additiveOuterLeadCoeff_pos hmodel A).ne' u used

/-- A node in the row of the inner leading node is dependent. -/
theorem innerRow_used_dependent {r : Fin A.primaryCount} {u : Fin m}
    (used : F.coefficient (primaryLead (A.primary r)) u ≠ 0) : u ∉ range F.freeNode :=
  (A.primary r).polynomial_logs _ (Classical.choose_spec (A.primary r).positive_leading).1.ne' u used

/-- The scalar slots have the extended exponents. -/
theorem additiveGeomScalarExp_retest (rows : AdditiveRows hmodel A A' node)
    (X : AdditiveChargeData K model) (idx : ℕ) :
    additiveGeomScalarExp hmodel X A' idx = extendRow node (additiveGeomScalarExp hmodel X A idx) := by
  have outer := rows.outerRow
  rcases rows.inner_cases with ⟨v, v', old, new⟩ | ⟨r, r', old, new⟩
  · unfold additiveGeomScalarExp
    simp only [old, new, outer]
    rcases idx with _ | _ | _ | _ | idx <;> simp only [map_smul]
  · have inner := rows.innerRow old new
    unfold additiveGeomScalarExp
    simp only [old, new, outer, inner]
    rcases idx with _ | _ | _ | _ | idx <;> simp only [map_smul, map_sub]

/-- The block slots of the retained nodes have the extended exponents. -/
theorem additiveGeomBlockExp_retest (rows : AdditiveRows hmodel A A' node)
    (X : AdditiveChargeData K model) (blk : ℕ) (u : Fin m) :
    additiveGeomBlockExp hmodel X A' blk (node u) =
      extendRow node (additiveGeomBlockExp hmodel X A blk u) := by
  classical
  have outer := rows.row _ (primaryLead_not_free_local
    (A.primary (additiveOuterPrimaryIndex hmodel A)))
  change F'.coefficient (node (additiveOuterLeadNode hmodel A)) =
    extendRow node (F.coefficient (additiveOuterLeadNode hmodel A)) at outer
  have clock := rows.outer
  have used₁ (h : (A.primary (additiveOuterPrimaryIndex hmodel A)).coefficient u ≠ 0) :=
    rows.row u (outer_used_dependent h)
  have used₂ (h : F.coefficient (additiveOuterLeadNode hmodel A) u ≠ 0) :=
    rows.row u (outerRow_used_dependent h)
  rcases rows.inner_cases with ⟨v, v', old, new⟩ | ⟨r, r', old, new⟩
  · unfold additiveGeomBlockExp
    simp only [old, new, outer, clock, rows.lead, extendRow_old, node.lt_iff_lt]
    split_ifs <;> first
      | rfl
      | rw [used₁ (And.right ‹_›), map_sub]
      | rw [used₂ ‹_›, map_sub, map_smul]
  · have inner := rows.row _ (primaryLead_not_free_local (A.primary r))
    obtain ⟨lead, row⟩ := rows.inner r r' old new
    have used₃ (h : (A.primary r).coefficient u ≠ 0) := rows.row u ((A.primary r).primary_logs u h)
    have used₄ (h : F.coefficient (primaryLead (A.primary r)) u ≠ 0) :=
      rows.row u (innerRow_used_dependent h)
    have used₅ (h : F.coefficient (additiveOuterLeadNode hmodel A) u -
        F.coefficient (primaryLead (A.primary r)) u ≠ 0) :
        F'.coefficient (node u) = extendRow node (F.coefficient u) := by
      by_cases zero : F.coefficient (additiveOuterLeadNode hmodel A) u = 0
      · refine used₄ fun other => h ?_
        rw [zero, other, sub_zero]
      · exact used₂ zero
    unfold additiveGeomBlockExp
    simp only [old, new, outer, clock, inner, row, lead, rows.lead, extendRow_old, node.lt_iff_lt]
    split_ifs <;> first
      | rfl
      | rw [used₁ (And.right ‹_›), map_sub]
      | rw [used₃ (And.right ‹_›), map_sub]
      | rw [used₂ ‹_›, map_sub, map_smul]
      | rw [used₄ ‹_›, map_sub, map_smul]
      | rw [used₅ ‹_›, map_sub, map_smul, map_sub]

/-- The block slots of an inserted node have the exponent of the outer
leading row. -/
theorem additiveGeomBlockExp_fresh (rows : AdditiveRows hmodel A A' node)
    (X : AdditiveChargeData K model) (blk : ℕ) (u : Fin M) (fresh : u ∉ range node) :
    additiveGeomBlockExp hmodel X A' blk u =
      extendRow node (F.coefficient (additiveOuterLeadNode hmodel A)) := by
  classical
  have outer := rows.outerRow
  have clock := rows.outer
  rcases rows.inner_cases with ⟨v, v', old, new⟩ | ⟨r, r', old, new⟩
  · unfold additiveGeomBlockExp
    simp only [new, outer, clock, extendRow_new node _ u fresh]
    simp
  · have inner := rows.innerRow old new
    obtain ⟨lead, row⟩ := rows.inner r r' old new
    unfold additiveGeomBlockExp
    simp only [new, outer, clock, inner, row, extendRow_new node _ u fresh]
    simp

/-- The retained slots have the extended exponents. -/
theorem additiveGeomExponent_retest (rows : AdditiveRows hmodel A A' node)
    (X : AdditiveChargeData K model) (t : Fin (5 + 6 * m)) :
    additiveGeomExponent hmodel X A' (additiveRetainedSlots node t) =
      extendRow node (additiveGeomExponent hmodel X A t) := by
  rcases additiveSlot_cases t with ⟨s, rfl⟩ | ⟨blk, u, rfl⟩
  · rw [additiveRetainedSlots_scalar, additiveGeomExponent_slotScalar hmodel X A' _ s.isLt,
      additiveGeomExponent_slotScalar hmodel X A _ s.isLt]
    exact additiveGeomScalarExp_retest rows X s.val
  · rw [additiveRetainedSlots_block, additiveGeomExponent_slotBlock, additiveGeomExponent_slotBlock]
    exact additiveGeomBlockExp_retest rows X blk.val u

/-- The exponents of the refined geometry are the extended old exponents. -/
theorem additiveGeomExponent_range (rows : AdditiveRows hmodel A A' node)
    (X : AdditiveChargeData K model) :
    range (additiveGeomExponent hmodel X A') = extendRow node '' range (additiveGeomExponent hmodel X A) := by
  ext v
  constructor
  · rintro ⟨t, rfl⟩
    by_cases kept : t ∈ range (additiveRetainedSlots node)
    · obtain ⟨s, rfl⟩ := kept
      exact ⟨_, ⟨s, rfl⟩, (additiveGeomExponent_retest rows X s).symm⟩
    · obtain ⟨blk, u, fresh, rfl⟩ := additiveSlot_fresh node kept
      refine ⟨_, ⟨slotZiInv m, rfl⟩, ?_⟩
      rw [additiveGeomExponent_slotBlock, additiveGeomBlockExp_fresh rows X _ u fresh]
      rfl
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨_, additiveGeomExponent_retest rows X t⟩

#print axioms AdditiveRows.of_retest
#print axioms additiveGeomExponent_retest
#print axioms additiveGeomExponent_range

end Hilbert16.AdditiveA
