import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargeRows
import Hilbert16.CleanRoom.ChargeScan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScanPositions
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CalibratedChargeTransport
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedTables
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.DirectFactorInventory
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.MixedRecordChargeScale
import Hilbert16.CleanRoom.Tools.ReplayedMemberStaged
import Hilbert16.CleanRoom.Tools.ReplayedPrefixCharges
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetestCollectedStores
import Hilbert16.CleanRoom.Tools.RetestLiteralFactors
import Hilbert16.CleanRoom.Tools.StagedPairedReplay
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The charges of a replayed member

A block replayed one change for each change, with the operation of the block
and that of the member paired at every position by a running comparison with the
node map of the realization, closed through its stage before every store, has at
every replayed store the collected store of the old one on the node map, and at
every replayed width the old width on the node map. The charges of the block are
moderate at its hits, and the retained scales at the hits of the member, read
after a final selection and cut, are the old scales there. So the charges of the
member are moderate at its hits in the width of the block along its clock.
Source: `05-elimination.tex:69–83,118–131,233–289,636–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A collected store relation on one node map is the same relation on any
heterogeneously equal node map. -/
theorem Factors.collectedStore_transport {a a' b' c : ℕ} (ha : a = a') (hb : b' = c)
    {e : Fin a ↪o Fin b'} {e' : Fin a' ↪o Fin c} (he : HEq e e') {old new : List Instruction}
    {x y : Instruction}
    (h : Factors.collectedStore b' new y = (Factors.collectedStore a old x).map (extendScaleCoefficient e)) :
    Factors.collectedStore c new y = (Factors.collectedStore a' old x).map (extendScaleCoefficient e') := by
  subst ha
  subst hb
  obtain rfl := eq_of_heq he
  exact h

private theorem staged_drop_flatMap_take {α β : Type} (f : α → List β) (xs : List α) (j : ℕ) :
    (xs.flatMap f).drop ((xs.take j).flatMap f).length = (xs.drop j).flatMap f := by
  have split : xs.flatMap f = (xs.take j).flatMap f ++ (xs.drop j).flatMap f := by
    rw [← List.flatMap_append,List.take_append_drop]
  exact (congrArg (fun l => l.drop ((xs.take j).flatMap f).length) split).trans List.drop_left

private theorem staged_prefix_length {m k M K e : ℕ} {f : Fin k ↪o Fin K}
    {cs : List (Change m k)} {ds : List (Change M K)}
    (pairs : List.Forall₂ (LiftedReplay source e f) cs ds) (j : ℕ) :
    ((cs.take j).flatMap Change.instructions).length = ((ds.take j).flatMap Change.instructions).length := by
  induction pairs generalizing j with
  | nil => simp
  | cons h _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.take_succ_cons,List.flatMap_cons,List.length_append,ih j,h.1.1.length_eq]

private theorem staged_each_literal {m k M K e : ℕ} {f : Fin k ↪o Fin K}
    {cs : List (Change m k)} {ds : List (Change M K)}
    (pairs : List.Forall₂ (LiftedReplay source e f) cs ds) (g : Fin m ↪o Fin M)
    (literal : List.Forall₂ (fun i j => j.literalExponents M = (i.literalExponents m).map (extendScaleCoefficient g))
      (cs.flatMap Change.instructions) (ds.flatMap Change.instructions))
    {j : ℕ} {c : Change m k} {d : Change M K} (old : cs[j]? = some c) (new : ds[j]? = some d) :
    List.Forall₂ (fun i j => j.literalExponents M = (i.literalExponents m).map (extendScaleCoefficient g))
      c.instructions d.instructions := by
  obtain ⟨hl,rfl⟩ := List.getElem?_eq_some_iff.mp old
  obtain ⟨hr,rfl⟩ := List.getElem?_eq_some_iff.mp new
  have tail := List.forall₂_drop ((cs.take j).flatMap Change.instructions).length literal
  conv at tail => rhs; rw [staged_prefix_length pairs j]
  rw [staged_drop_flatMap_take,staged_drop_flatMap_take,List.drop_eq_getElem_cons hl,
    List.drop_eq_getElem_cons hr,List.flatMap_cons,List.flatMap_cons] at tail
  have len : (cs[j]'hl).instructions.length = (ds[j]'hr).instructions.length :=
    ((List.forall₂_iff_get.mp pairs).2 j hl hr).1.1.length_eq
  have head := List.forall₂_take (cs[j]'hl).instructions.length tail
  rw [List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl] at head
  conv at head => rhs; rw [len,List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl]
  exact head

namespace Segment

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The charges of a member which replays a block with paired operations and
then selects and cuts are moderate at its hits, given those of the block, in the
width of the block along the clock of the member. -/
theorem replayed_charges {X I V J K E : Endpoint source} (B : Segment X I V) (C : Segment X J K)
    (S : Segment V K E) (p : Retention I J) (ins : S.retention.sameInsertion p) (hitsS : S.Hits)
    (pairs : List.Forall₂ (LiftedReplay source (K.n - V.n) p.free) B.changes C.changes)
    (positions : ∀ (t : ℕ) (x y : Instruction), (V.instructions.drop I.path.length)[t]? = some x →
      (K.instructions.drop J.path.length)[t]? = some y →
      ∃ (U W : Endpoint source) (g : Retention U W), U = V.atStep (I.path.length + t) ∧
        W = K.atStep (J.path.length + t) ∧ HEq g.node p.node ∧ g.step x y ∧
        (x.Staged → ∃ s, g.ClosedThrough s true))
    (cut : ∃ (O : Set (Space K.n)) (F : Set (Space K.k)), S.changes = [.select, .narrow O F])
    {ρ η : ℕ → ℝ} (charged : B.chargesAtHits ρ)
    (width : ∀ a, B.hitScale ρ (S.index a) = (C.extend S.suffix).hitScale η a) :
    (C.extend S.suffix).chargesAtHits η := by
  have scaleB : B.hitScale ρ ∘ S.index = (C.extend S.suffix).hitScale η := funext width
  have lenI : I.instructions.length = I.path.length := List.length_map _
  have lenJ : J.instructions.length = J.path.length := List.length_map _
  have oldList : V.instructions.drop I.path.length = B.changes.flatMap Change.instructions := by
    rw [← B.expands, ← lenI, List.drop_left]
  have newList : K.instructions.drop J.path.length = C.changes.flatMap Change.instructions := by
    rw [← C.expands, ← lenJ, List.drop_left]
  have lenFlat : (B.changes.flatMap Change.instructions).length =
      (C.changes.flatMap Change.instructions).length := by
    have h := staged_prefix_length pairs B.changes.length
    rwa [List.take_of_length_le le_rfl, List.take_of_length_le (le_of_eq pairs.length_eq.symm)] at h
  have oldArity (l : ℕ) : (V.atStep l).m = I.m :=
    (V.atStep_earlier l).current.choose.symm.trans B.earlier.current.choose
  have newArity (l : ℕ) : (K.atStep l).m = J.m :=
    (K.atStep_earlier l).current.choose.symm.trans C.earlier.current.choose
  -- the literal factors of the paired operations
  have lit : List.Forall₂ (fun i j => j.literalExponents J.m =
      (i.literalExponents I.m).map (extendScaleCoefficient p.node))
      (B.changes.flatMap Change.instructions) (C.changes.flatMap Change.instructions) := by
    refine List.forall₂_iff_get.mpr ⟨lenFlat, ?_⟩
    intro t h₁ h₂
    have hx : (V.instructions.drop I.path.length)[t]? =
        some ((B.changes.flatMap Change.instructions).get ⟨t, h₁⟩) := by
      rw [oldList, List.get_eq_getElem]
      exact List.getElem?_eq_getElem h₁
    have hy : (K.instructions.drop J.path.length)[t]? =
        some ((C.changes.flatMap Change.instructions).get ⟨t, h₂⟩) := by
      rw [newList, List.get_eq_getElem]
      exact List.getElem?_eq_getElem h₂
    obtain ⟨U, W, g, hU, hW, node, step, _⟩ := positions t _ _ hx hy
    subst hU hW
    exact step.literals_cast (oldArity _) (newArity _) p.node node
  -- the stores of the member
  have storePart : ∀ γ ∈ Factors.scan J.F J.instructions (C.changes.flatMap Change.instructions),
      Factors.moderate γ (fun a => J.field.scale ((C.extend S.suffix).atStart (E.anchors.point a)))
        (B.hitScale ρ ∘ S.index) := by
    intro γ store
    obtain ⟨j, y, lower, get, factor⟩ := Factors.scan_position store
    rw [C.expands] at get factor
    obtain ⟨t, rfl⟩ : ∃ t, j = J.path.length + t := ⟨j - J.path.length, by omega⟩
    have hy : (K.instructions.drop J.path.length)[t]? = some y := by
      rw [List.getElem?_drop]
      exact get
    have ht : t < (B.changes.flatMap Change.instructions).length := by
      rw [lenFlat, ← newList]
      exact (List.getElem?_eq_some_iff.mp hy).1
    have hx : (V.instructions.drop I.path.length)[t]? =
        some ((B.changes.flatMap Change.instructions)[t]'ht) := by
      rw [oldList]
      exact List.getElem?_eq_getElem ht
    set x := (B.changes.flatMap Change.instructions)[t]'ht with hxdef
    obtain ⟨U, W, g, hU, hW, node, step, staged⟩ := positions t x y hx hy
    subst hU hW
    have xs : x.Staged := by
      rcases step with ⟨f,hf,rfl⟩ | ⟨_,_,_,_,hf,rfl,_⟩ | ⟨_,_,hf,rfl⟩ |
        ⟨_,_,_,_,hf,rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,_,hf,rfl,_⟩ |
        ⟨_,_,_,_,hf,rfl,_,_⟩ | ⟨hf,rfl⟩ | ⟨hf,rfl⟩
      · rw [hf]; exact True.intro
      all_goals simp [Factors.charge] at factor
    obtain ⟨s, cl⟩ := staged xs
    have tables := Retention.Closed.tables cl.closed
    have collected := step.collected_slots _ _ tables
    have hUi : (V.atStep (I.path.length + t)).instructions = V.instructions.take (I.path.length + t) := by
      apply Endpoint.atStep_instructions
      have := (List.getElem?_eq_some_iff.mp hx).1
      simp only [List.length_drop, Endpoint.instructions, List.length_map] at this
      omega
    have hWi : (K.atStep (J.path.length + t)).instructions = K.instructions.take (J.path.length + t) := by
      apply Endpoint.atStep_instructions
      have := (List.getElem?_eq_some_iff.mp hy).1
      simp only [List.length_drop, Endpoint.instructions, List.length_map] at this
      omega
    rw [hUi, hWi] at collected
    have compare := Factors.collectedStore_transport (oldArity _) (newArity _) node collected
    have read : V.instructions[I.path.length + t]? = some x := by
      rw [List.getElem?_drop] at hx
      exact hx
    have sourcePaid : ∀ ν ∈ Factors.charge I.F (V.instructions.take (I.path.length + t)) x,
        Factors.moderate (extendScaleCoefficient p.node ν)
          (fun a => J.field.scale ((C.extend S.suffix).atStart (E.anchors.point a))) (B.hitScale ρ ∘ S.index) := by
      intro ν used
      rw [← B.expands] at read used
      have before : I.instructions.length ≤ I.path.length + t := by omega
      exact B.mixed_record_charge_at_hits C S p ins hitsS ν
        (charged ν (Factors.scan_inventory _ _ (Factors.charge_at _ _ _ before read used)))
    obtain ⟨hm, scales⟩ := (C.extend S.suffix).earlier.scale_positions
    exact Factors.charge_of_collected_retest p.node _ _ x y compare E.anchors.flag hm _ _ scales sourcePaid γ factor
  -- the widths of the member
  have widthPart : ∀ c ∈ C.changes, ∀ γ ∈ Factors.widthCosts J.F c,
      Factors.moderate γ (fun a => J.field.scale ((C.extend S.suffix).atStart (E.anchors.point a)))
        (B.hitScale ρ ∘ S.index) := by
    intro c mem γ seen
    obtain ⟨j,hj,atj⟩ := List.mem_iff_getElem.mp mem
    have read : C.changes[j]? = some c := (List.getElem?_eq_getElem hj).trans (congrArg some atj)
    have old := pairs.length_eq.symm ▸ hj
    let c₀ := B.changes[j]'old
    have oldAt : B.changes[j]? = some c₀ := List.getElem?_eq_getElem old
    have pair : LiftedReplay source (K.n-V.n) p.free c₀ c := atj ▸ (List.forall₂_iff_get.mp pairs).2 j old hj
    have literal := staged_each_literal pairs p.node lit oldAt read
    have nonStruct : ¬ c.Structural := by
      intro hs
      cases c <;> simp only [Factors.widthCosts,List.not_mem_nil] at seen <;> exact hs
    have oldNon : ¬ c₀.Structural := fun h => nonStruct (pair.1.2.2.2.1.mp h)
    obtain ⟨e₀,pr₀,costs₀⟩ := Change.widthCosts_of_nonstructural I.F c₀ oldNon
    obtain ⟨e,pr,costs⟩ := Change.widthCosts_of_nonstructural J.F c nonStruct
    have lifted := principal_of_literal p.node literal
    change c.principal = c₀.principal.map (extendScaleCoefficient p.node) at lifted
    rw [pr,pr₀,Option.map_some] at lifted
    have he : e = extendScaleCoefficient p.node e₀ := Option.some.inj lifted
    have oldPaid : e₀ ∈ Factors.inventory I.F I.instructions B.changes := by
      apply (Factors.mem_inventory_iff _ _ _).mpr
      refine ⟨j,c₀,oldAt,?_⟩
      unfold Factors.change
      rw [costs₀]
      exact List.mem_append_left _ List.mem_cons_self
    have principal := B.mixed_record_charge_at_hits C S p ins hitsS e₀ (charged e₀ oldPaid)
    rw [← he] at principal
    rw [costs] at seen
    change γ ∈ e :: Factors.rows J.F e at seen
    rcases List.mem_cons.mp seen with rfl | row
    · exact principal
    · obtain ⟨hm,scales⟩ := (C.extend S.suffix).earlier.scale_positions
      exact principal.rows E.anchors.flag hm scales row
  have oldPart : ∀ γ ∈ Factors.inventory J.F J.instructions C.changes,
      Factors.moderate γ (fun a => J.field.scale ((C.extend S.suffix).atStart (E.anchors.point a)))
        ((C.extend S.suffix).hitScale η) := by
    intro γ member
    rw [← scaleB]
    rcases Factors.inventory_width_or_store _ _ member with wd | store
    · obtain ⟨c,mem,w⟩ := List.mem_flatMap.mp wd
      exact widthPart c mem γ w
    · exact storePart γ store
  -- the final selection and cut carry no charge
  have inj : Function.Injective (K.indexAt E S.earlier) := (Endpoint.indexAt_strictMono S.earlier).injective
  let τ : ℕ → ℝ := fun c => (C.extend S.suffix).hitScale η (Function.invFun (K.indexAt E S.earlier) c)
  have lowerWidth : ∀ a, S.hitScale τ a = (C.extend S.suffix).hitScale η a := fun a => by
    show τ (K.indexAt E S.earlier a) = _
    simp only [τ, Function.leftInverse_invFun inj a]
  have cutCharges : S.chargesAtHits τ := by
    obtain ⟨O, F, hS⟩ := cut
    intro γ mem
    rw [hS] at mem
    have empty : Factors.inventory K.F K.instructions [Change.select, Change.narrow O F] = [] := rfl
    rw [empty] at mem
    exact absurd mem List.not_mem_nil
  exact Segment.chargesAtHits_of_replayed_parts C S oldPart cutCharges lowerWidth

end Segment

#print axioms Factors.collectedStore_transport
#print axioms Segment.replayed_charges

end Hilbert16.CleanRoom
