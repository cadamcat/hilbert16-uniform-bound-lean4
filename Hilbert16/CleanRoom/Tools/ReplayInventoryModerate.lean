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
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScanPositions
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CalibratedChargeTransport
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedTables
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.DirectFactorInventory
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.RaisedRetestedAdmission
import Hilbert16.CleanRoom.Tools.ReplayedMemberCharges
import Hilbert16.CleanRoom.Tools.ReplayedPrefixCharges
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetestCollectedStores
import Hilbert16.CleanRoom.Tools.RetestLiteralFactors
import Hilbert16.CleanRoom.Tools.StagedPairedReplay
import Hilbert16.CleanRoom.Tools.TraceBlockLift
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The inventory of a raised replay, moderate where the old one is carried

A factor moderate in a scale along the hits of one chart stays moderate, on the
node map, at the hits of a later chart whose retained scales are the old ones at
the matched anchors. A block replayed one change for each change, raised, with
the operation of the block and that of the replay paired at every position by a
running comparison with the node map, closed through its stage before every
store, has at every replayed store the collected store of the old one on the
node map, and at every replayed width the old width on the node map. So once
every old factor, carried on the node map, is moderate at the hits of a later
chart, so is every factor of the replay.
Source: `05-elimination.tex:69–83,118–131,233–289,636–673,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A moderate factor stays moderate on a node map at matched anchors. -/
theorem Factors.moderate.transport {m M : ℕ} (q : Fin m ↪o Fin M) {γ : Space m} {sc : ℕ → Space m}
    {sc' : ℕ → Space M} {ρ : ℕ → ℝ} {σ : ℕ → ℕ} (h : Factors.moderate γ sc ρ)
    (hσ : Tendsto σ atTop atTop) (same : ∀ᶠ a in atTop, ∀ i, sc' a (q i) = sc (σ a) i) :
    Factors.moderate (extendScaleCoefficient q γ) sc' (ρ ∘ σ) := by
  obtain ⟨N, ev⟩ := h
  refine ⟨N, ?_⟩
  filter_upwards [hσ.eventually ev, same] with a old hs
  have eq : (∑ j, extendScaleCoefficient q γ j * sc' a j) = ∑ i, γ i * sc (σ a) i := by
    rw [extendScaleCoefficient_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hs i]
  show (ρ (σ a)) ^ N ≤ Real.exp (-(∑ j, extendScaleCoefficient q γ j * sc' a j)) ∧
    (ρ (σ a)) ^ N ≤ (Real.exp (-(∑ j, extendScaleCoefficient q γ j * sc' a j)))⁻¹
  rw [eq]
  exact old

private theorem raised_prefix_length {m k M K e δ : ℕ} {f : Fin k ↪o Fin K}
    {cs : List (Change m k)} {ds : List (Change M K)}
    (pairs : List.Forall₂ (RaisedReplay source e δ f) cs ds) (j : ℕ) :
    ((cs.take j).flatMap Change.instructions).length = ((ds.take j).flatMap Change.instructions).length := by
  induction pairs generalizing j with
  | nil => simp
  | cons h _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.take_succ_cons,List.flatMap_cons,List.length_append,ih j,h.1.1.length_eq]

private theorem raised_drop_flatMap_take {α β : Type} (f : α → List β) (xs : List α) (j : ℕ) :
    (xs.flatMap f).drop ((xs.take j).flatMap f).length = (xs.drop j).flatMap f := by
  have split : xs.flatMap f = (xs.take j).flatMap f ++ (xs.drop j).flatMap f := by
    rw [← List.flatMap_append,List.take_append_drop]
  exact (congrArg (fun l => l.drop ((xs.take j).flatMap f).length) split).trans List.drop_left

private theorem raised_each_literal {m k M K e δ : ℕ} {f : Fin k ↪o Fin K}
    {cs : List (Change m k)} {ds : List (Change M K)}
    (pairs : List.Forall₂ (RaisedReplay source e δ f) cs ds) (g : Fin m ↪o Fin M)
    (literal : List.Forall₂ (fun i j => j.literalExponents M = (i.literalExponents m).map (extendScaleCoefficient g))
      (cs.flatMap Change.instructions) (ds.flatMap Change.instructions))
    {j : ℕ} {c : Change m k} {d : Change M K} (old : cs[j]? = some c) (new : ds[j]? = some d) :
    List.Forall₂ (fun i j => j.literalExponents M = (i.literalExponents m).map (extendScaleCoefficient g))
      c.instructions d.instructions := by
  obtain ⟨hl,rfl⟩ := List.getElem?_eq_some_iff.mp old
  obtain ⟨hr,rfl⟩ := List.getElem?_eq_some_iff.mp new
  have tail := List.forall₂_drop ((cs.take j).flatMap Change.instructions).length literal
  conv at tail => rhs; rw [raised_prefix_length pairs j]
  rw [raised_drop_flatMap_take,raised_drop_flatMap_take,List.drop_eq_getElem_cons hl,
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
/-- The factors of a raised replay are moderate at the hits of a later chart
once the old factors, carried on the node map, are. -/
theorem replay_inventory_moderate_at {flag : Retention.StoreFlag} {X I V J K : Endpoint source} (B : Segment X I V) (C : Segment X J K)
    (p : Retention I J) {e δ : ℕ}
    (pairs : List.Forall₂ (RaisedReplay source e δ p.free) B.changes C.changes)
    (positions : ∀ (t : ℕ) (x y : Instruction), (V.instructions.drop I.path.length)[t]? = some x →
      (K.instructions.drop J.path.length)[t]? = some y →
      ∃ (U W : Endpoint source) (g : Retention U W), U = V.atStep (I.path.length + t) ∧
        W = K.atStep (J.path.length + t) ∧ HEq g.node p.node ∧ g.step x y ∧
        (x.Staged → ∃ (s : ℕ → ℕ) (strict : Bool), g.ClosedThrough s strict))
    {L H : ℕ} {G' : FlagSignature L H} (A : FlagSequence G')
    (pt : ℕ → Space (J.n + J.k)) (hm : J.m = L)
    (scales : ∀ i j, J.field.scale (pt i) j = A.scale i (Fin.cast hm j)) {θ : ℕ → ℝ}
    (transport : ∀ ν ∈ Factors.inventory I.F I.instructions B.changes,
      Factors.moderate (extendScaleCoefficient p.node ν)
        (fun a => J.field.scale (pt a)) θ) :
    ∀ γ ∈ Factors.inventory J.F J.instructions C.changes,
      Factors.moderate γ (fun a => J.field.scale (pt a)) θ := by
  have lenI : I.instructions.length = I.path.length := List.length_map _
  have lenJ : J.instructions.length = J.path.length := List.length_map _
  have oldList : V.instructions.drop I.path.length = B.changes.flatMap Change.instructions := by
    rw [← B.expands, ← lenI, List.drop_left]
  have newList : K.instructions.drop J.path.length = C.changes.flatMap Change.instructions := by
    rw [← C.expands, ← lenJ, List.drop_left]
  have lenFlat : (B.changes.flatMap Change.instructions).length =
      (C.changes.flatMap Change.instructions).length := by
    have h := raised_prefix_length pairs B.changes.length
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
  -- the stores of the replay
  have storePart : ∀ γ ∈ Factors.scan J.F J.instructions (C.changes.flatMap Change.instructions),
      Factors.moderate γ (fun a => J.field.scale (pt a)) θ := by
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
    obtain ⟨s, strict, cl⟩ := staged xs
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
          (fun a => J.field.scale (pt a)) θ := by
      intro ν used
      rw [← B.expands] at read used
      have before : I.instructions.length ≤ I.path.length + t := by omega
      exact transport ν (Factors.scan_inventory _ _ (Factors.charge_at _ _ _ before read used))
    exact Factors.charge_of_collected_retest p.node _ _ x y compare A hm _ _ scales sourcePaid γ factor
  -- the widths of the replay
  have widthPart : ∀ c ∈ C.changes, ∀ γ ∈ Factors.widthCosts J.F c,
      Factors.moderate γ (fun a => J.field.scale (pt a)) θ := by
    intro c mem γ seen
    obtain ⟨j,hj,atj⟩ := List.mem_iff_getElem.mp mem
    have read : C.changes[j]? = some c := (List.getElem?_eq_getElem hj).trans (congrArg some atj)
    have old := pairs.length_eq.symm ▸ hj
    let c₀ := B.changes[j]'old
    have oldAt : B.changes[j]? = some c₀ := List.getElem?_eq_getElem old
    have pair : RaisedReplay source e δ p.free c₀ c := atj ▸ (List.forall₂_iff_get.mp pairs).2 j old hj
    have literal := raised_each_literal pairs p.node lit oldAt read
    have nonStruct : ¬ c.Structural := by
      intro hs
      cases c <;> simp only [Factors.widthCosts,List.not_mem_nil] at seen <;> exact hs
    have oldNon : ¬ c₀.Structural := fun h => nonStruct (pair.1.2.2.2.1.mp h)
    obtain ⟨e₀,pr₀,costs₀⟩ := Change.widthCosts_of_nonstructural I.F c₀ oldNon
    obtain ⟨e',pr,costs⟩ := Change.widthCosts_of_nonstructural J.F c nonStruct
    have lifted := principal_of_literal p.node literal
    change c.principal = c₀.principal.map (extendScaleCoefficient p.node) at lifted
    rw [pr,pr₀,Option.map_some] at lifted
    have he : e' = extendScaleCoefficient p.node e₀ := Option.some.inj lifted
    have oldPaid : e₀ ∈ Factors.inventory I.F I.instructions B.changes := by
      apply (Factors.mem_inventory_iff _ _ _).mpr
      refine ⟨j,c₀,oldAt,?_⟩
      unfold Factors.change
      rw [costs₀]
      exact List.mem_append_left _ List.mem_cons_self
    have principal := transport e₀ oldPaid
    rw [← he] at principal
    rw [costs] at seen
    change γ ∈ e' :: Factors.rows J.F e' at seen
    rcases List.mem_cons.mp seen with rfl | row
    · exact principal
    · exact principal.rows A hm scales row
  intro γ member
  rcases Factors.inventory_width_or_store _ _ member with wd | store
  · obtain ⟨c,mem,w⟩ := List.mem_flatMap.mp wd
    exact widthPart c mem γ w
  · exact storePart γ store

/-- The same at the hits of a later segment. -/
theorem replay_inventory_moderate {flag : Retention.StoreFlag} {X I V J K Z : Endpoint source} (B : Segment X I V) (C : Segment X J K)
    (p : Retention I J) {e δ : ℕ}
    (pairs : List.Forall₂ (RaisedReplay source e δ p.free) B.changes C.changes)
    (positions : ∀ (t : ℕ) (x y : Instruction), (V.instructions.drop I.path.length)[t]? = some x →
      (K.instructions.drop J.path.length)[t]? = some y →
      ∃ (U W : Endpoint source) (g : Retention U W), U = V.atStep (I.path.length + t) ∧
        W = K.atStep (J.path.length + t) ∧ HEq g.node p.node ∧ g.step x y ∧
        (x.Staged → ∃ (s : ℕ → ℕ) (strict : Bool), g.ClosedThrough s strict))
    (Q : Segment X J Z) {θ : ℕ → ℝ}
    (transport : ∀ ν ∈ Factors.inventory I.F I.instructions B.changes,
      Factors.moderate (extendScaleCoefficient p.node ν)
        (fun a => J.field.scale (Q.atStart (Z.anchors.point a))) θ) :
    ∀ γ ∈ Factors.inventory J.F J.instructions C.changes,
      Factors.moderate γ (fun a => J.field.scale (Q.atStart (Z.anchors.point a))) θ := by
  obtain ⟨hm, scales⟩ := Q.earlier.scale_positions
  exact B.replay_inventory_moderate_at C p pairs positions Z.anchors.flag (fun a => Q.atStart (Z.anchors.point a)) hm
    scales transport

end Segment

#print axioms Factors.moderate.transport
#print axioms Segment.replay_inventory_moderate_at
#print axioms Segment.replay_inventory_moderate

end Hilbert16.CleanRoom
