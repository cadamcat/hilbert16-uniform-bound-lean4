import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargeRows
import Hilbert16.CleanRoom.ChargeScan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedThicknessMember
import Hilbert16.CleanRoom.Tools.AnchoredChargeCompose
import Hilbert16.CleanRoom.Tools.CompletedFloorScales
import Hilbert16.CleanRoom.Tools.InventoryProfile
import Hilbert16.CleanRoom.Tools.QuietPreludeCompose
import Hilbert16.CleanRoom.Tools.SingleThicknessCharges
import Hilbert16.CleanRoom.Tools.SingleThicknessInputMap
import Hilbert16.Retest.PrefixSupport
/-! # The matched prefix continued by a quiet tail

A matched prefix of a thickness stays matched when it is continued at its
own end by a plain exact hit which only stores scalars and selects anchors:
the retention, the clock and the shape do not change, the anchors stay
kept, and the profile of the inventory of the continuation agrees with it
when the charges of the tail are paid on the clock of the prefix. The unit
of a moderate width pays the charges of its own store.
Source: `05-elimination.tex:264–281,408–423,653–673,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Two consecutive quiet preludes form one quiet prelude. -/
theorem Segment.QuietPrelude.trans {X J E : Endpoint source} {C : Segment X J E} {s f f' : ℕ}
    (h : C.QuietPrelude s f) (h' : C.QuietPrelude f f') : C.QuietPrelude s f' := by
  refine ⟨h.1.trans h'.1,h'.2.1,?_⟩
  intro c hc
  have split : f' - s = (f - s) + (f' - f) := by
    have := h.1
    have := h'.1
    omega
  have shift : (C.changes.drop s).drop (f - s) = C.changes.drop f := by
    rw [List.drop_drop]
    congr 1
    have := h.1
    omega
  rw [split,List.take_add,shift] at hc
  rcases List.mem_append.mp hc with mem | mem
  · exact h.2.2 c mem
  · exact h'.2.2 c mem

set_option backward.isDefEq.respectTransparency false in
/-- A store of the unit of a moderate width followed by one selection has
exactly the collected charges of the stored unit on the retained clock. -/
theorem Segment.width_unit_store_select_charges {U E : Endpoint source} (S : Segment U U E)
    (v : StageWidth U) (plain : S.Plain) (hits : S.Hits) (steps : S.changes = [.store v.unit,.select])
    (moderate : v.moderateUnit U) (ρ : ℕ → ℝ)
    (same : ∀ᶠ a in atTop, ρ a = v.current U (U.anchors.point a)) : S.chargesAtHits ρ := by
  intro γ mem
  rw [steps] at mem
  have tail : Factors.inventory U.F U.instructions [.store v.unit,.select] =
      Factors.inventory U.F U.instructions [.store v.unit] := rfl
  change γ ∈ Factors.inventory U.F U.instructions [.store v.unit,.select] at mem
  rw [tail] at mem
  simp only [Factors.inventory,Factors.change,Factors.widthCosts,List.nil_append,List.append_nil,
    Change.instructions,Factors.scan,Factors.charge,dif_pos rfl,Fin.cast_refl,Function.comp_id] at mem
  obtain ⟨ν,hν,cost⟩ := List.mem_flatMap.mp mem
  have negative : exponentOfCoordinates U.m ν < 0 := by
    by_contra hn
    simp [Factors.costs,hn] at cost
  have paid := moderate ν hν negative
  have read (a : ℕ) (j : Fin U.m) :
      (U.field.scale ∘ U.anchors.point) a j = U.anchors.flag.scale a (Fin.cast rfl j) := by
    exact (U.flag_scale_eq_field a j).symm
  have charge : Factors.moderate γ (U.field.scale ∘ U.anchors.point) (v.current U ∘ U.anchors.point) := by
    rw [Factors.costs,if_pos negative] at cost
    rcases List.mem_cons.mp cost with rfl | row
    · exact paid
    · have both : Factors.moderate ν (U.field.scale ∘ U.anchors.point) (v.current U ∘ U.anchors.point) := by
        simpa only [neg_neg] using paid.neg
      exact both.rows U.anchors.flag rfl read row
  obtain ⟨N,comparison⟩ := charge
  refine ⟨N,?_⟩
  filter_upwards [hits.strict.tendsto_atTop.eventually same,
    hits.strict.tendsto_atTop.eventually comparison] with a ha hb
  change (S.hitScale ρ a)^N ≤ Factors.exponential γ (U.field.scale (S.atStart (E.anchors.point a))) ∧
    (S.hitScale ρ a)^N ≤ (Factors.exponential γ (U.field.scale (S.atStart (E.anchors.point a))))⁻¹
  rw [← plain.input,hits.exact_hit,
    show S.hitScale ρ a = ρ (S.index a) from congrFun (congrArg (ρ ∘ ·) plain.index.symm) a,ha]
  exact hb

variable {X Y I V J K K' : Endpoint source} {count pw : ℕ}
  {B : Segment X I V} {A₀ : Segment X X Y} {G : Segment X J K}
  {p : Retention I J} {t : ℕ → ℕ} {w : StageWidth J} {data : PrefixData J}
  {refs : Fin count ↪ Fin (I.n+I.k)}

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A matched prefix continued at its end by a plain exact hit which only
stores and selects, with paid charges, is a matched prefix with the
profile of its own inventory. -/
theorem AdmittedThicknessPrefix.extend_quiet (calculus : Packages.FormulaPacketClosure source)
    (matched : AdmittedThicknessPrefix B A₀ G p t w data refs pw)
    (charges : G.chargesAtHits (w.current J ∘ J.anchors.point))
    (S : Segment K K K') (plain : S.Plain) (hits : S.Hits)
    (quietS : S.QuietPrelude 0 S.changes.length) (structS : ∀ c ∈ S.changes, c.Structural)
    (dimS : K.n = K'.n)
    (chargesS : S.chargesAtHits ((w.current J ∘ J.anchors.point) ∘ J.indexAt K G.earlier)) :
    ∃ data' : PrefixData J, AdmittedThicknessPrefix B A₀ (G.extend S) p t w data' refs pw ∧
      (G.extend S).chargesAtHits (w.current J ∘ J.anchors.point) := by
  have chargesG : (G.extend S).chargesAtHits (w.current J ∘ J.anchors.point) :=
    G.charges_extend_at_hits S _ (plain.anchorsKept_of_hits hits) charges chargesS
  have quietTail := Segment.quiet_continuation G S quietS
  have shapeEq : (G.extend S).shape = G.shape := by
    have ps := quietTail.pending_shapes
    rw [List.drop_length,List.filterMap_nil,Segment.extend_changes,List.drop_left] at ps
    unfold Segment.shape
    rw [Segment.extend_changes,List.filterMap_append,ps,List.append_nil]
  have bound : B.changes.length ≤ G.changes.length := matched.quiet.1.trans matched.quiet.2.1
  have quiet : (G.extend S).QuietPrelude B.changes.length (G.extend S).changes.length :=
    (matched.quiet.extend S).trans quietTail
  have structural : ∀ c ∈ (G.extend S).changes, c.Structural := by
    intro c hc
    rw [Segment.extend_changes] at hc
    rcases List.mem_append.mp hc with mem | mem
    · exact matched.structural c mem
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
      exact (structS z hz).cast _ _
  have valid : ∀ j c, (G.extend S).changes[j]? = some c → (G.extend S).validChange j c := by
    intro j c hc
    have hs := structural c (List.mem_of_getElem? hc)
    cases c <;> first | exact hs.elim | trivial
  have stage : ∃ (g : Retention V ((G.extend S).stage B.changes.length)) (sub : ℕ → ℕ),
      g.Starts sub ∧ HEq g.node p.node ∧ HEq g.free p.free ∧
      ∀ j : Fin (I.d+1), (g.slot (Fin.castLE (Nat.succ_le_succ B.earlier.d_le) j)).val = (p.slot j).val := by
    rw [Segment.extend_stage G S bound]
    exact matched.matched
  refine ⟨(G.extend S).inventoryProfile data,{
    dimension := matched.dimension.trans dimS
    ordinary := matched.ordinary
    free := matched.free
    structural := structural
    keepOrd := by rw [shapeEq]; exact matched.keepOrd
    keep := by rw [shapeEq]; exact matched.keep
    regular := matched.regular
    kept := matched.kept.trans (plain.anchorsKept_of_hits hits)
    agrees := (G.extend S).inventoryProfile_agrees calculus data
    generators := (G.extend S).generatorsAt_of_charges _ ((G.extend S).inventoryProfile_generators data) chargesG
    physical := matched.physical
    plain := matched.plain
    active := by rw [shapeEq]; exact matched.active
    valid := valid
    back := matched.back
    power := matched.power
    room := matched.room
    quiet := quiet
    clock := matched.clock
    node := matched.node
    freePosition := matched.freePosition
    ordinaryPosition := matched.ordinaryPosition
    slots := matched.slots
    matched := stage
    aligned := matched.aligned
    start := matched.start
    initialClock := matched.initialClock
    references := matched.references
    shapes := by
      rw [Segment.extend_changes,List.take_append_of_le_length bound]
      exact matched.shapes },chargesG⟩

#print axioms Segment.QuietPrelude.trans
#print axioms Segment.width_unit_store_select_charges
#print axioms AdmittedThicknessPrefix.extend_quiet

end Hilbert16.CleanRoom
