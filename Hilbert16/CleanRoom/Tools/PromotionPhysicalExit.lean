import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BackgroundClosure
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentBound
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ControlledFromBoundaries
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.PromotionBoundaryProfiles
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionChargeAppend
import Hilbert16.CleanRoom.Tools.PromotionGlobalLayout
import Hilbert16.CleanRoom.Tools.PromotionGlobalSquare
import Hilbert16.CleanRoom.Tools.PromotionPhysicalCosts
import Hilbert16.CleanRoom.Tools.PromotionPrefixCharges
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.StructuralArity
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The visible exit in the original physical coordinates

The regular physical prefix has only the original leading divisor.
The completed suffix pays its own inventory at the calibrated width.
The common final room and inverse square therefore supply every
order on the same global layout at the size of the original scalar.
Source: `05-elimination.tex:627–635,836–869,984–1026`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k r pw loss order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X U I₀ I E : Endpoint source}

namespace Segment

private theorem cast_eq_restrict {m k m' k' : ℕ} (hm : m = m') (hk : k = k')
    (c : Change m k) (l : ℕ) : Change.cast hm hk c = .restrict l ↔ c = .restrict l := by
  subst m' k'
  rfl

private theorem promotion_sum_cast {m k m' k' : ℕ} (hm : m = m') (hk : k = k')
    (cs : List (Change m k)) :
    (((cs.map (Change.cast hm hk)).filterMap Change.shape).map Shape.promotes).sum =
      ((cs.filterMap Change.shape).map Shape.promotes).sum := by
  subst m' k'
  rw [show Change.cast (rfl : m = m) (rfl : k = k) = id from funext fun _ => rfl,List.map_id]

private theorem structural_promotion_sum {m k : ℕ} (cs : List (Change m k))
    (structural : ∀ c ∈ cs, c.Structural) : ((cs.filterMap Change.shape).map Shape.promotes).sum = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have first := structural c List.mem_cons_self
    have rest := ih (fun c h => structural c (List.mem_cons_of_mem _ h))
    cases c <;> simp_all [Change.Structural,List.filterMap_cons,Change.shape,Shape.promotes]

variable (G : Segment X I₀ I) (V : Segment U I E)

/-- The preceding regular replacements introduce neither a new
promotion nor a zero-section restriction. -/
theorem physical_prepend_regular_list (structural : ∀ c ∈ G.changes, c.Structural) (ordinary : I₀.n = I.n)
    (full : V.noRestriction) : (G.extend V.suffix).noRestriction ∧
      (G.extend V.suffix).promotionCount = V.promotionCount := by
  have none := G.noRestriction_of_ordinaryCount ordinary
  constructor
  · intro l mem
    rw [Segment.extend_changes,List.mem_append] at mem
    rcases mem with early | late
    · exact none l early
    · obtain ⟨c,hc,eq⟩ := List.mem_map.mp late
      obtain rfl := (cast_eq_restrict _ _ c l).mp eq
      exact full _ hc
  · rw [← (G.extend V.suffix).promotion_sum,← V.promotion_sum]
    change ((((G.changes ++ V.changes.map (Change.cast G.sameFlag.symm G.sameFree.symm)).filterMap Change.shape).map Shape.promotes)).sum = _
    rw [List.filterMap_append,List.map_append,List.sum_append,structural_promotion_sum G.changes structural,zero_add]
    exact promotion_sum_cast G.sameFlag.symm G.sameFree.symm V.changes

#print axioms physical_prepend_regular_list

end Segment

namespace InductionCases

variable (G : Segment X I₀ I) (V : Segment U I E) (M : Layout V 0 r)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4800000 in
/-- A corrected local lift on the common physical room gives the
visible assertion in the original chart. All estimates use the
actual original exact hits and the preceding paid factors. -/
theorem visible_at_original_samples
    (calculus : Packages.FormulaPacketClosure source) (i : Fin (X.d+1))
    (trace : G.AddedTrace V.retention) (dim : X.n = U.n) (free : X.k = U.k) (ordinary : I₀.n = I.n)
    (ins : V.retention.sameInsertion G.retention)
    (structural : ∀ c ∈ G.changes, c.Structural)
    (keep : ∀ i ∉ range G.retention.position, ∀ sh ∈ G.shape, sh.keeps (InputPlace.ofIndex i) (InputPlace.ofIndex i))
    (active : 0 < V.shape.length)
    (hits : (G.extend V.suffix).Hits) (localReg : M.Regular)
    (valid : ∀ j c, (G.extend V.suffix).changes[j]? = some c → (G.extend V.suffix).validChange j c)
    (B : Segment X X U)
    (map : ∀ x ∈ E.field.core.realDomain, G.input (V.atStart x) = B.input (V.input x))
    (back : Space (X.n+X.k) → Space U.n)
    (backRead : ∀ x ∈ U.field.core.realDomain, back (B.input x) = U.field.ordinaryInput x)
    (backBound : ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop,
      DifferentiableAt ℝ back (X.anchors.point ((G.extend V.suffix).index i)) ∧
        ‖fderiv ℝ back (X.anchors.point ((G.extend V.suffix).index i))‖ ≤ K)
    (ρ : ℕ → ℝ) (K : ℕ)
    (decay : Tendsto ((G.extend V.suffix).hitScale (fun a => min 1 |X.samples i ((G.extend V.suffix).clock a)|))
      atTop (𝓝 0))
    (units : ∀ᶠ a in atTop,
      let η := (G.extend V.suffix).hitScale (fun a => min 1 |X.samples i ((G.extend V.suffix).clock a)|) a
      0 < η ∧ η ≤ 1)
    (smaller : ∀ᶠ a in atTop,
      ((G.extend V.suffix).hitScale (fun a => min 1 |X.samples i ((G.extend V.suffix).clock a)|) a)^K ≤ V.hitScale ρ a)
    (prefixPaid : ∀ γ ∈ Factors.inventory I₀.F I₀.instructions G.changes,
      Factors.moderate γ (fun a => I₀.field.scale ((G.extend V.suffix).atStart (E.anchors.point a)))
        ((G.extend V.suffix).hitScale (fun a => min 1 |X.samples i ((G.extend V.suffix).clock a)|)))
    (room : RoomIn E.anchors.point (V.hitScale ρ) pw (frozenSlice V.oldFree E.anchors.point) E.field.core.realDomain)
    (jac : M.JacobianBound id M.anchor (V.hitScale ρ) loss)
    (charges : V.chargesAtHits ρ) {D : PrefixData I}
    (invariant : PrefixInvariant V D ρ order)
    (records : List.ofFn M.records = D.recordOrder D.shape.length)
    (extra : List.ofFn M.exogenous = D.exogenousOrder D.shape.length)
    (unit : E.UnitAt ((G.extend V.suffix).outputSlot i hits.slots)) : VisibleOutput X i := by
  let C := G.extend V.suffix
  let old := G.prepend_oldFree V free ins
  let L := M.prependPhysical trace dim free old
  let η := fun a => min 1 |X.samples i (C.clock a)|
  have paid := G.charges_prepend_physical V η ρ K (units.mono fun _ h => h.1) smaller prefixPaid charges
  have globalJac := M.prependPhysical_jacobian_on_final trace dim free old hits localReg.1 B map back backRead backBound (V.hitScale ρ) jac
  have finalJac : L.JacobianBound id L.anchor (C.hitScale η) (K*loss) := by
    obtain ⟨K,hK,bound⟩ := globalJac
    refine ⟨K,hK,?_⟩
    filter_upwards [bound,units,smaller] with a hb hu hc
    have pow := pow_le_pow_left₀ (pow_pos hu.1 _).le hc loss
    rw [← pow_mul] at pow
    exact ⟨hb.1,hb.2.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hu.1 _) pow) hK.le)⟩
  have slice : frozenSlice C.oldFree E.anchors.point = frozenSlice V.oldFree E.anchors.point := by
    funext a
    ext x
    constructor
    · intro h j
      have same := old (Fin.cast free.symm j)
      rw [Fin.cast_cast,Fin.cast_eq_self] at same
      simpa only [← same] using h (Fin.cast free.symm j)
    · intro h j
      change x (Fin.natAdd E.n (C.oldFree j)) = E.anchors.point a (Fin.natAdd E.n (C.oldFree j))
      rw [show C.oldFree j = V.oldFree (Fin.cast free j) from old j]
      exact h (Fin.cast free j)
  have finalRoom : RoomIn E.anchors.point (C.hitScale η) (K*pw)
      (frozenSlice C.oldFree E.anchors.point) E.field.core.realDomain := by
    rw [slice]
    obtain ⟨c,hc,inside⟩ := room
    refine ⟨c,hc,?_⟩
    filter_upwards [inside,units,smaller] with a ha hu hs x hx
    have pow := pow_le_pow_left₀ (pow_pos hu.1 _).le hs pw
    rw [← pow_mul] at pow
    exact ha ⟨(mem_ball.mp hx.1).trans_le (mul_le_mul_of_nonneg_left pow hc.le),hx.2⟩
  obtain ⟨full,count⟩ := G.physical_prepend_regular_list V structural ordinary localReg.2.1
  have localCount : r = V.promotionCount := localReg.count
  have globalCount : r = C.promotionCount := localCount.trans count.symm
  have reg : L.Regular := by
    refine ⟨hits,full,valid,?_,finalJac.choose_spec.2.mono fun _ h => h.1⟩
    refine globalCount.trans ?_
    unfold Segment.promotionCount
    apply congrArg List.length
    apply congrArg (fun f => C.changes.filter f)
    funext c
    cases c <;> rfl
  obtain ⟨rs,es,initial,last,boundaries⟩ := M.prependPhysical_boundary_orders trace dim free ordinary ins keep active
    localReg.1 invariant records extra
  have nonempty : 0 < C.shape.length := by rw [G.shape_append_length V]; omega
  apply I₀.reached
  apply E.reached
  exact ⟨C,r,L,reg,unit,fun order => L.controlled_of_boundary_layouts calculus hits (fun Z => Z.near_background_jets)
    η order (K*pw) (K*loss) decay units full nonempty paid finalRoom finalJac rs es initial last boundaries⟩

#print axioms visible_at_original_samples

end InductionCases

namespace InductionCases.PromotionCall

variable {origin : RootCertificate P A} (Q : PromotionCall origin)
  {U I₀ I E : Endpoint origin.prepared} (G : Segment Q.X I₀ I) (V : Segment U I E)
  (M : Layout V 0 r)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4800000 in
/-- A corrected local lift on the common physical room gives the
visible assertion in the original chart. All estimates use the
actual original exact hits, including the leading monomial charge. -/
theorem visible_of_physical_cut (negligible : FloorNegligible Q.θ (Q.Z.samples Q.j))
    (trace : G.AddedTrace V.retention) (dim : Q.X.n = U.n) (free : Q.X.k = U.k) (ordinary : I₀.n = I.n)
    (ins : V.retention.sameInsertion G.retention)
    (structural : ∀ c ∈ G.changes, c.Structural)
    (keep : ∀ i ∉ range G.retention.position, ∀ sh ∈ G.shape, sh.keeps (InputPlace.ofIndex i) (InputPlace.ofIndex i))
    (active : 0 < V.shape.length)
    (hits : (G.extend V.suffix).Hits) (localReg : M.Regular)
    (valid : ∀ j c, (G.extend V.suffix).changes[j]? = some c → (G.extend V.suffix).validChange j c)
    (B : Segment Q.X Q.X U)
    (map : ∀ x ∈ E.field.core.realDomain, G.input (V.atStart x) = B.input (V.input x))
    (back : Space (Q.X.n+Q.X.k) → Space U.n)
    (backRead : ∀ x ∈ U.field.core.realDomain, back (B.input x) = U.field.ordinaryInput x)
    (backBound : ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop,
      DifferentiableAt ℝ back (Q.X.anchors.point ((G.extend V.suffix).index i)) ∧
        ‖fderiv ℝ back (Q.X.anchors.point ((G.extend V.suffix).index i))‖ ≤ K)
    (ρ : ℕ → ℝ) (N : ℕ) (s : ℕ → ℕ) (hs : StrictMono s)
    (clock : ∀ a, (G.extend V.suffix).index a = Q.clock (s a))
    (power : ∀ᶠ a in atTop, |Q.w (s a)|^N ≤ V.hitScale ρ a)
    (nz : ¬ (Q.X.slots Q.i).core.tree.array.IsZero)
    (literal : G.literalFactors = [-extendScaleCoefficient G.retention.node
      (exponentCoordinates Q.X.m (Q.X.firstExponent Q.i nz))])
    (room : RoomIn E.anchors.point (V.hitScale ρ) pw (frozenSlice V.oldFree E.anchors.point) E.field.core.realDomain)
    (jac : M.JacobianBound id M.anchor (V.hitScale ρ) loss)
    (charges : V.chargesAtHits ρ) {D : PrefixData I}
    (invariant : PrefixInvariant V D ρ order)
    (records : List.ofFn M.records = D.recordOrder D.shape.length)
    (extra : List.ofFn M.exogenous = D.exogenousOrder D.shape.length)
    (unit : E.UnitAt ((G.extend V.suffix).outputSlot Q.i hits.slots)) : VisibleOutput Q.X Q.i := by
  let C := G.extend V.suffix
  let η := fun a => min 1 |Q.X.samples Q.i (C.clock a)|
  let σ := LiftRequest.onClock (I₀.indexAt E C.earlier) (V.hitScale ρ)
  have scales : C.hitScale σ = V.hitScale ρ := by
    funext a
    exact LiftRequest.onClock_at _ (Endpoint.indexAt_strictMono C.earlier).injective _ a
  obtain ⟨decay,units,cmp⟩ := Q.original_field_cost negligible C hits s hs clock σ N (by rwa [scales])
  have smaller : ∀ᶠ a in atTop, (C.hitScale η a)^(N+1) ≤ V.hitScale ρ a := by
    rw [← scales]
    exact cmp
  have prefixPaid := G.prefix_charges_of_literals V η structural units (by
    intro γ member
    rw [literal,List.mem_singleton] at member
    subst γ
    exact Q.original_leading_charge C hits nz s hs clock decay (units.mono fun _ h => h.1))
  exact visible_at_original_samples G V M Q.available.1 Q.i trace dim free ordinary ins structural keep active hits
    localReg valid B map back backRead backBound ρ (N+1) decay units smaller prefixPaid room jac charges invariant records extra unit

#print axioms visible_of_physical_cut

end InductionCases.PromotionCall
end Hilbert16.CleanRoom
