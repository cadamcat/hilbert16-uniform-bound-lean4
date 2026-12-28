import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActiveBoundaries
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BackgroundClosure
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.ExponentBound
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InitialStretch
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionCofinalCut
import Hilbert16.CleanRoom.Tools.PromotionCutProfile
import Hilbert16.CleanRoom.Tools.PromotionFinalOrders
import Hilbert16.CleanRoom.Tools.PromotionFinalRoom
import Hilbert16.CleanRoom.Tools.PromotionGlobalLayout
import Hilbert16.CleanRoom.Tools.PromotionPhysicalBeforeCut
import Hilbert16.CleanRoom.Tools.PromotionPhysicalCosts
import Hilbert16.CleanRoom.Tools.PromotionPhysicalExit
import Hilbert16.CleanRoom.Tools.PromotionPrefixCharges
import Hilbert16.CleanRoom.Tools.PromotionSignedOriginal
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The common corrected room and the final visible assertion

Choose the regular corrected layout from the terminal profile. A
single cofinal product cut enforces the exact original input map.
The normalized unit, the complete list of boundary orders and the
power inverse all survive this same cut. Source: `05-elimination.tex:
495–526,627–635,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X U I₀ I E : Endpoint source}
  (B : Segment X X U) (G : Segment X I₀ I) (V : Segment U I E) (M : Layout V 0 r)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- The selected common physical room retains all data required for
the final visible output, from one actual corrected lift member. -/
theorem visible_after_axis_cut (calculus : Packages.FormulaPacketClosure source)
    (i : Fin (X.d+1)) (p : ℕ) (hp : 0 < p)
    (bh : B.Hits) (plain : B.Plain) (firstActive : 0 < G.shape.length)
    (structural : ∀ c ∈ G.changes, c.Structural)
    (ordinary : I₀.n = I.n) (dim : X.n = U.n) (free : X.k = U.k)
    (ins : V.retention.sameInsertion G.retention)
    (slots : ∀ i, (G.retention.slot i).val = (V.retention.slot (B.outputSlot i bh.slots)).val)
    (keep : ∀ i ∉ range G.retention.position, ∀ sh ∈ G.shape, sh.keeps (InputPlace.ofIndex i) (InputPlace.ofIndex i))
    (added : ∀ j ∉ range V.retention.position, ∃ l ∉ range G.retention.position,
      Change.preserves G.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j))
    (maps : V.retention.AlongFree (fun x => G.input x = B.input (V.retention.project x)))
    (clock : ∀ᶠ a in atTop, G.index a = B.index (V.clock a))
    (back : Space (X.n+X.k) → Space U.n)
    (backRead : ∀ x ∈ U.field.core.realDomain, back (B.input x) = U.field.ordinaryInput x)
    (backBound : ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop,
      DifferentiableAt ℝ back (X.anchors.point (B.index i)) ∧ ‖fderiv ℝ back (X.anchors.point (B.index i))‖ ≤ K)
    (localReg : M.Regular) (stored : V.StoredStart) (active : 0 < V.shape.length)
    {D : PrefixData I} (ρ : ℕ → ℝ) (invariant : PrefixInvariant V D ρ order)
    (bounds : M.Bounds (V.hitScale ρ) order (D.powers D.shape.length) none)
    (charges : V.chargesAtHits ρ)
    (units : ∀ᶠ a in atTop, 0 < V.hitScale ρ a ∧ V.hitScale ρ a ≤ 1)
    (decay : Tendsto (V.hitScale ρ) atTop (𝓝 0))
    (w : ℕ → ℝ) (small : Tendsto w atTop (𝓝 0))
    (N : ℕ) (power : ∀ᶠ a in atTop, |w a|^N ≤ V.hitScale ρ a)
    (nz : ¬ (X.slots i).core.tree.array.IsZero) {c : ℝ} (hc : c ≠ 0)
    (lim : Tendsto (fun a => (X.samples i (B.index (V.index a)) /
      X.leadingSize i nz (B.index (V.index a))) / w a^p) atTop (𝓝 c))
    (literal : G.literalFactors = [-extendScaleCoefficient G.retention.node
      (exponentCoordinates X.m (X.firstExponent i nz))])
    (j : Fin (E.d+1)) (slot : j.val = (G.retention.slot i).val) (unit : E.UnitAt j) : VisibleOutput X i := by
  obtain ⟨L,reg,all⟩ := M.all_orders_from_corrected localReg invariant bounds (fun Z => Z.near_background_jets) decay units
  obtain ⟨D',controlled⟩ := all 2
  let pw := (D'.powers D'.shape.length).availableSource
  let loss := (D'.powers D'.shape.length).inverseJacobian
  have fixed := Eventually.of_forall (f := atTop) reg.1.fixed_inputs
  have room := L.cut_room controlled.2.2.2.2 (fixed.mono L.assemble_anchor_of_free) units (le_rfl : _ ≤ pw)
  have jac : L.JacobianBound id L.anchor (V.hitScale ρ) loss := by
    obtain ⟨_,_,_,K,_,_,_,hK,near⟩ := controlled.2.2.2.2
    exact ⟨K,hK,near.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2.1⟩⟩
  obtain ⟨t,ht,U',W',cut,points,L',localHits,globalHits,shape,localValid,globalValid,map,time',combined,width,recs,exos,squares,anchors,room',jac'⟩ :=
    L.physical_prepend_cofinal_cut B G bh reg.1 plain firstActive
      (fun a c hc => G.validChange_of_structural a c (structural c (List.mem_of_getElem? hc))) reg.2.2.1 added
      (Segment.physical_map_on_regimes B G V reg.1 maps) (Segment.physical_clock_on_suffix B G V clock) ins slots stored ρ units room jac
  let T := E.readingSegment ht cut points
  let Z := (E.selectedCut ht cut points).endpoint
  let V' := V.extend T
  let C := G.extend V'.suffix
  obtain ⟨D'',controlled'⟩ := L.controlled_after_reading_cut V ht cut points calculus controlled stored active units decay charges L' recs exos room' jac'
  have count : r = V'.promotionCount := by
    rw [← V'.promotion_sum,shape,V.promotion_sum]
    exact reg.count
  have reg' : L'.Regular := by
    refine ⟨localHits,controlled'.2.1.2.1,localValid,?_,jac'.choose_spec.2.mono fun _ h => h.1⟩
    refine count.trans ?_
    unfold Segment.promotionCount
    apply congrArg List.length
    apply congrArg (fun f => V'.changes.filter f)
    funext c
    cases c <;> rfl
  have active' : 0 < V'.shape.length := by rwa [shape]
  obtain ⟨trace⟩ := G.addedTrace_of_passive V'.retention dim free ordinary added
  have backBound' : ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop,
      DifferentiableAt ℝ back (X.anchors.point (C.index i)) ∧ ‖fderiv ℝ back (X.anchors.point (C.index i))‖ ≤ K := by
    obtain ⟨K,hK,ev⟩ := backBound
    refine ⟨K,hK,?_⟩
    rw [time']
    exact V'.index_strict.tendsto_atTop.eventually ev
  have tick : V'.index = V.index ∘ t := by
    rw [Segment.extend_index,(E.readingSegment_maps ht cut points).2]
  have time'' (a : ℕ) : C.index a = B.index (V.index (t a)) := by
    rw [time',Function.comp_apply,tick,Function.comp_apply]
  have power' : ∀ᶠ a in atTop, |(w ∘ t) a|^N ≤ V'.hitScale ρ a := by
    rw [width]
    exact ht.tendsto_atTop.eventually power
  have lim' : Tendsto (fun a => (X.samples i (C.index a) /
      X.leadingSize i nz (C.index a)) / (w ∘ t) a^p) atTop (𝓝 c) := by
    refine (lim.comp ht.tendsto_atTop).congr fun a => ?_
    rw [time'']
    rfl
  let η := fun a => min 1 |X.samples i (C.clock a)|
  obtain ⟨scalarDecay,scalarUnits,scalarPower⟩ := original_sample_scale_of_axis_limit i p hp nz C.index
    globalHits.strict (w ∘ t) (small.comp ht.tendsto_atTop) hc lim' (V'.hitScale ρ) N power'
  have prefixPaid := G.prefix_charges_of_literals V' η structural scalarUnits (by
    intro γ member
    rw [literal,List.mem_singleton] at member
    subst γ
    exact C.leading_width_charge_of_samples calculus globalHits i nz scalarDecay (scalarUnits.mono fun _ h => h.1))
  have unit' := E.selectedCut_unit calculus ht cut points j unit
  have jEq : C.outputSlot i globalHits.slots = j := Fin.ext slot.symm
  exact visible_at_original_samples G V' L' calculus i trace dim free ordinary ins structural keep active'
    globalHits reg' globalValid B map back backRead backBound' ρ (N+1) scalarDecay scalarUnits scalarPower prefixPaid
    room' jac' (V.charges_after_reading_cut ht cut points ρ charges)
    controlled'.2.1 controlled'.2.2.1 controlled'.2.2.2.1 (jEq.symm ▸ unit')

#print axioms visible_after_axis_cut

namespace PromotionCall

variable {T : Type} {m n k r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  (Q : PromotionCall origin) {U I₀ I E : Endpoint origin.prepared}
  (B : Segment Q.X Q.X U) (G : Segment Q.X I₀ I) (V : Segment U I E) (M : Layout V 0 r)

theorem visible_after_physical_cut (negligible : FloorNegligible Q.θ (Q.Z.samples Q.j))
    (bh : B.Hits) (plain : B.Plain) (firstActive : 0 < G.shape.length)
    (structural : ∀ c ∈ G.changes, c.Structural)
    (ordinary : I₀.n = I.n) (dim : Q.X.n = U.n) (free : Q.X.k = U.k)
    (ins : V.retention.sameInsertion G.retention)
    (slots : ∀ i, (G.retention.slot i).val = (V.retention.slot (B.outputSlot i bh.slots)).val)
    (keep : ∀ i ∉ range G.retention.position, ∀ sh ∈ G.shape, sh.keeps (InputPlace.ofIndex i) (InputPlace.ofIndex i))
    (added : ∀ j ∉ range V.retention.position, ∃ l ∉ range G.retention.position,
      Change.preserves G.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j))
    (maps : V.retention.AlongFree (fun x => G.input x = B.input (V.retention.project x)))
    (clock : ∀ᶠ a in atTop, G.index a = B.index (V.clock a))
    (back : Space (Q.X.n+Q.X.k) → Space U.n)
    (backRead : ∀ x ∈ U.field.core.realDomain, back (B.input x) = U.field.ordinaryInput x)
    (backBound : ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop,
      DifferentiableAt ℝ back (Q.X.anchors.point (B.index i)) ∧ ‖fderiv ℝ back (Q.X.anchors.point (B.index i))‖ ≤ K)
    (localReg : M.Regular) (stored : V.StoredStart) (active : 0 < V.shape.length)
    {D : PrefixData I} (ρ : ℕ → ℝ) (invariant : PrefixInvariant V D ρ order)
    (bounds : M.Bounds (V.hitScale ρ) order (D.powers D.shape.length) none)
    (charges : V.chargesAtHits ρ)
    (units : ∀ᶠ a in atTop, 0 < V.hitScale ρ a ∧ V.hitScale ρ a ≤ 1)
    (decay : Tendsto (V.hitScale ρ) atTop (𝓝 0))
    (s : ℕ → ℕ) (hs : StrictMono s) (time : ∀ a, B.index (V.index a) = Q.clock (s a))
    (N : ℕ) (power : ∀ᶠ a in atTop, |Q.w (s a)|^N ≤ V.hitScale ρ a)
    (nz : ¬ (Q.X.slots Q.i).core.tree.array.IsZero)
    (literal : G.literalFactors = [-extendScaleCoefficient G.retention.node
      (exponentCoordinates Q.X.m (Q.X.firstExponent Q.i nz))])
    (j : Fin (E.d+1)) (slot : j.val = (G.retention.slot Q.i).val) (unit : E.UnitAt j) : VisibleOutput Q.X Q.i := by
  obtain ⟨nz₀,c,hc,lim⟩ := Q.original_signed_limit negligible
  have same : nz₀ = nz := Subsingleton.elim _ _
  subst nz₀
  obtain ⟨_,_,_,_,_,small,_⟩ := Q.center.1
  have lim' : Tendsto (fun a => (Q.X.samples Q.i (B.index (V.index a)) /
      Q.X.leadingSize Q.i nz (B.index (V.index a))) / (Q.w ∘ s) a^Q.r) atTop (𝓝 c) := by
    refine (lim.comp hs.tendsto_atTop).congr fun a => ?_
    rw [time]
    rfl
  exact visible_after_axis_cut B G V M Q.available.1 Q.i Q.r (by have := Q.large; omega)
    bh plain firstActive structural ordinary dim free ins slots keep added maps clock back backRead backBound
    localReg stored active ρ invariant bounds charges units decay (Q.w ∘ s) (small.comp hs.tendsto_atTop)
    N power nz hc lim' literal j slot unit

#print axioms visible_after_physical_cut

end PromotionCall
end Hilbert16.CleanRoom.InductionCases
