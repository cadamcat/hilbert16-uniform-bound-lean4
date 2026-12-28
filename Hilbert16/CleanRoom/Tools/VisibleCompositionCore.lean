import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundaryReadLayouts
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ComposedLayout
import Hilbert16.CleanRoom.Tools.ComposedSquare
import Hilbert16.CleanRoom.Tools.SegmentFreeForward
import Hilbert16.CleanRoom.Tools.StoredRecordReads
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # A visible chart from a completed prefix and a response on the final chart

A calculation of the original chart whose input map is that of a completed
visible prefix after that of a visible response of its end, on the same final
chart and clock, is visible. Its square is the square of the prefix after the
moving coordinates read off the response; its records are read from their
stores; the conditioning then follows from the terminal room and the inverse
Jacobian. The monomial charges, the terminal room and the room in the added
free inputs of the composed calculation are inputs here.
Source: `05-elimination.tex:69–98,413–435,627–635,653–673,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A completed prefix followed by a response on the final chart is a completed
visible prefix, when the scalar is nonzero and tends to zero along the composed
hits. Source: `05-elimination.tex:69–98,413–435,627–635,653–673,793–816`. -/
theorem visiblePrefix_of_composed_along (calculus : Packages.FormulaPacketClosure source)
    {X I E I' D J : Endpoint source} (i : Fin (X.d+1))
    {C : Segment X I E} {r : ℕ} {L : Layout C 0 r} (ready : C.VisiblePrefix i L)
    {S : Segment E I' D} {r' : ℕ} (L' : Layout S 0 r') (lower : L'.Regular) {loss' : ℕ}
    (jacS : L'.JacobianBound id L'.anchor
      (S.hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|)) loss')
    (V : Segment X J D) (hitsV : V.Hits)
    (map : ∀ x ∈ D.field.core.realDomain, V.input x = C.input (S.input x))
    (clock : V.index = C.index ∘ S.index)
    (frees : ∀ j, V.oldFree j = S.oldFree (C.oldFree j))
    (valid : ∀ j c, V.changes[j]? = some c → V.validChange j c)
    (recipe : V.retention.Closed V.clock) (quiet : V.retention.NoQuietStores) (whole : V.noRestriction)
    (stores : V.StoresRecords) (count : V.retention.addedCount = V.promotionCount)
    (charges : V.chargesAtHits (fun a => min 1 |X.samples i (V.clock a)|))
    {pw : ℕ} (pwpos : 1 ≤ pw)
    (room : RoomIn D.anchors.point (V.hitScale (fun a => min 1 |X.samples i (V.clock a)|)) pw
      (frozenSlice V.oldFree D.anchors.point) D.field.core.realDomain)
    (keeps : V.KeepsRoom (fun a => min 1 |X.samples i (V.clock a)|))
    (positive : ∀ᶠ a in atTop, X.samples i (V.index a) ≠ 0)
    (small : Tendsto (fun a => X.samples i (V.index a)) atTop (𝓝 0)) :
    ∃ (r'' : ℕ) (M' : Layout V 0 r''), V.VisiblePrefix i M' := by
  let ρ := fun a => min 1 |X.samples i (V.clock a)|
  let η := V.hitScale ρ
  have hitsC := ready.regular.1
  have hitsS := lower.1
  have ηread (t : ℕ) : η t = min 1 |X.samples i (C.index (S.index t))| := by
    change min 1 |X.samples i (V.index t)| = _
    rw [clock]
    rfl
  have decay : Tendsto η atTop (𝓝 0) := by
    have van := small
    have one : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    change Tendsto (fun a => min 1 |X.samples i (V.index a)|) atTop (𝓝 0)
    simpa only [Function.comp_apply,abs_zero,min_eq_right (by norm_num : (0 : ℝ) ≤ 1)] using one.min van.abs
  have units : ∀ᶠ a in atTop, 0 < η a ∧ η a ≤ 1 := by
    filter_upwards [positive] with a ha
    change 0 < min 1 |X.samples i (V.index a)| ∧ min 1 |X.samples i (V.index a)| ≤ 1
    exact ⟨lt_min one_pos (abs_pos.mpr ha),min_le_left _ _⟩
  -- the scales of the response and of the prefix at the composed hits
  have lowerScale : S.hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|) = η := by
    funext t
    rw [ηread]
    change min 1 |E.samples (C.outputSlot i hitsC.slots) (S.index t)| = _
    rw [InductionCases.Segment.samples_hit C hitsC i]
  -- the inverse Jacobian of the prefix at the composed hits
  obtain ⟨Dp,controlP⟩ := ready.control 0
  obtain ⟨_,_,_,_,boundsP⟩ := controlP
  obtain ⟨_,_,_,K₁,_,_,_,hK₁,nearP⟩ := boundsP
  have upper : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in atTop,
      (fderiv ℝ (L.square (S.index t)) (L.anchor (S.index t))).IsInvertible ∧
      ‖(fderiv ℝ (L.square (S.index t)) (L.anchor (S.index t))).inverse‖ ≤
        K * (η t ^ (Dp.powers Dp.shape.length).inverseJacobian)⁻¹ := by
    refine ⟨K₁,hK₁,?_⟩
    filter_upwards [hitsS.strict.tendsto_atTop.eventually nearP] with t h
    have scale : C.hitScale (fun a => min 1 |X.samples i (C.clock a)|) (S.index t) = η t := by
      rw [ηread]
      rfl
    rw [← scale]
    exact ⟨h.2.2.2.1,h.2.2.2.2.1⟩
  have lowerJac : L'.JacobianBound id L'.anchor η loss' := lowerScale ▸ jacS
  have forwardη : ∃ (K : ℝ) (power : ℕ), 0 < K ∧ ∀ᶠ t in atTop, ∀ y : Space (D.n+D.k),
      (∀ l, y l ≠ 0 → ∃ j : Fin E.k, l = Fin.natAdd D.n (S.oldFree j) ∧ j ∉ range E.oldFree) →
      ‖fderiv ℝ (fun x => E.field.ordinaryInput (S.input x)) (D.anchors.point t) y‖ ≤
        K * (η t ^ power)⁻¹ * ‖y‖ := by
    obtain ⟨K,power,hK,bound⟩ :=
      S.freeForward (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|)
    refine ⟨K,power,hK,?_⟩
    rw [lowerScale] at bound
    exact bound
  -- the composed layout and its inverse Jacobian
  have reads := stores.boundaryReads
  obtain ⟨M,perm⟩ := composedLayout L L' frees reads
  obtain ⟨loss,jac⟩ := composed_jacobian (L := L) (L' := L') (M := M) hitsC hitsS hitsV map clock perm η
    units upper lowerJac forwardη
  have regular := M.regular_of_jacobian hitsV whole valid count jac
  obtain ⟨r'',M',regular',controls⟩ :=
    M.controlled_of_boundary_reads regular calculus ρ pw loss pwpos decay units charges room jac reads
  exact ⟨r'',M',
    { regular := regular'
      control := controls
      recipe := recipe
      quiet := quiet
      room := keeps
      stores := stores }⟩

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A completed prefix followed by a response on the final chart is a completed
visible prefix. Source: `05-elimination.tex:69–98,413–435,627–635,653–673,793–816`. -/
theorem visiblePrefix_of_composed (calculus : Packages.FormulaPacketClosure source)
    {X I E I' D J : Endpoint source} (i : Fin (X.d+1))
    {C : Segment X I E} {r : ℕ} {L : Layout C 0 r} (ready : C.VisiblePrefix i L)
    {S : Segment E I' D} {r' : ℕ} (L' : Layout S 0 r') (lower : L'.Regular) {loss' : ℕ}
    (jacS : L'.JacobianBound id L'.anchor
      (S.hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|)) loss')
    (V : Segment X J D) (hitsV : V.Hits)
    (map : ∀ x ∈ D.field.core.realDomain, V.input x = C.input (S.input x))
    (clock : V.index = C.index ∘ S.index)
    (frees : ∀ j, V.oldFree j = S.oldFree (C.oldFree j))
    (valid : ∀ j c, V.changes[j]? = some c → V.validChange j c)
    (recipe : V.retention.Closed V.clock) (quiet : V.retention.NoQuietStores) (whole : V.noRestriction)
    (stores : V.StoresRecords) (count : V.retention.addedCount = V.promotionCount)
    (charges : V.chargesAtHits (fun a => min 1 |X.samples i (V.clock a)|))
    {pw : ℕ} (pwpos : 1 ≤ pw)
    (room : RoomIn D.anchors.point (V.hitScale (fun a => min 1 |X.samples i (V.clock a)|)) pw
      (frozenSlice V.oldFree D.anchors.point) D.field.core.realDomain)
    (keeps : V.KeepsRoom (fun a => min 1 |X.samples i (V.clock a)|))
    (positive : ∀ᶠ a in atTop, X.samples i a ≠ 0) (small : Tendsto (X.samples i) atTop (𝓝 0)) :
    ∃ (r'' : ℕ) (M' : Layout V 0 r''), V.VisiblePrefix i M' :=
  visiblePrefix_of_composed_along calculus i ready L' lower jacS V hitsV map clock frees valid recipe quiet
    whole stores count charges pwpos room keeps (hitsV.strict.tendsto_atTop.eventually positive)
    (small.comp hitsV.strict.tendsto_atTop)

/-- The visible chart of a completed prefix followed by a response on the final
chart. Source: `05-elimination.tex:69–98,413–435,627–635,653–673,793–816`. -/
theorem visibleChart_of_composed (calculus : Packages.FormulaPacketClosure source)
    {X I E I' D J : Endpoint source} (i : Fin (X.d+1))
    {C : Segment X I E} {r : ℕ} {L : Layout C 0 r} (ready : C.VisiblePrefix i L)
    {S : Segment E I' D} {r' : ℕ} (L' : Layout S 0 r') (lower : L'.Regular) {loss' : ℕ}
    (jacS : L'.JacobianBound id L'.anchor
      (S.hitScale (fun a => min 1 |E.samples (C.outputSlot i ready.regular.1.slots) (S.clock a)|)) loss')
    (unitS : D.UnitAt (S.outputSlot (C.outputSlot i ready.regular.1.slots) lower.1.slots))
    (V : Segment X J D) (hitsV : V.Hits)
    (map : ∀ x ∈ D.field.core.realDomain, V.input x = C.input (S.input x))
    (clock : V.index = C.index ∘ S.index)
    (frees : ∀ j, V.oldFree j = S.oldFree (C.oldFree j))
    (names : (V.outputSlot i hitsV.slots).val =
      (S.outputSlot (C.outputSlot i ready.regular.1.slots) lower.1.slots).val)
    (valid : ∀ j c, V.changes[j]? = some c → V.validChange j c)
    (recipe : V.retention.Closed V.clock) (quiet : V.retention.NoQuietStores) (whole : V.noRestriction)
    (stores : V.StoresRecords) (count : V.retention.addedCount = V.promotionCount)
    (charges : V.chargesAtHits (fun a => min 1 |X.samples i (V.clock a)|))
    {pw : ℕ} (pwpos : 1 ≤ pw)
    (room : RoomIn D.anchors.point (V.hitScale (fun a => min 1 |X.samples i (V.clock a)|)) pw
      (frozenSlice V.oldFree D.anchors.point) D.field.core.realDomain)
    (keeps : V.KeepsRoom (fun a => min 1 |X.samples i (V.clock a)|))
    (positive : ∀ᶠ a in atTop, X.samples i a ≠ 0) (small : Tendsto (X.samples i) atTop (𝓝 0)) :
    VisibleChart X i := by
  obtain ⟨r'',M',pre⟩ := visiblePrefix_of_composed calculus i ready L' lower jacS V hitsV map clock
    frees valid recipe quiet whole stores count charges pwpos room keeps positive small
  have unit : D.UnitAt (V.outputSlot i pre.regular.1.slots) := by
    have same : V.outputSlot i pre.regular.1.slots =
        S.outputSlot (C.outputSlot i ready.regular.1.slots) lower.1.slots := Fin.ext names
    rw [same]
    exact unitS
  exact J.reached _ (D.reached _ ⟨V,r'',M',{ toVisiblePrefix := pre, unit := unit }⟩)

#print axioms visiblePrefix_of_composed_along
#print axioms visiblePrefix_of_composed
#print axioms visibleChart_of_composed

end Hilbert16.CleanRoom
