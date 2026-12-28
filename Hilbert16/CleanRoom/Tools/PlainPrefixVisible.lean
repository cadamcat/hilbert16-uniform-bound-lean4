import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.OrdinaryVariation
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.Tools.BoundedPhysicalCosts
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedTables
import Hilbert16.CleanRoom.Tools.ComposedRoom
import Hilbert16.CleanRoom.Tools.PlainTerminalProfile
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RegularPrefixReceipt
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Tools.VisibleComposedSegment
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.PrefixSupport
/-! # The regular prefix as a visible prefix

The structural regular prefix on the original chart is a completed regular
calculation with power bounds in the size of the distinguished scalar. Its start
is unchanged and it stores no ordinary input. Without an explicit cut, the free
domain of its end contains the nearby free points of the original free domain.
Source: `04-calculus.tex:223–241`, `05-elimination.tex:59–98,233–261,627–635,710–726`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X U : Endpoint source}

private theorem receipt_no_promotions (C : Segment X X U)
    (structural : ∀ c ∈ C.changes, c.Structural) : C.promotionCount=0 := by
  unfold Segment.promotionCount
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c mem
  have h := List.mem_filter.mp mem
  have ok := structural c h.1
  cases c <;> first | exact ok | contradiction | simp at h

/-- A calculation on an unchanged start without an explicit cut keeps the room
in its free inputs. Source: `04-calculus.tex:223–241`, `05-elimination.tex:96–98,495–506`. -/
theorem _root_.Hilbert16.CleanRoom.Segment.keepsRoom_of_plain_uncut (C : Segment X X U) (plain : C.Plain)
    (uncut : ∀ q ∈ U.instructions.drop X.instructions.length, q.noCut) (ρ : ℕ → ℝ) :
    C.KeepsRoom ρ := by
  have keep : X.KeepsFreeDomain U := C.earlier.keepsFreeDomain uncut
  refine ⟨1, 0, one_pos, ?_⟩
  filter_upwards [keep C.sameFree 1] with a ha x near _ old
  apply ha x
  · have eq : (fun j => x (Fin.cast C.sameFree j)) = fun j => x (C.oldFree j) := by
      funext j
      rw [plain.oldFree]
    rw [eq]
    exact old (right_mem_segment ℝ _ _)
  · intro j
    rw [pow_zero, mul_one] at near
    have d := dist_le_pi_dist x (U.field.freeInput (U.anchors.point a)) j
    rw [Real.dist_eq] at d
    exact d.trans near.le

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The structural regular prefix on the original chart is a visible prefix of
the distinguished scalar. Source: `05-elimination.tex:59–98,233–261,627–635,710–726`. -/
theorem regular_prefix_visible (calculus : Packages.FormulaPacketClosure source)
    (C : Segment X X U) {i : Fin (X.d+1)} {p : ℕ} (receipt : RegularPrefixReceipt C i p)
    (structural : ∀ c ∈ C.changes, c.Structural)
    (order : leadingOrder X i p) (hp : 0 < p) (nonunit : ¬ X.UnitAt i)
    (positive : ∀ᶠ a in atTop, X.samples i a ≠ 0) :
    C.VisiblePrefix i (C.plain_layout receipt.plain receipt.dimension) := by
  let L := C.plain_layout receipt.plain receipt.dimension
  let ρ : ℕ → ℝ := fun a => min 1 |X.samples i (C.clock a)|
  have hits := receipt.hits
  have count := receipt_no_promotions C structural
  have regular : L.Regular := ⟨hits, receipt.full,
    fun j c read => C.validChange_of_structural j c (structural c (List.mem_of_getElem? read)),
    count.symm.trans (congrArg List.length (List.filter_congr (fun c _ => by cases c <;> rfl))),
    by
      obtain ⟨_, _, h⟩ := receipt.jacobian
      exact h.mono fun _ hn => hn.1⟩
  have units : ∀ᶠ a in atTop, 0 < C.hitScale ρ a ∧ C.hitScale ρ a ≤ 1 := by
    filter_upwards [hits.strict.tendsto_atTop.eventually positive] with a ha
    change 0 < min 1 |X.samples i (C.index a)| ∧ min 1 |X.samples i (C.index a)| ≤ 1
    exact ⟨lt_min one_pos (abs_pos.mpr ha), min_le_left _ _⟩
  have decay : Tendsto (C.hitScale ρ) atTop (𝓝 0) := by
    have vanish := (order.samples_tends_zero hp calculus).comp hits.strict.tendsto_atTop
    have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    change Tendsto (fun a => min 1 |X.samples i (C.index a)|) atTop (𝓝 0)
    simpa only [Function.comp_apply, abs_zero, min_eq_right (by norm_num : (0:ℝ) ≤ 1)] using
      one.min vanish.abs
  have track : Tracks U.anchors.point U.b U.anchors.point id :=
    Tracks.self tendsto_id U.anchors.ordinary_converges
  have ordinaryRoom := U.ordinary_room_at track (Eventually.of_forall U.anchors.admissible)
    (units.mono fun _ h => ⟨h.1.le, h.2⟩)
  have keeps := C.keepsRoom_of_plain_uncut receipt.plain receipt.uncut ρ
  obtain ⟨pw, pwpos, room⟩ := terminal_room_of_keeps C hits ordinaryRoom units keeps
  have jac : L.JacobianBound id L.anchor (C.hitScale ρ) 0 := by
    obtain ⟨K, hK, h⟩ := receipt.jacobian
    exact ⟨K, hK, h.mono fun _ hn => ⟨hn.1, by simpa only [pow_zero, inv_one, mul_one] using hn.2⟩⟩
  refine ⟨regular, ?_, ?_, ?_, keeps, ?_⟩
  · exact L.controlled_of_plain_terminal_room regular receipt.plain calculus ρ pw 0 pwpos decay units
      (receipt.charges calculus order hp nonunit) room jac
  · rw [receipt.plain.1, receipt.plain.2]
    exact .unchanged X
  · rw [receipt.plain.1]
    exact Retention.identity_noQuietStores X
  · intro j fresh
    rw [receipt.plain.1] at fresh
    exact (fresh (Retention.identity_position_mem X _)).elim

#print axioms Segment.keepsRoom_of_plain_uncut
#print axioms regular_prefix_visible

end Hilbert16.CleanRoom.InductionCases
