import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootInsertion
import Hilbert16.CleanRoom.Tools.CompositeAddedRows
import Hilbert16.CleanRoom.Tools.ExpandedRootComposition
import Hilbert16.CleanRoom.Tools.PrimitiveChartComposition
import Hilbert16.CleanRoom.Tools.PrimitiveCompositionEligibility
import Hilbert16.CleanRoom.Tools.RelativeNearReal
import Hilbert16.CleanRoom.Tools.RelativeStageAssembly
import Hilbert16.CleanRoom.Tools.RelativeTestRetention
import Hilbert16.CleanRoom.Tools.RootOccurrenceReceipt
import Hilbert16.CleanRoom.Tools.RootTestRealFormal
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The real, positive and formal tests of a second primitive insertion

Test the composite eligible saturation against the same original
presentation, retaining the actual earlier analytic chart. The earlier
inserted dependent backgrounds then agree on a fixed ordinary room.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:593–605`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The selected relative test's real and formal parts, before supplying
the comparison of its realized primitive occurrences. -/
def RelativeRealFormalTest (D : Endpoint source)
    (W : FlagSaturation (packetOrdinaryFlag D.field.core D.anchors))
    (free : Fin D.k ↪o Fin W.freeCount) : Prop :=
  ∃ (U : Type) (Z : Fin (D.d+1) → RealPacketField U W.signature W.ordinaryCount W.flag.ordinaryLimit)
    (B : PacketRegimeWitness (Z 0).core) (H : StageHistory source Z B),
    let J := H.endpoint
    ∃ (g : Retention D J) (s t : ℕ → ℕ),
      D.path = [] ∧ J.path = [] ∧ g.Passive ∧ g.SameStage s ∧ g.CommonRealNear ∧ g.CommonRootOccurrenceTests ∧ J.field.Positive ∧
      g.node = W.oldNode ∧ g.free = free ∧ g.ordinary = W.retainedOrdinary ∧ StrictMono t ∧
      (∀ a, J.index a = D.index (W.subsequence (t a))) ∧
      (∀ a, B.point a = Refinement.point W (t a)) ∧
      Refinement.Added W (Z 0).core ∧
      (∀ᶠ a in atTop, ∀ x : Space W.freeCount,
        dist x (J.field.freeInput (B.point a)) < 1 →
        (∀ j, x (J.oldFree j) = J.field.freeInput (B.point a) (J.oldFree j)) → x ∈ (Z 0).core.freeDomain)

namespace Refinement

variable (pos : P.Positive) (S : FlagSaturation (packetOrdinaryFlag P.core A)) (free : Fin k ↪o Fin S.freeCount)
  (eligible : FloorPlan.eligible S free) (ok : (retest source S free).isSome)

private abbrev earlierRoot := initial source pos S free eligible ok

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Both eligible insertions admit an actual further test of the
original root presentation, and its real and formal comparisons
hold relative to the earlier selected primitive. -/
theorem relative_real_formal_of_eligible (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (recorded : RecordedRetests source)
    (W : FlagSaturation (packetOrdinaryFlag (earlierRoot pos S free eligible ok).field.core
      (earlierRoot pos S free eligible ok).anchors))
    (next : Fin S.freeCount ↪o Fin W.freeCount) (allowed : FloorPlan.eligible W next) :
    RelativeRealFormalTest (earlierRoot pos S free eligible ok) W next := by
  let D := earlierRoot pos S free eligible ok
  let t (a : ℕ) := a + testedTailIndex source S free ok
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  let hscale := tested_tail_scale source S free ok
  let hord := tested_tail_ordinary source S free ok
  let V := S.retainingPriorChart t hscale hord W next allowed.1
  let C := composeOnTested source S free ok V
  have composite : FloorPlan.eligible C (free.comp next) :=
    FloorPlan.eligible_retainingPriorChart S t ht hscale hord W free next eligible allowed
  have ok' := retest_of_eligible source C (free.comp next) recorded pos composite
  let H := StageHistory.start (Origin.expanded (source := source) pos C (free.comp next) composite ok')
  let J := H.endpoint
  let g := testedRelativeRetention source pos S free eligible ok V next allowed.1 composite ok'
  let r := testedRetention source pos record S free eligible ok
  let p := testedRetention source pos record C (free.comp next) composite ok'
  let sub := relativeClock source S free ok V next ok'
  have subStrict : StrictMono sub := relativeClock_strict source S free ok V next ok'
  have subAnchor := testedRelativeRetention_anchor source pos S free eligible ok V next allowed.1 composite ok'
  have subIndex := testedRelativeRetention_index source pos S free eligible ok V next composite ok'
  have old := tested source S free ok
  have new := tested source C (free.comp next) ok'
  have rows : ∀ᶠ u in 𝓝 J.b, ∀ i, i ∉ range r.node → i ∉ range D.F.freeNode →
      ∀ x ∈ J.field.core.realDomain, g.project x ∈ D.field.core.realDomain →
      J.field.ordinaryInput x = u →
      J.field.core.realBackgroundFunction x (g.node i) = D.field.core.realBackgroundFunction (g.project x) i := by
    apply eventually_all.mpr
    intro i
    by_cases h : i ∉ range r.node ∧ i ∉ range D.F.freeNode
    · obtain ⟨f,f',an,an',real,real',germ⟩ := prior_added_row_germ S t ht hscale hord W next allowed.1
        old.2.2.2.1.2 new.2.2.2.1.2 i h.1 h.2
      filter_upwards [germ] with u hu _ _ x hx hy point
      have args : packetOrdinaryInput (g.project x) = coordinateSelector (𝕜 := ℝ) W.retainedOrdinary (packetOrdinaryInput x) := by
        funext q
        change Fin.append (fun j => x (Fin.castAdd W.freeCount (W.retainedOrdinary j)))
          (fun j => x (Fin.natAdd W.ordinaryCount (next j))) (Fin.castAdd S.freeCount q) =
          x (Fin.castAdd W.freeCount (W.retainedOrdinary q))
        exact Fin.append_left _ _ _
      have left : J.field.core.realBackgroundFunction x (W.oldNode i) = f' (J.field.ordinaryInput x) := real' x hx
      have right : D.field.core.realBackgroundFunction (g.project x) i = f (packetOrdinaryInput (g.project x)) := real _ hy
      change J.field.core.realBackgroundFunction x (W.oldNode i) = D.field.core.realBackgroundFunction (g.project x) i
      refine left.trans ?_
      refine Eq.trans ?_ right.symm
      apply Eq.trans (show f' (J.field.ordinaryInput x) = (f ∘ coordinateSelector W.retainedOrdinary) (J.field.ordinaryInput x) by rw [point]; exact hu)
      exact congrArg f args.symm
    · exact Eventually.of_forall (fun _ a b => (h ⟨a,b⟩).elim)
  have realFormal := r.sameStage_of_common_root g p (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun j => ⟨j,rfl⟩)
    (testedRetention_domain _ _ _ _ _ _ _) (testedRetention_commonReal _ _ _ _ _ _ _)
    (testedRetention_commonReal _ _ _ _ _ _ _) (testedRetention_background _ _ _ _ _ _ _)
    (testedRetention_background _ _ _ _ _ _ _) rows (testedRetention_same _ _ _ _ _ _ _).2.2.2.2
    (testedRetention_same _ _ _ _ _ _ _).2.2.2.2 sub subStrict subAnchor subIndex
  have additionsBase : FloorPlan.additions W W.flag.ordinaryLimit = 0 := by
    funext j
    rw [FloorPlan.additions_apply]
    apply allowed.2.2.2.1
    rintro ⟨i,eq⟩
    have val := congrArg Fin.val eq
    rw [allowed.2.2.1,Fin.val_castLE] at val
    have := j.isLt
    omega
  have newRows := added_of_composite S t ht hscale hord W next allowed.1 additionsBase allowed.2.2.2.2 new.2.2.2.1.2
  let tail (a : ℕ) := a + testedTailIndex source C (free.comp next) ok'
  have tailStrict : StrictMono tail := fun _ _ h => Nat.add_lt_add_right h _
  have points (a : ℕ) : J.anchors.point a = point W (tail a) := new.2.2.2.2.2.2.2.choose_spec.choose_spec.1 a
  refine ⟨_,_,J.anchors,H,g,sub,tail,rfl,rfl,⟨allowed.2.2.1,allowed.2.2.2.1⟩,
    realFormal.1,realFormal.2,testedRelativeRetention_commonRootTests source pos record S free eligible ok V next allowed.1 composite
      ok',
    positive source C (free.comp next) ok',rfl,rfl,rfl,tailStrict,subIndex,points,newRows,?_⟩
  filter_upwards [tailStrict.tendsto_atTop.eventually (tested_slice source C (free.comp next) ok')] with a room x near fixed
  have atFree : J.field.freeInput (J.anchors.point a) = fun j => W.flag.sequence.scale (tail a) (W.signature.freeNode j) := by
    funext j
    change J.anchors.point a (Fin.natAdd W.ordinaryCount j) = _
    rw [points,point,Fin.append_right]
  apply room x
  · exact atFree ▸ near
  · intro j
    exact (fixed j).trans (congrFun atFree ((free.comp next) j))

#print axioms relative_real_formal_of_eligible

end Refinement
end Hilbert16.CleanRoom
