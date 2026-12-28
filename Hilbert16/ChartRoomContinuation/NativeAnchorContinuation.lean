import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.HeldPreparationLists
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.SelectedEntryPrefixes
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.MatchingCoveredGrowth
import Hilbert16.ChartRoomContinuation.ResponseGrowth
import Hilbert16.ChartRoomContinuation.RetainedInputCoverage
import Hilbert16.ChartRoomContinuation.RetargetedResponseGrowth
import Hilbert16.ChartRoomContinuation.RootAnchorGrowth
import Hilbert16.FramePolynomial.NumericalRestriction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FrameBackgrounds
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.Histories
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputFamily
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.RequestUnion
/-! # Continuation of the retargeted chart anchor histories -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.LocalElimination Hilbert16.OwningSymbols

/-- A differentiated state obtained by restricting a native history to a
request with the same retained joins. Growth is certified on the restricted
state for each demand included in its request.
Source: `03-separation.tex:91–112,141–147,1211–1287`, `04-calculus.tex:34–77`. -/
structure RetargetedChartHistory
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (D : PacketData C) (s : PacketPathState C) where
  native : D.availability.History
  extension : LaterRequestExtension s.request (D.availability.state native).request
  joins : (D.availability.state native).request.retainedJoins = s.request.retainedJoins
  test : s.family.test () =
    retainedInputTest ((D.availability.state native).family.test ()) extension.1
  lift : (s.evaluation ()).lift = ((D.availability.state native).evaluation ()).lift
  growth : ∀ L, L.Refines s.request →
    PacketLabelGrowth s.family s.evaluation L (D.uniform_forward_anchors.growthBound L)

/-- The chart's plan is an extension at all the retained joins of its public
request. Source: `03-separation.tex:106–112,132–147`, `04-calculus.tex:34–42`. -/
theorem chartFramePacket_working_later
    {a m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {C : RealFlagCoordinates F n b} {A : PrimitiveFlagMap model C}
    {word : List (Fin a)} {E : FlagChartExtension C} {V : Set (Space k)}
    (P : ChartFramePacket A word E V) (R : PacketRequest m n k b) :
    LaterRequestExtension R (P.data.plan R).working := by
  obtain ⟨_, epsilon, norms⟩ := P.plan_joinControls R
  exact ⟨(P.data.plan R).refines, fun j hj => (epsilon j hj).ge,
    (P.data.plan R).buffer_requests, (P.data.plan R).safe_interval, (P.data.plan R).collar_window,
    norms, fun t ht _ => (P.plan_items R).1 t ht⟩

private theorem later_trans {m n k : ℕ} {b : Space n} {R S T : PacketRequest m n k b}
    (first : LaterRequestExtension R S) (second : LaterRequestExtension S T) :
    LaterRequestExtension R T := by
  refine ⟨first.1.trans second.1, ?_, ?_, second.2.2.2.1.trans first.2.2.2.1,
    first.2.2.2.2.1.trans second.2.2.2.2.1, ?_, ?_⟩
  · intro j hj
    exact (first.2.1 j hj).trans (second.2.1 j (first.1.2.1 hj))
  · intro p hp
    exact second.2.2.1 p (first.2.2.1 p hp)
  · intro r hr hn j hj l hl
    by_cases inS : r ∈ S.normalizations
    · exact first.2.2.2.2.2.1 r inS hn j hj l hl
    · exact second.2.2.2.2.2.1 r hr inS j (first.1.2.1 hj) l hl
  · intro t ht hj
    exact first.2.2.2.2.2.2 t (second.2.2.2.2.2.2 t ht (first.1.2.1 hj)) hj

private theorem native_later_union {m n k : ℕ} {b : Space n} {S H R : PacketRequest m n k b}
    (extension : LaterRequestExtension S H) (joins : H.retainedJoins = S.retainedJoins)
    (later : LaterRequestExtension S R) (kept : HeldDemandsKept S R) :
    ∃ Q, LaterRequestExtension H Q ∧ HeldDemandsKept H Q ∧ R.Refines Q ∧
      Q.retainedJoins = R.retainedJoins ∧ R.collarWindowConstant ≤ Q.collarWindowConstant := by
  classical
  let Q : PacketRequest m n k b :=
    { unionReq H R with angularBufferPowers := H.angularBufferPowers ++ R.angularBufferPowers }
  have nativeJoin (j : Fin m) (hj : j ∈ H.retainedJoins) : j ∈ S.retainedJoins := joins ▸ hj
  have join_sub : H.retainedJoins ⊆ R.retainedJoins := by
    intro j hj
    exact later.1.2.1 (nativeJoin j hj)
  refine ⟨Q, ⟨unionReq_refines_left H R, ?_, ?_, min_le_left _ _, le_max_left _ _, ?_, ?_⟩,
    ?_, unionReq_refines_right H R, Finset.union_eq_right.mpr join_sub, le_max_right _ _⟩
  · intro j hj
    exact le_min le_rfl ((extension.1.2.2.2.2.2.1 j).trans (later.2.1 j (nativeJoin j hj)))
  · intro p hp
    exact List.mem_append_left _ hp
  · intro r hr hn j hj l hl
    have inR : r ∈ R.normalizations := by
      exact (Finset.mem_union.mp hr).resolve_left hn
    have notS : r ∉ S.normalizations := fun h => hn (extension.1.2.2.2.2.2.2.2.1 h)
    exact later.2.2.2.2.2.1 r inR notS j (nativeJoin j hj) l hl
  · intro t ht hj
    rcases List.mem_append.mp ht with h | h
    · exact h
    · exact extension.1.2.2.2.2.2.2.1 t (later.2.2.2.2.2.2 t h (nativeJoin _ hj))
  · have native : HeldPreparationItems H R :=
      HeldPreparationItems.monoLists ⟨kept.items, kept.entries⟩ extension.1.listsItems
        extension.1.2.2.2.2.2.2.2.1 joins.subset
    have own : HeldPreparationItems H H :=
      have same : HeldDemandsKept H H := HeldDemandsKept.of_items_subset Finset.Subset.rfl Finset.Subset.rfl
        (fun _ mem => mem) (fun _ mem => mem) Finset.Subset.rfl
      ⟨same.items, same.entries⟩
    have paid : HeldPreparationItems H { R with normalizations := H.normalizations ∪ R.normalizations } := by
      refine ⟨⟨native.1.labels, native.1.uses, ?_, native.1.transitions, native.1.earlierTransitions⟩, native.2⟩
      intro j joined r listed
      exact (Finset.mem_union.mp listed).elim Or.inl (native.1.normalizations j joined r)
    have both : HeldPreparationItems H Q :=
      own.union paid (fun _ => Finset.mem_union.mp) (fun _ => List.mem_append.mp)
        (fun _ => List.mem_append.mp) Finset.Subset.rfl
    refine ⟨?_, both.1, both.2⟩
    intro retained
    have visible : S.retainedJoins.Nonempty := joins ▸ retained
    change H.derivatives ∪ R.derivatives ⊆ H.derivatives
    exact Finset.union_subset Finset.Subset.rfl ((kept.words visible).trans extension.1.2.2.1)

/-- The anchor histories remain continuable after retargeting. The native
successor serves the union of the native and visible demands. Its working
request, made public for one further native step, gives the growth bound for
every demand of the returned state. Both native steps keep the earlier joins.
Source: `03-separation.tex:91–112,141–147,1211–1287`,
`04-calculus.tex:34–77,288–310`. -/
theorem chartFramePacket_nativeHistory_continue
    {a m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {C : RealFlagCoordinates F n b} {A : PrimitiveFlagMap model C}
    {word : List (Fin a)} {E : FlagChartExtension C} {V : Set (Space k)}
    (P : ChartFramePacket A word E V) :
    ContinuationClosedAtJoins (fun s => Nonempty (RetargetedChartHistory P.data s)) := by
  intro s selected R later covered
  obtain ⟨old⟩ := selected
  let D := P.data
  let H := D.availability
  let h := old.native
  let t := H.state h
  obtain ⟨Q, laterQ, coveredQ, demandQ, joinsQ, windowQ⟩ := native_later_union old.extension old.joins later covered
  let h₁ := H.next h Q laterQ coveredQ
  let t₁ := H.state h₁
  let J := t₁.request
  have laterJ : LaterRequestExtension J J :=
    ⟨J.refines_refl, fun _ _ => le_rfl, fun _ hp => hp, le_rfl, le_rfl,
      fun _ hr hn => (hn hr).elim, fun _ ht _ => ht⟩
  have coveredJ : HeldDemandsKept J J :=
    HeldDemandsKept.of_items_subset Finset.Subset.rfl Finset.Subset.rfl
      (fun _ mem => mem) (fun _ mem => mem) Finset.Subset.rfl
  let h₂ := H.next h₁ J laterJ coveredJ
  let t₂ := H.state h₂
  have later₂ : LaterRequestExtension J t₂.request := H.compatible h₁ J laterJ coveredJ
  obtain ⟨R₀, request₁⟩ := (P.states h₁).2.2
  let W := (P.data.plan R₀).working
  have laterW : LaterRequestExtension W t₂.request := by
    change LaterRequestExtension (P.data.plan R₀).working t₂.request
    rw [← request₁]
    exact later₂
  obtain ⟨B, base, tests, threshold, baseLift, original, growthB⟩ :=
    exists_retainedInputFamily_growth_with_evaluation t₂.family t₂.evaluation laterW.1
  have baseCoverage : PacketFamilyCoverage B base :=
    PacketFamilyCoverage.retainedInput laterW.1 tests threshold original
      (PacketFamilyCoverage.of_bounds t₂.bounds.toUniformPacketBounds)
  have chart (u : Unit) : ChartTestRooms E (B.test u) := by
    cases u
    rw [congrFun tests ()]
    exact RequestBoundsRestriction.chartRooms_weaken laterW.1 (P.states h₂).2.1
  have covers : B.Covers (D.plan R₀).comparisons := by
    rw [P.comparisons R₀]
    intro e he
    cases he
  choose seed seedLift seedChart using fun u : Unit =>
    ControlledResponse.fill_frame_backgrounds P (base u)
  obtain ⟨evaluation, ⟨bounds⟩, evalLift, _⟩ :=
    P.chart_bounds R₀ Unit B covers chart seed seedChart
  have evalBase (u : Unit) : (evaluation u).lift = (base u).lift :=
    (evalLift u).trans (seedLift u)
  let s' : PacketPathState P.core := ⟨W, B, evaluation, bounds⟩
  have req : s'.request = J := request₁.symm
  have kept : s'.family.test () = retainedInputTest (t₂.family.test ()) laterW.1 := congrFun tests ()
  have lift : (s'.evaluation ()).lift = (t₂.evaluation ()).lift :=
    (evalBase ()).trans (baseLift ())
  have joins₁ : J.retainedJoins = R.retainedJoins :=
    (H.extension_joins h Q laterQ coveredQ).trans joinsQ
  have joins₂ : t₂.request.retainedJoins = J.retainedJoins := H.extension_joins h₁ J laterJ coveredJ
  have grows (L : PacketRequest m n k b) (demand : L.Refines s'.request) :
      PacketLabelGrowth s'.family s'.evaluation L (D.uniform_forward_anchors.growthBound L) := by
    have demandJ : L.Refines J := req ▸ demand
    have nativeGrowth := labelGrowth_of_growthExtensions D.uniform_forward_anchors.growthBound_sameShape
      (D.uniform_forward_anchors.next_growth h₁ J laterJ coveredJ) demandJ
    exact labelGrowth_of_matching_covered_lifts (P.data.plan R₀) B evaluation base evalBase L
      demand.growthDemand (PacketFamilyCoverage.of_bounds bounds.toUniformPacketBounds)
      baseCoverage (growthB L _ nativeGrowth)
  have again : RetargetedChartHistory D s' :=
    ⟨h₂, laterW, joins₂.trans (congrArg PacketRequest.retainedJoins req).symm, kept, lift, grows⟩
  have cut_old (sign : Bool) (j : Fin m) :
      ((t.family.test ()).geometry.room sign j).start ≤ ((s.family.test ()).geometry.room sign j).start := by
    rw [(t.family.test ()).geometry.common_start, old.test]
    exact (t.family.test ()).commonStart_le_weakenCut old.extension.1
  have cut₂ (sign : Bool) (j : Fin m) :
      ((t₂.family.test ()).geometry.room sign j).start ≤ ((s'.family.test ()).geometry.room sign j).start := by
    rw [(t₂.family.test ()).geometry.common_start, kept]
    exact (t₂.family.test ()).commonStart_le_weakenCut laterW.1
  have cut₁ (sign : Bool) (j : Fin m) :
      ((t₁.family.test ()).geometry.room sign j).start ≤ ((s'.family.test ()).geometry.room sign j).start := by
    rw [(t₁.family.test ()).geometry.common_start, (t₁.family.test ()).geometry_backstep,
      (s'.family.test ()).geometry.common_start, (s'.family.test ()).geometry_backstep,
      congrArg PacketRequest.backstep req, kept]
    exact sub_le_sub_right (H.anchor h₁ J laterJ coveredJ) _
  have member_old (j : Fin m) (hj : j ∈ s.request.retainedJoins) : j ∈ t.request.retainedJoins := by
    rw [old.joins]
    exact hj
  have member₁ (j : Fin m) (hj : j ∈ s.request.retainedJoins) : j ∈ J.retainedJoins :=
    (H.compatible h Q laterQ coveredQ).1.2.1 (member_old j hj)
  have same : SamePacketPath (s.family.test ()) (s'.family.test ()) := by
    obtain ⟨free₁, log₁, bg₁, cap₁, anchor₁, ord₁⟩ := H.same_path h Q laterQ coveredQ
    obtain ⟨free₂, log₂, bg₂, cap₂, anchor₂, ord₂⟩ := H.same_path h₁ J laterJ coveredJ
    rw [old.test, kept]
    exact ⟨free₁.trans free₂, log₁.trans log₂, bg₁.trans bg₂, cap₁.trans cap₂,
      anchor₁.trans anchor₂, ord₁.trans ord₂⟩
  refine ⟨s', ⟨again⟩, ⟨?_, ?_, ?_, same, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [req]
    exact demandQ.trans (H.requested h Q laterQ coveredQ)
  · rw [req]
    exact later_trans old.extension (H.compatible h Q laterQ coveredQ)
  · rw [req]
    exact joins₁
  · rw [old.test, kept]
    exact (H.anchor h Q laterQ coveredQ).trans (H.anchor h₁ J laterJ coveredJ)
  · exact lift.trans ((H.lifts h₁ J laterJ coveredJ).trans ((H.lifts h Q laterQ coveredQ).trans old.lift.symm))
  · intro sign j hj
    have first := H.joins h Q laterQ coveredQ sign j (member_old j hj)
    have second := H.joins h₁ J laterJ coveredJ sign j (member₁ j hj)
    refine ⟨?_, ?_⟩
    · rw [kept, old.test]
      exact second.1.trans first.1
    · intro u newest oldest
      have middle := (cut₁ sign j).trans_lt newest
      rw [kept, old.test]
      exact (second.2 u ((cut₂ sign j).trans_lt newest) middle).trans
        (first.2 u middle ((cut_old sign j).trans_lt oldest))
  · intro sign j hj next z hz oldest
    have middle := (cut₁ sign j).trans_lt hz.1.1
    have in₂ : z ∈ ((t₂.family.test ()).geometry.room sign j).collar := by
      rw [kept] at hz
      exact (t₂.family.test ()).weaken_collar_subset laterW.1 hz
    have in₁ := H.join_collars h₁ J laterJ coveredJ sign j (member₁ j hj) next z in₂ middle
    have oldNative := H.join_collars h Q laterQ coveredQ sign j (member_old j hj) next z in₁
      ((cut_old sign j).trans_lt oldest)
    have past : (t.family.test ()).workingAnchor - s.request.backstep < z.re := by
      rw [old.test] at oldest
      exact oldest
    rw [old.test]
    change z ∈ (((t.family.test ()).geometry.restrictStart
      ((t.family.test ()).workingAnchor - s.request.backstep)
      ((t.family.test ()).commonStart_le_weakenCut old.extension.1)).room sign j).collar
    rw [AngularGeometry.restrictStart_collar]
    exact ⟨oldNative, past⟩
  · rw [req]
    exact windowQ.trans (H.collar_window h Q laterQ coveredQ)

#print axioms chartFramePacket_nativeHistory_continue

end Hilbert16.InversePackets.DatumEstimates
