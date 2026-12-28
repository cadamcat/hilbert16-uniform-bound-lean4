import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestSingleNarrow
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedRetest
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CorrectedAtSelection
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.IncludedRetest
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.NamedReplaySuffix
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.RelativePrimitiveLibrary
import Hilbert16.CleanRoom.Tools.RetestAlongHistory
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestPrimitiveSlice
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The first chart of a retest and its closed replay

Every first chart contains the unit slice about the free inputs of its
anchors. A primitive comparison of first charts, selected on a common
tail, replays the first chart of the old history with exact hits and
the added inputs of the new first chart; the old history is then
replayed from it, and the replay is a closed start in pairing form of
either strength.
Source: `03-separation.tex:91–93`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:233–239,254–262,598–605,636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem Origin.unitSliceAt {U : Type} {M K N : ℕ} {G : FlagSignature M K}
    {c : Space N} {X : RealPacketField U G N c} {B : PacketRegimeWitness X.core}
    (O : Origin source X B) :
    ∀ᶠ a in atTop, ∀ x : Space K, dist x (X.freeInput (B.point a)) < 1 →
      (∀ j, x (O.oldFree j) = X.freeInput (B.point a) (O.oldFree j)) → x ∈ X.core.freeDomain := by
  cases O with
  | initial positive _ =>
    refine Eventually.of_forall fun a x _ same => ?_
    have eq : x = (prepareUniform P source.1.uniform).freeInput (A.point a) := funext same
    rw [eq]
    exact ((P.core.real_domain_product _).mp (A.admissible a)).2
  | expanded positive S free allowed ok =>
    let test := Refinement.tested source S free ok
    let shift : ℕ → ℕ := fun a => a + test.2.2.2.2.2.2.2.choose
    have hs : StrictMono shift := fun _ _ h => Nat.add_lt_add_right h _
    have points := test.2.2.2.2.2.2.2.choose_spec.choose_spec.1
    have room := Refinement.tested_slice source S free ok
    filter_upwards [hs.tendsto_atTop.eventually room] with a ha x near same
    have eq : (Refinement.field source S free ok).freeInput
        ((Refinement.anchors source S free ok).point a) =
        fun j => S.flag.sequence.scale (shift a) (S.signature.freeNode j) := by
      change packetFreeInput (test.2.2.2.2.2.2.2.choose_spec.choose.point a) = _
      rw [points a]
      funext j
      simp [Refinement.point, packetFreeInput, shift]
    rw [eq] at near same
    exact ha x near same

private theorem StageChain.unitSliceAt {U : Type} {M K N d : ℕ} {G : FlagSignature M K}
    {c : Space N} {Y : Fin (d + 1) → RealPacketField U G N c}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k ↪o Fin K}
    (H : StageChain source free Y B) (initial : H.path = []) :
    ∀ᶠ a in atTop, ∀ x : Space K, dist x ((Y 0).freeInput (B.point a)) < 1 →
      (∀ j, x (free j) = (Y 0).freeInput (B.point a) (free j)) → x ∈ (Y 0).core.freeDomain := by
  cases H <;> try simp [StageChain.path, Position.append] at initial
  rename_i origin eq
  rw [eq]
  exact origin.unitSliceAt

/-- Every first chart contains the unit slice about the free inputs of its
anchors, with its original free inputs fixed. -/
private theorem Endpoint.unitSliceAt (E : Endpoint source) (empty : E.path = []) :
    ∀ᶠ a in atTop, ∀ x : Space E.k,
      dist x (E.field.freeInput (E.anchors.point a)) < 1 →
      (∀ i, x (E.oldFree i) = E.field.freeInput (E.anchors.point a) (E.oldFree i)) →
      x ∈ E.field.core.freeDomain := by
  rcases E with ⟨Tag,M,K,N,d,G,c,Y,B,⟨oldFree,H⟩⟩
  exact H.unitSliceAt empty

theorem Endpoint.firstSlice (J : Endpoint source) : J.FirstSlice :=
  J.first.unitSliceAt J.first_empty

namespace Retention

set_option backward.isDefEq.respectTransparency false in
/-- A primitive comparison of first charts, selected on a common tail of its
matching, replays the first chart of the old history: it is a front run with
exact hits on the old clock, the added inputs of the new first chart, and an
empty pairing. -/
theorem Primitive.firstReplay {E J : Endpoint source} {g : Retention E.first J} {s u v : ℕ → ℕ}
    (prim : g.Primitive s) (hu : StrictMono u)
    (tick : ∀ a, J.index (u a) = E.index (v a)) :
    ∃ (w : ℕ → ℕ) (hw : StrictMono w),
      (J.selectAnchors (u ∘ w) (hu.comp hw)).first = J ∧
      (∀ i ∈ (J.selectAnchors (u ∘ w) (hu.comp hw)).instructions, i.Front) ∧
      (∀ y ∈ (J.selectAnchors (u ∘ w) (hu.comp hw)).path, QuietCut y) ∧
      (g.selectRefined (hu.comp hw)).FrontMatch ∧
      (g.selectRefined (hu.comp hw)).NamedReplayData J
        (E.first.indexAt E E.first_earlier ∘ (v ∘ w)) (u ∘ w) := by
  obtain ⟨N, late⟩ := eventually_atTop.mp (hu.tendsto_atTop.eventually
    (prim.2.2.2.1.2.1.and prim.2.2.2.1.2.2.1))
  let w (a : ℕ) := a + N
  have hw : StrictMono w := fun _ _ h => Nat.add_lt_add_right h _
  have ready (a : ℕ) := late (w a) (Nat.le_add_left N a)
  have align : s ∘ (u ∘ w) = E.first.indexAt E E.first_earlier ∘ (v ∘ w) := by
    funext a
    apply E.first.history.strict.injective
    exact (ready a).2.symm.trans ((tick (w a)).trans (congrFun E.first_earlier.index_eq (v (w a))))
  have chron := g.chronological_initialSelect (hu.comp hw) prim
  rw [align] at chron
  have none : J.instructions = [] := by simp [Endpoint.instructions, prim.2.1]
  have ins : (J.selectAnchors (u ∘ w) (hu.comp hw)).instructions = J.instructions ++ [.select] :=
    J.history.subsequence_instructions (u ∘ w) (hu.comp hw)
  have path : (J.selectAnchors (u ∘ w) (hu.comp hw)).path = Position.append J J.path .select id (u ∘ w) := by
    cases J
    rfl
  have one : (J.selectAnchors (u ∘ w) (hu.comp hw)).path = [⟨J, .select, id, u ∘ w⟩] := by
    rw [path, prim.2.1]
    rfl
  refine ⟨w, hw, (J.first_selectAnchors (u ∘ w) (hu.comp hw)).trans (by simp [Endpoint.first, prim.2.1]),
    ?_, ?_, prim.frontMatch, chron.2.1, chron.1, prim.matchesAlongFree, prim.backgroundSeries, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [ins, none, List.nil_append, List.mem_singleton] at hi
    rw [hi]
    trivial
  · intro y hy
    rw [one, List.mem_singleton] at hy
    rw [hy]
    exact QuietCut.of_select rfl
  · unfold EmbeddedFreeSteps
    rw [E.first_empty, one]
    exact .quiet ⟨trivial, trivial⟩ .nil
  · intro a
    exact (ready a).1.trans (congrArg E.first.anchors.point (congrFun align a))
  · intro a
    refine ⟨rfl, fun i l eq _ => ?_, fun i l eq _ => ?_⟩
    · obtain rfl : i = l := Fin.ext eq
      rfl
    · obtain rfl : i = l := Fin.ext eq
      rfl
  · change J.history.chain.cutsAdmit _
    exact J.history.chain.cutsAdmit_of_empty prim.2.1 _

end Retention

set_option backward.isDefEq.respectTransparency false in
/-- The retested start is a closed start in pairing form of either strength:
`retested_start_closed`, read before forgetting the pairing. -/
theorem retested_start_through (calculus : Packages.FormulaPacketClosure source)
    (arrays : PureSelectedGraphArrays source) {E D J : Endpoint source} (p : Retention E.first D)
    {u v : ℕ → ℕ} (hv : StrictMono v) (first : D.first = J)
    (front : ∀ i ∈ D.instructions, i.Front) (records : ∀ y ∈ D.path, QuietCut y) (compared : p.FrontMatch)
    (data : p.NamedReplayData J (E.first.indexAt E E.first_earlier ∘ v) u)
    (g : Retention E.first J) (inserted : p.sameInsertion g)
    (corrected : FloorPlan.correctedAt (V := E) g v u)
    (rows : ∀ i : Fin D.m, i ∉ range p.node →
      ∃ f : Space (D.n - E.first.n) → ℝ, AnalyticAt ℝ f 0 ∧ EndRow J (D.n - E.first.n) f i.val) :
    Reached source fun V => V.first = J ∧ ∃ (out : Retention E V) (w : ℕ → ℕ),
      out.sameInsertion g ∧ out.NamedReplayData J (v ∘ w) (u ∘ w) ∧
      ∀ strict : Bool, out.ClosedThrough (v ∘ w) strict := by
  obtain ⟨U, W, cut, points, data', maps⟩ := Retention.NamedReplayData.cut_to_room p data
  let D' := D.narrowTo U W cut points
  let p' := p.narrowRight cut points
  have first' : D'.first = J := (D.first_narrowTo U W cut points).trans first
  have front' : ∀ i ∈ D'.instructions, i.Front := by
    intro i hi
    rw [D.narrowTo_instructions U W cut points] at hi
    rcases List.mem_append.mp hi with old | new
    · exact front i old
    · rw [List.mem_singleton.mp new]
      trivial
  have match' : p'.FrontMatch := by
    obtain ⟨_, erase, real⟩ := compared
    exact ⟨data'.room, erase, fun x hx hp => real x ((cut.choose 0).2.2.2 hx) hp⟩
  have room' : p'.FrontRoom := fun _ => ⟨fun i hi => Or.inl (front' i hi), match', maps⟩
  have self : p'.sameInsertion p' := ⟨HEq.rfl, HEq.rfl, data'.passive, rfl⟩
  have key : ∀ {X₁ X₂ : Endpoint source} (_ : X₁ = X₂) (h : Retention X₁ D'), h.FrontMatch →
      MapsTo h.project D'.field.core.realDomain X₁.field.core.realDomain → p'.sameInsertion h →
      ∃ h' : Retention X₂ D', h'.FrontMatch ∧ p'.sameInsertion h' ∧
        MapsTo h'.project D'.field.core.realDomain X₂.field.core.realDomain := by
    intro X₁ X₂ eq h a c d
    subst eq
    exact ⟨h, a, d, c⟩
  obtain ⟨g', match'', place, maps'⟩ := key E.first_earlier.first_eq.symm p' match' maps self
  have sizes : J.n - E.first.n = D.n - E.first.n := inserted.2.2.2
  have nJ : E.first.n ≤ J.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding g.ordinary
  have rows' : p'.FrontRows := by
    refine ⟨J, ⟨first' ▸ D'.first_earlier, fun i hi => ?_⟩, by change D.n - E.first.n ≤ J.n; omega,
      fun i hi => rows i hi⟩
    rw [← first'] at hi
    simp [Endpoint.instructions, D'.first_empty] at hi
  have stage : p'.FrontStage (E.first.indexAt E E.first_earlier ∘ v) :=
    ⟨data'.stage, data'.passive, data'.room, room', ⟨D', g', ⟨Or.inl rfl, fun i hi => .inl (front' i hi)⟩, match'', place, maps'⟩,
      rows'⟩
  have steps := data'.steps
  unfold Retention.EmbeddedFreeSteps at steps
  rw [E.first_empty] at steps
  have base : ∀ strict : Bool, p'.ClosedThrough (E.first.indexAt E E.first_earlier ∘ v) strict := by
    intro strict
    refine ⟨stage, ?_, ?_⟩
    · rw [E.first_empty]
      exact Retention.ClosedPairs.of_quiet (Retention.PairedPaths.nil_quiet steps)
        (Retention.cut_to_room_records ((Endpoint.indexAt_strictMono E.first_earlier).comp hv) data data' records)
    · intro _
      rw [(E.first.empty_frame E.first_empty).1, Endpoint.d_eq_zero_of_front front']
  apply Reached.elim (E.first_earlier.replay_named_suffix_closed p' calculus arrays hv first' data' g
    inserted corrected)
  rintro V ⟨out, w, same, dataOut, ⟨prior, _⟩, closedOut⟩
  exact V.reached _ ⟨prior.first_eq.symm.trans first', out, w,
    Retention.sameInsertion_trans same inserted, dataOut, fun strict => closedOut.1 strict (base strict)⟩

#print axioms Endpoint.firstSlice
#print axioms Retention.Primitive.firstReplay
#print axioms retested_start_through

end Hilbert16.CleanRoom
