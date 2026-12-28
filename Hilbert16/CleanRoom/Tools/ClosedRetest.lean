import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestSingleNarrow
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.IncludedRetest
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.NamedReplaySuffix
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.RelativePrimitiveLibrary
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RoomHistory
/-! # The retested start is closed

The old history is replayed from its first chart onto the new chart cut to
the preimage of the old first room. The cut chart is a front run on which the
first charts are compared, and every replayed operation is paired through the
comparison of the stage before it, which is closed in turn.
Source: `03-separation.tex:91–93`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:233–239,254–262,636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Retention

/-- A pairing of no old operation has only quiet new ones. -/
theorem PairedPaths.nil_quiet {α : Type*} {β : Type*} {R : α → β → Prop} {Q : β → Prop} {ys : List β}
    (h : PairedPaths R Q [] ys) : ∀ y ∈ ys, Q y := by
  generalize hx : ([] : List α) = xs at h
  induction h with
  | nil => intro y hy; simp at hy
  | pair _ _ _ => exact absurd hx.symm (List.cons_ne_nil _ _)
  | @quiet y xs ys q _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact q
    · exact ih hx z hz

/-- Quiet operations alone form a closed pairing in front. -/
theorem ClosedPairs.of_quiet {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {last strict : Bool} :
    ∀ {ys : List (Position source (D.n+D.k))}, (∀ y ∈ ys, p.quietWithNames y.instruction) →
      (∀ y ∈ ys, QuietCut y) → ClosedPairs p s true last [] ys strict
  | [], _, _ => .nil
  | _ :: _, h, r => .quiet (cutRecord := r _ (List.mem_cons_self ..)) (cutPlaced := fun _ _ _ => .inl rfl)
      (h _ (List.mem_cons_self ..))
      (fun _ => .inl rfl)
      (ClosedPairs.of_quiet (fun y hy => h y (List.mem_cons_of_mem _ hy))
        (fun y hy => r y (List.mem_cons_of_mem _ hy)))

end Retention

/-- A front run of selections and cuts stores no name. -/
theorem Endpoint.d_eq_zero_of_front {D : Endpoint source} (front : ∀ i ∈ D.instructions, i.Front) :
    D.d = 0 := by
  rw [← D.scalarStores]
  unfold Position.scalarStores
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
  have hf := front q.instruction (List.mem_map.mpr ⟨q, hq, rfl⟩)
  generalize q.instruction = i at hf ⊢
  cases i <;> simp_all [Instruction.Front, Instruction.scalarStores]

set_option backward.isDefEq.respectTransparency false in
/-- The positions of a chart cut to the preimage of the old first room carry the
records of their quiet cuts once those of the chart do: the last cut holds every
point whose retained free inputs lie in the old first room, on the old first chart
hit exactly by the projected anchors.
Source: `03-separation.tex:91–93`, `04-calculus.tex:1121–1125`. -/
theorem Retention.cut_to_room_records {E D J : Endpoint source} {p : Retention E.first D}
    {sub track : ℕ → ℕ} (hsub : StrictMono sub) (data : p.NamedReplayData J sub track)
    {U : Set (Space D.n)} {W : Set (Space D.k)} {cut : Stage.cuttable D.slots U W}
    {points : ∀ a, D.anchors.point a ∈ productSet U W}
    (data' : (p.narrowRight cut points).NamedReplayData J sub track)
    (records : ∀ y ∈ D.path, QuietCut y) :
    ∀ y ∈ (D.narrowTo U W cut points).path, QuietCut y := by
  rw [D.narrowTo_path U W cut points]
  intro y hy
  rcases List.mem_append.mp hy with old | last
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp old
    exact records q hq
  · rw [List.mem_singleton.mp last]
    have keeps : ∀ x ∈ D.field.core.freeDomain, x ∘ p.free ∈ E.first.field.core.freeDomain → x ∈ W := by
      have c := data'.cuts
      change D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.first.field.core.freeDomain) ∧
        ∀ x ∈ D.field.core.freeDomain, x ∘ p.free ∈ E.first.field.core.freeDomain → x ∈ W at c
      exact c.2
    refine QuietCut.of_preimage (M := E) p hsub (Eventually.of_forall data.hits) ?_
    intro U' W' hy' v hv hv'
    have hy'' : Instruction.narrow U W = Instruction.narrow U' W' := hy'
    obtain ⟨_, _, _, w⟩ := Instruction.narrow.inj hy''
    rw [← eq_of_heq w]
    exact keeps v hv hv'

set_option backward.isDefEq.respectTransparency false in
/-- The retested start is closed: replay the old history from its first chart
onto the new chart cut to the preimage of the old first room. The cut chart is
the front chart, and each replayed operation is paired through the closed
comparison of the stage before it.
Source: `03-separation.tex:91–93`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:233–239,254–262,636–659`. -/
theorem retested_start_closed (calculus : Packages.FormulaPacketClosure source)
    (arrays : PureSelectedGraphArrays source) {E D J : Endpoint source} (p : Retention E.first D)
    {u v : ℕ → ℕ} (hv : StrictMono v) (first : D.first = J)
    (front : ∀ i ∈ D.instructions, i.Front) (records : ∀ y ∈ D.path, QuietCut y) (compared : p.FrontMatch)
    (data : p.NamedReplayData J (E.first.indexAt E E.first_earlier ∘ v) u)
    (g : Retention E.first J) (inserted : p.sameInsertion g)
    (corrected : FloorPlan.correctedAt (V := E) g v u)
    (rows : ∀ i : Fin D.m, i ∉ range p.node →
      ∃ f : Space (D.n - E.first.n) → ℝ, AnalyticAt ℝ f 0 ∧ EndRow J (D.n - E.first.n) f i.val) :
    Reached source fun V => V.first = J ∧ ∃ (out : Retention E V) (w : ℕ → ℕ),
      out.sameInsertion g ∧ out.NamedReplayData J (v ∘ w) (u ∘ w) ∧ out.Closed (v ∘ w) := by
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
  have base : p'.ClosedThrough (E.first.indexAt E E.first_earlier ∘ v) := by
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
    Retention.sameInsertion_trans same inserted, dataOut, (closedOut.1 true base).closed⟩

#print axioms Retention.PairedPaths.nil_quiet
#print axioms Retention.ClosedPairs.of_quiet
#print axioms retested_start_closed

end Hilbert16.CleanRoom
