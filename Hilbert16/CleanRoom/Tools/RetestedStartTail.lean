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
import Hilbert16.CleanRoom.Tools.ClosedRetest
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.IncludedRetest
import Hilbert16.CleanRoom.Tools.NamedReplayAdvance
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.RealizationSelectTail
import Hilbert16.CleanRoom.Tools.RelativePrimitiveLibrary
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
/-! # The retested start keeps a tail of selections

The retested start of a calculation whose operations after the last
restriction are selections ends with a restriction followed only by
selections. Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option backward.isDefEq.respectTransparency false in
/-- The retested start of `retested_start_through`, whose chart ends with a
restriction followed only by selections when the retested calculation does. -/
theorem retested_start_through_tail (calculus : Packages.FormulaPacketClosure source)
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
      (∀ strict : Bool, out.ClosedThrough (v ∘ w) strict) ∧
      (∀ strict : Bool, out.ClosedThroughFront (v ∘ w) strict) ∧
      (Instruction.SelectTail E.instructions → Instruction.SelectTail V.instructions) := by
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
  have baseFront : ∀ strict : Bool, p'.ClosedThroughFront (E.first.indexAt E E.first_earlier ∘ v) strict := by
    intro strict
    refine ⟨stage, ?_, (base strict).2.2⟩
    rw [E.first_empty]
    exact Retention.ClosedPairsFront.of_quiet (Retention.PairedPaths.nil_quiet steps)
      (Retention.cut_to_room_records ((Endpoint.indexAt_strictMono E.first_earlier).comp hv) data data' records)
  apply Reached.elim (E.first_earlier.replay_named_suffix_tail p' calculus arrays hv first' data' g
    inserted corrected)
  rintro V ⟨⟨out, w, same, dataOut, ⟨prior, _⟩, closedOut⟩, tail⟩
  refine V.reached _ ⟨prior.first_eq.symm.trans first', out, w,
    Retention.sameInsertion_trans same inserted, dataOut, fun strict => closedOut.1 strict (base strict),
    fun strict => closedOut.2 strict (baseFront strict),
    fun h => tail ?_⟩
  rw [E.first_empty, List.length_nil, List.drop_zero]
  exact h

#print axioms retested_start_through_tail

end Hilbert16.CleanRoom
