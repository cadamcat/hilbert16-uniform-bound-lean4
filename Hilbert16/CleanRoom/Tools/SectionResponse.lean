import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedLiftParent
import Hilbert16.CleanRoom.Tools.ClosedMatchedSections
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompletedComparedSection
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.ExactReplayCut
import Hilbert16.CleanRoom.Tools.ExactReplayCutNear
import Hilbert16.CleanRoom.Tools.MatchedPrefixReplay
import Hilbert16.CleanRoom.Tools.MatchedSectionGeometry
import Hilbert16.CleanRoom.Tools.PromotionSectionProjection
import Hilbert16.CleanRoom.Tools.PromotionSectionRowLibrary
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.PrefixSupport
/-! # The response seen from the section of the parent

A calculation on a closed start reads its lower start from an ambient parent:
the lower start is reached from the section of the parent by selections and
product cuts. Seen from that section, these selections and cuts are the first
changes of the response, on the closed comparison of the two sections. The base
of the response is reached from the ambient section by selections. Both
segments are actual; the composite is read on a selected common product cut
with exact maps and clocks.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:233–262,383–401,636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem move_not_narrow {a l : ℕ} {b₀ : Space a} {c : Space l} (M : Move b₀ c)
    {n' k' : ℕ} (U : Set (Space n')) (W : Set (Space k')) : M.instruction ≠ .narrow U W := by
  cases M <;> intro h <;> cases h

/-- A product cut of an actual history cuts the free inputs of the history. -/
theorem Endpoint.narrow_free {E : Endpoint source} {n' k' : ℕ} {U : Set (Space n')} {W : Set (Space k')}
    (mem : Instruction.narrow U W ∈ E.instructions) : k' = E.k := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp mem
  have act := E.each_actual j _ hj
  have hk : (E.atStep j).k = E.k :=
    congrArg (fun x : Σ a b : ℕ, FlagSignature a b => x.2.1) (E.atStep_earlier j).frame_eq
  rw [← hk]
  generalize E.atStep j = D at act ⊢
  generalize E.atStep (j+1) = D' at act
  generalize hi : Instruction.narrow U W = i at act
  cases act
  case move =>
    rename_i M ok points
    exact absurd hi.symm (move_not_narrow M U W)
  all_goals first | (injection hi with _ hk'; exact hk') | injection hi

/-- A selection or a product cut of a chart with `k'` free inputs as a change. -/
def Instruction.frontChange (m' k' : ℕ) : Instruction → Change m' k'
  | .narrow (k := kk) U W => if h : kk = k' then .narrow U (cast (congrArg (fun a => Set (Space a)) h) W) else .select
  | _ => .select

/-- Selections and product cuts on the right free inputs are their own changes. -/
theorem frontChanges_instructions {m' k' : ℕ} :
    ∀ (rest : List Instruction), (∀ i ∈ rest, i.Front) →
      (∀ (n'' k'' : ℕ) (U : Set (Space n'')) (W : Set (Space k'')), Instruction.narrow U W ∈ rest → k'' = k') →
      (rest.map (Instruction.frontChange m' k')).flatMap Change.instructions = rest
  | [], _, _ => rfl
  | i :: rest, front, free => by
    have tail := frontChanges_instructions (m' := m') (k' := k') rest (fun j hj => front j (List.mem_cons_of_mem _ hj))
      (fun n'' k'' U W h => free n'' k'' U W (List.mem_cons_of_mem _ h))
    rw [List.map_cons, List.flatMap_cons, tail]
    have hi : i.Front := front i (by simp)
    cases i
    case select => rfl
    case narrow n'' k'' U W =>
      have hk := free n'' k'' U W (by simp)
      subst hk
      simp [Instruction.frontChange, Change.instructions]
    all_goals exact (hi : False).elim

namespace Retention

variable {W U J K : Endpoint source}

/-- A passive comparison carries the inclusion of a zero section to the inclusion
of the paired section. Source: `05-elimination.tex:233–262,636–659`. -/
theorem section_position (q : Retention W U) (r : Retention J K) (old : SectionOf W J)
    (new : SectionOf U K) (pass : q.Passive) (ins : q.sameInsertion r) (i : Fin (J.n+J.k)) :
    q.position (old.inclusion i) = new.inclusion (r.position i) := by
  obtain ⟨ordinary,_,free⟩ := q.matched_section_geometry r old new pass ins
  induction i using Fin.addCases with
  | left j =>
    simp only [Retention.position, SectionOf.inclusion, Fin.addCases_left]
    exact congrArg (Fin.castAdd U.k) (Fin.ext (ordinary j))
  | right j =>
    simp only [Retention.position, SectionOf.inclusion, Fin.addCases_right]
    exact congrArg (Fin.natAdd U.n) (Fin.ext (free j))

/-- A passive comparison carries the transverse slot of a zero section to the
transverse slot of the paired section. -/
theorem section_transverse (q : Retention W U) (r : Retention J K) (old : SectionOf W J)
    (new : SectionOf U K) (pass : q.Passive) (ins : q.sameInsertion r) :
    q.position old.transverseIndex = new.transverseIndex := by
  obtain ⟨_,last,_⟩ := q.matched_section_geometry r old new pass ins
  rw [SectionOf.transverseIndex, Retention.position, Fin.addCases_left]
  exact Fin.ext last

/-- The two zero sections commute with the projections of a passive comparison
and of its paired sections. Source: `05-elimination.tex:233–262,636–659`. -/
theorem section_project (q : Retention W U) (r : Retention J K) (old : SectionOf W J)
    (new : SectionOf U K) (pass : q.Passive) (ins : q.sameInsertion r) (x : Space (K.n+K.k)) :
    q.project (U.inputAt K new.2.2.2.1 x) = W.inputAt J old.2.2.2.1 (r.project x) := by
  funext j
  rcases old.cases_index j with rfl | ⟨i,rfl⟩
  · rw [q.project_eq,coordinateSelector_apply,q.section_transverse r old new pass ins,
      new.input_transverse,old.input_transverse]
  · rw [q.project_eq,coordinateSelector_apply,q.section_position r old new pass ins,
      old.input_inclusion,r.project_eq,coordinateSelector_apply]
    exact new.input_inclusion _ _

end Retention

/-- The input map of a zero section is injective. -/
theorem SectionOf.inputAt_injective {W J : Endpoint source} (h : SectionOf W J) :
    Function.Injective (W.inputAt J h.2.2.2.1) := by
  intro x y eq
  funext j
  rw [← h.input_inclusion x j, ← h.input_inclusion y j, eq]

namespace Segment

variable {W J Z I E : Endpoint source}

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The response seen from the section of the parent. The selections and cuts
after the section are the first changes of a segment on the closed comparison
of the two sections; the selections after the ambient section give a plain base
segment; and the two are read with the response on a selected common product cut
with exact maps and clocks.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:233–262,383–401,636–659`. -/
theorem closed_section_response (S : Segment Z I E) (hits : S.Hits)
    (closed : S.retention.Closed S.clock) (quiet : S.retention.NoQuietStores)
    (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select) :
    ∃ (U K : Endpoint source) (before : K.Earlier I) (q : Retention W U) (t : ℕ → ℕ)
      (sec : SectionOf U K) (r : Retention J K) (rest : List Instruction)
      (C : Segment J K I) (B : Segment J J Z) (R : ExactReplayCut B C S) (ε : ℝ),
      q.Closed t ∧ r.Closed t ∧ S.retention.sameInsertion q ∧ q.sameInsertion r ∧ W.d = U.d ∧ J.d = K.d ∧
      (∀ᶠ a in atTop, r.project (K.anchors.point a) = J.anchors.point (t a)) ∧
      I.instructions = K.instructions ++ rest ∧ (∀ i ∈ rest, i.Front) ∧
      C.retention = r ∧ C.clock = t ∧ C.changes = rest.map (Instruction.frontChange K.m K.k) ∧
      B.Plain ∧ B.changes = tail.map (fun _ => .select) ∧
      0 < ε ∧ (∀ᶠ a in atTop, ∀ x ∈ E.field.core.realDomain,
        dist x (E.anchors.point (R.selector a)) < ε → x ∈ productSet R.ordinary R.free) ∧
      ∃ N : ℕ, ∀ a, R.selector a = a + N := by
  obtain ⟨U,K,before,q,t,sec,qcl,ins,_,names,_,clock,map,rest,restSteps,restFront⟩ :=
    closed.parent_before_section quiet sect pick tail steps only
  -- the closed comparison of the two sections, with exact hits
  obtain ⟨r,rcl,rins,rd,rhits⟩ := qcl.section_pair names qcl.hits sect sec
  -- the front segment of the selections and cuts after the section
  have free : ∀ (n'' k'' : ℕ) (U' : Set (Space n'')) (W' : Set (Space k'')),
      Instruction.narrow U' W' ∈ rest → k'' = K.k := by
    intro n'' k'' U' W' mem
    have inI : Instruction.narrow U' W' ∈ I.instructions := by
      rw [restSteps]
      exact List.mem_append_right _ mem
    rw [Endpoint.narrow_free inI]
    exact (congrArg (fun x : Σ a b : ℕ, FlagSignature a b => x.2.1) before.frame_eq).symm
  let C : Segment J K I := InductionCases.replayedPrefix r t rcl.starts before (rest.map (Instruction.frontChange K.m K.k))
    (by rw [frontChanges_instructions rest restFront free, restSteps])
  -- the plain base segment of the selections after the ambient section
  have selects : ∀ (l : List Instruction), (∀ i ∈ l, i = .select) →
      (l.map (fun _ => (Change.select : Change J.m J.k))).flatMap Change.instructions = l := by
    intro l all
    induction l with
    | nil => rfl
    | cons i l ih =>
      have hi := all i (by simp)
      subst hi
      simp only [List.map_cons, List.flatMap_cons, ih (fun j hj => all j (List.mem_cons_of_mem _ hj))]
      try rfl
  let B : Segment J J Z := InductionCases.replayedPrefix (Retention.identity J) id (Or.inl ⟨rfl,HEq.rfl,rfl⟩) pick
    (tail.map (fun _ => .select)) (by rw [selects tail only, steps])
  have Bplain : B.Plain := ⟨rfl,rfl⟩
  -- the maps and the clocks agree eventually
  have secClock : U.indexAt K sec.2.2.2.1 = id :=
    (sec.2.2.2.1.actual_single sec.2.2.2.2).section_clock rfl _
  have sectClock : W.indexAt J sect.2.2.2.1 = id :=
    (sect.2.2.2.1.actual_single sect.2.2.2.2).section_clock rfl _
  have mapR : ∀ V : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop,
      C.input (S.atStart (V.point a)) = B.input (S.input (V.point a)) := by
    intro V
    filter_upwards [map.on_earlier S.earlier V] with a cmp
    have adm : S.retention.FreeAdmitted (I.inputAt E S.earlier (V.point a)) :=
      ((Z.field.core.real_domain_product _).mp (hits.inside (V.admissible a))).2
    have eq := (cmp adm).self_of_nhds
    rw [Endpoint.inputAt_trans sec.2.2.2.1 before, Endpoint.inputAt_trans sect.2.2.2.1 pick,
      Function.comp_apply, Function.comp_apply,
      q.section_project r sect sec qcl.passive rins] at eq
    change r.project (K.inputAt I before (I.inputAt E S.earlier (V.point a))) =
      (Retention.identity J).project (J.inputAt Z pick (S.retention.project (I.inputAt E S.earlier (V.point a))))
    rw [Retention.identity_project]
    exact sect.inputAt_injective eq
  have clockR : ∀ᶠ a in atTop, (C.extend S.suffix).index a = (B.index ∘ S.index) a := by
    obtain ⟨N,late⟩ := eventually_atTop.mp clock
    filter_upwards [eventually_ge_atTop N] with a ha
    simp only [Segment.extend_index,Function.comp_apply]
    have read := late _ (le_trans ha ((Endpoint.indexAt_strictMono S.earlier).id_le a))
    rw [Endpoint.indexAt_trans sec.2.2.2.1 before, Endpoint.indexAt_trans sect.2.2.2.1 pick,
      secClock, sectClock] at read
    change t (K.indexAt I before (I.indexAt E S.earlier a)) =
      id (J.indexAt Z pick (S.clock (I.indexAt E S.earlier a)))
    exact read
  obtain ⟨R,ε,hε,near,shift⟩ := Segment.cofinal_replay_cut_near_shift B C S mapR clockR
  exact ⟨U,K,before,q,t,sec,r,rest,C,B,R,ε,qcl,rcl,ins,rins,names,rd,rhits,restSteps,restFront,
    rfl,rfl,rfl,Bplain,rfl,hε,near,shift⟩

#print axioms Endpoint.narrow_free
#print axioms frontChanges_instructions
#print axioms Retention.section_project
#print axioms closed_section_response

end Segment

end Hilbert16.CleanRoom
