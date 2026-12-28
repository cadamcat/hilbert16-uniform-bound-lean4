import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.UnboundedSection
import Hilbert16.CleanRoom.Tools.UncorrectedFreeAnchors
/-! # The parent of the center section in a closed start

A closed start of the center chart pairs its restriction with a restriction
of the new chart. The chart before that partner is the new parent: it has a
closed comparison with the old parent, and its restriction is a section.
After the section the new chart holds only selections: the old operations there
are selections, their partners are selections, a quiet operation writes no name
and a quiet cut stands only before an old operation which is not a selection.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:233–245,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The positions of a path after a given one, as instructions. -/
private theorem drop_positions {N : ℕ} {ps xs₁ xs₂ : List (Position source N)} {x : Position source N}
    (ordered : Position.Ordered ps) (eq : ps = xs₁ ++ x :: xs₂) :
    xs₁.length = x.before.path.length ∧ ps.drop (x.before.path.length+1) = xs₂ ∧
      ps[x.before.path.length]? = some x := by
  have at_i : ps[xs₁.length]? = some x := by rw [eq]; simp
  have len := ordered _ _ at_i
  refine ⟨len.symm, ?_, by rw [len]; exact at_i⟩
  rw [len, eq]
  simp

/-- After a pair, a strict closed pairing whose remaining old operations are
selections holds only selections: their partners are selections, a quiet store
is excluded and a quiet cut would stand before a selection. -/
theorem ClosedPairs.selects_of_selects {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {last : Bool} :
    ∀ {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
    ClosedPairs p s false last xs ys true → (∀ x ∈ xs, x.instruction = .select) →
    (∀ y ∈ ys, p.quietWithNames y.instruction → y.instruction.writesSlot = none) →
    ∀ y ∈ ys, y.instruction = .select
  | _, _, .nil, _, _ => fun _ h => by simp at h
  | _, _, .pair _ _ _ _ _ _ st _ rest, sel, nq => by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact st.2.2.1.select_left (sel _ (List.mem_cons_self ..))
    · exact rest.selects_of_selects (fun x hx => sel x (List.mem_cons_of_mem _ hx))
        (fun y hy => nq y (List.mem_cons_of_mem _ hy)) y hy
  | _, _, .quiet (cutPlaced := cp) extra _ rest, sel, nq => by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · have q := extra.1
      have w := nq _ (List.mem_cons_self ..) extra
      generalize y.instruction = i at q w cp ⊢
      cases i with
      | select => rfl
      | narrow U W =>
        rcases cp trivial (fun h => Instruction.noConfusion h) rfl with h | ⟨x, xs', eq, _, ns⟩
        · exact absurd h Bool.false_ne_true
        · exact absurd (sel x (by rw [eq]; exact List.mem_cons_self ..)) ns
      | absorb f => simp [Instruction.writesSlot] at w
      | _ => simp [Retention.quiet] at q
    · exact rest.selects_of_selects sel (fun y hy => nq y (List.mem_cons_of_mem _ hy)) y hy

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The parent before the center section, read from a strict closed pairing of
the whole paths: the partner of the center restriction is a restriction, the
chart before it is the new parent, on the same stage, and after its section the
new chart holds only selections. Source: `04-calculus.tex:1107–1144`,
`05-elimination.tex:233–245,383–401`. -/
theorem ClosedPairs.parent_before_section {Z I : Endpoint source} {p : Retention Z I} {s : ℕ → ℕ}
    (pairs : ClosedPairs p s true true Z.path I.path) (quiet : p.NoQuietStores) {W J : Endpoint source}
    (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select) :
    ∃ (U K : Endpoint source) (before : K.Earlier I) (q : Retention W U) (t : ℕ → ℕ)
      (sec : SectionOf U K), q.SameStage t ∧ q.Closed t ∧ p.sameInsertion q ∧ p.SlotsAlong q ∧ W.d = U.d ∧
      (q.ordinary (Fin.cast sect.1.symm (Fin.last J.n))).val = K.n ∧
      (∀ᶠ a in atTop, t (U.indexAt I (sec.2.2.2.1.trans before) a) =
        W.indexAt Z (sect.2.2.2.1.trans pick) (s a)) ∧
      p.AlongFree (fun x => q.project (U.inputAt I (sec.2.2.2.1.trans before) x) =
        W.inputAt Z (sect.2.2.2.1.trans pick) (p.project x)) ∧
      ∃ rest : List Instruction, I.instructions = K.instructions ++ rest ∧ ∀ i ∈ rest, i = .select := by
  have old := sect.2.2.2.1.trans pick
  let a := W.path.length
  have oldSteps : Z.instructions = W.instructions ++ [.restrict J.n] ++ tail := by
    rw [steps, sect.2.2.2.2]
  have oldLength : Z.path.length = a+1+tail.length := by
    have h := congrArg List.length oldSteps
    simp only [Endpoint.instructions, List.length_map, List.length_append,
      List.length_singleton] at h
    exact h
  have oldlt : a < Z.path.length := by omega
  -- the restriction of the center chart and the selections after it
  obtain ⟨x, hx, hW, hxi, after⟩ : ∃ x ∈ Z.path, x.before = W ∧ x.instruction = .restrict J.n ∧
      ∀ x' ∈ Z.path.drop (W.path.length+1), x'.instruction = .select := by
    refine ⟨Z.path[a], List.getElem_mem _, ?_, ?_, ?_⟩
    · have eq : Z.atStep a = Z.path[a].before := by
        simp [Endpoint.atStep, List.getElem?_eq_getElem oldlt]
      exact eq.symm.trans old.atStep_length
    · have oldInstr : Z.instructions[a]? = some (.restrict J.n) := by
        rw [oldSteps, List.append_assoc, List.getElem?_append_right (by simp [a, Endpoint.instructions])]
        rw [show a - W.instructions.length = 0 by simp [a, Endpoint.instructions]]
        rfl
      simpa only [Endpoint.instructions, List.getElem?_map, List.getElem?_eq_getElem oldlt,
        Option.map_some, Option.some.injEq] using oldInstr
    · intro x' hx'
      have mem : x'.instruction ∈ (Z.path.drop (W.path.length+1)).map Position.instruction :=
        List.mem_map.mpr ⟨x', hx', rfl⟩
      have drop : (Z.path.drop (W.path.length+1)).map Position.instruction = tail := by
        rw [List.map_drop]
        change Z.instructions.drop (W.path.length+1) = tail
        rw [oldSteps]
        exact List.drop_left' (by simp [Endpoint.instructions])
      rw [drop] at mem
      exact only _ mem
  obtain ⟨xs₁, xs₂, ys₁, ys₂, y, g, t, eqx, eqy, closed, _, step, nm, rest⟩ := pairs.split x hx
  have hy : y ∈ I.path := by rw [eqy]; simp
  obtain ⟨_, dropx, _⟩ := drop_positions Z.ordered eqx
  obtain ⟨_, dropy, aty⟩ := drop_positions I.ordered eqy
  rw [hW] at dropx
  have selects : ∀ x' ∈ xs₂, x'.instruction = .select := by
    intro x' hx'
    rw [← dropx] at hx'
    exact after x' hx'
  obtain ⟨same, keep, matched, slots, _, clock, maps, _⟩ := step
  rw [hxi] at matched
  -- the partner is a restriction, and the new parent is the chart before it
  rcases matched with h | h | h | h | h | h | h | h
  · obtain ⟨_, bad, _⟩ := h; cases bad
  · obtain ⟨_, _, _, _, bad, _, _⟩ := h; cases bad
  · obtain ⟨_, _, bad, _⟩ := h; cases bad
  rotate_left
  · obtain ⟨_, _, _, _, _, _, _, _, _, bad, _, _⟩ := h; cases bad
  · obtain ⟨_, _, _, _, bad, _, _⟩ := h; cases bad
  · cases h.1
  · cases h.1
  obtain ⟨l, l', hl, _, il, il', position⟩ := h
  obtain rfl := Instruction.restrict.inj il
  let U := y.before
  have earlierU : U.Earlier I := Endpoint.before_earlier hy
  have atU : U.path.length < I.path.length := (List.getElem?_eq_some_iff.mp aty).1
  let K := I.atStep (U.path.length+1)
  have beforeK : K.Earlier I := I.atStep_earlier _
  have newAt : I.instructions[U.path.length]? = some (.restrict l') := by
    rw [Endpoint.instructions, List.getElem?_map, aty, Option.map_some, il']
  have secInstr : K.instructions = (I.atStep U.path.length).instructions ++ [.restrict l'] := by
    rw [I.atStep_instructions (by omega : U.path.length+1 ≤ I.path.length),
      I.atStep_instructions atU.le, List.take_succ_eq_append_getElem]
    · rw [(List.getElem?_eq_some_iff.mp newAt).2]
    · simpa only [Endpoint.instructions, List.length_map] using atU
  have atStepU : I.atStep U.path.length = U := earlierU.atStep_length
  rw [atStepU] at secInstr
  have stepUK : U.Earlier K := by
    have h := I.atStep_mono (Nat.le_succ U.path.length) (by omega : U.path.length+1 ≤ I.path.length)
    rwa [atStepU] at h
  let sec : SectionOf U K := SectionOf.of_restrict stepUK secInstr
  have arity : l' = K.n := by
    have dim := sec.2.2.2.2
    rw [secInstr] at dim
    exact Instruction.restrict.inj (List.singleton_inj.mp (List.append_cancel_left dim))
  -- the operations after the section
  have restAll : ∀ i ∈ I.instructions.drop K.path.length, i = .select := by
    have lenK : K.path.length = y.before.path.length+1 := I.atStep_path_length (by omega)
    intro i hi
    rw [lenK, Endpoint.instructions, ← List.map_drop, dropy] at hi
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hi
    exact rest.selects_of_selects selects
      (fun y'' hy'' q => quiet y'' (by rw [eqy]; simp [hy'']) q) y' hy'
  subst hW
  refine ⟨U, K, beforeK, g, t, sec, same, closed, keep, slots, nm rfl, ?_, ?_, ?_,
    I.instructions.drop K.path.length, ?_, restAll⟩
  · rw [← arity]
    exact position
  · change ∀ᶠ a in atTop, t (U.indexAt I (Endpoint.before_earlier hy) a) =
      x.before.indexAt Z (Endpoint.before_earlier hx) (s a)
    rw [Endpoint.indexAt_before hy, Endpoint.indexAt_before hx]
    exact clock
  · change p.AlongFree fun z => g.project (U.inputAt I (Endpoint.before_earlier hy) z) =
      x.before.inputAt Z (Endpoint.before_earlier hx) (p.project z)
    rw [Endpoint.inputAt_before hy, Endpoint.inputAt_before hx]
    exact maps
  · rw [← beforeK.instructions_eq]
    exact (List.take_append_drop K.path.length I.instructions).symm

/-- The parent before the center section, read from a closed start of the
center chart. Source: `04-calculus.tex:1107–1144`,
`05-elimination.tex:233–245,383–401`. -/
theorem Closed.parent_before_section {Z I : Endpoint source} {p : Retention Z I} {s : ℕ → ℕ}
    (cl : p.Closed s) (quiet : p.NoQuietStores) {W J : Endpoint source}
    (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select) :
    ∃ (U K : Endpoint source) (before : K.Earlier I) (q : Retention W U) (t : ℕ → ℕ)
      (sec : SectionOf U K), q.Closed t ∧ p.sameInsertion q ∧ p.SlotsAlong q ∧ W.d = U.d ∧
      (q.ordinary (Fin.cast sect.1.symm (Fin.last J.n))).val = K.n ∧
      (∀ᶠ a in atTop, t (U.indexAt I (sec.2.2.2.1.trans before) a) =
        W.indexAt Z (sect.2.2.2.1.trans pick) (s a)) ∧
      p.AlongFree (fun x => q.project (U.inputAt I (sec.2.2.2.1.trans before) x) =
        W.inputAt Z (sect.2.2.2.1.trans pick) (p.project x)) ∧
      ∃ rest : List Instruction, I.instructions = K.instructions ++ rest ∧ ∀ i ∈ rest, i.Front := by
  cases cl with
  | unchanged X =>
    refine ⟨W, J, pick, Retention.identity W, id, sect, .unchanged W,
      identity_sameInsertion_earlier (sect.2.2.2.1.trans pick), fun i => ?_, rfl, ?_,
      Eventually.of_forall fun _ => rfl, ?_, tail, steps, fun i hi => ?_⟩
    · have le := (sect.2.2.2.1.trans pick).d_le
      exact ⟨⟨i.val, by omega⟩, rfl, rfl⟩
    · rfl
    · intro V
      refine Eventually.of_forall fun _ _ => Eventually.of_forall fun z => ?_
      rw [Retention.identity_project, Retention.identity_project]
    · rw [only i hi]
      trivial
  | stage _ pairs =>
    obtain ⟨U, K, before, q, t, sec, _, closed, keep, slots, d, pos, clock, maps, rest, eq, sel⟩ :=
      pairs.parent_before_section quiet sect pick tail steps only
    exact ⟨U, K, before, q, t, sec, closed, keep, slots, d, pos, clock, maps, rest, eq,
      fun i hi => by rw [sel i hi]; trivial⟩

#print axioms ClosedPairs.selects_of_selects
#print axioms ClosedPairs.parent_before_section
#print axioms Closed.parent_before_section

end Hilbert16.CleanRoom.Retention
