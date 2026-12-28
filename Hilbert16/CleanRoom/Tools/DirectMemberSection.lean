import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedPhysicalCenter
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.PromotionSectionIndex
import Hilbert16.CleanRoom.Tools.RealizationSelectTail
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StartClockCongr
import Hilbert16.CleanRoom.Tools.UnboundedResponseMembers
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The section of a realization over a block on a section

A strict closed pairing with no quiet operation after its last pair pairs the
last old operation with the last new one, so a strict closed comparison of a
chart which ends with a restriction ends with a restriction. A closed comparison
other than the unchanged chart is closed along every increasing clock which
agrees with its clock eventually. Hence a strict closed realization of the
start of a closed block on a section, when that start is itself a section, is
the section of a parent which a closed comparison pairs with the parent of the
base along the clock of the composite, with the transverse input sent to the
transverse input.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Retention

/-- A paired operation reads its clock only on a tail. -/
theorem StepVia.congr_clock {X D : Endpoint source} {p : Retention X D} {sub sub' : ℕ → ℕ}
    {old : Position source (X.n+X.k)} {new : Position source (D.n+D.k)}
    {g : Retention old.before new.before} {s : ℕ → ℕ} (h : p.StepVia sub old new g s)
    (ev : ∀ᶠ a in atTop, sub' a = sub a) : p.StepVia sub' old new g s := by
  obtain ⟨same, ins, step, slots, absorb, clock, maps⟩ := h
  refine ⟨same, ins, step, slots, absorb, ?_, maps⟩
  filter_upwards [clock, ev] with a ha he
  rw [he]
  exact ha

/-- A closed pairing reads its clock only on a tail. -/
theorem ClosedPairs.congr_clock {X D : Endpoint source} {p : Retention X D} {s s' : ℕ → ℕ}
    {front last strict : Bool} (ev : ∀ᶠ a in atTop, s' a = s a) :
    ∀ {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
    ClosedPairs p s front last xs ys strict → ClosedPairs p s' front last xs ys strict
  | _, _, .nil => .nil
  | _, _, .pair g t c r o n st nm rest =>
    .pair g t c r o n (st.congr_clock ev) nm (ClosedPairs.congr_clock ev rest)
  | _, _, .quiet (cutRecord := qr) (cutPlaced := cp) e placed rest =>
    .quiet (cutRecord := qr) (cutPlaced := cp) e placed (ClosedPairs.congr_clock ev rest)
  | _, _, .frontAdjust c rest => .frontAdjust c (ClosedPairs.congr_clock ev rest)

theorem FrontStage.congr_clock {X D : Endpoint source} {p : Retention X D} {s s' : ℕ → ℕ}
    (h : p.FrontStage s) (mono : StrictMono s') (ev : ∀ᶠ a in atTop, s' a = s a) :
    p.FrontStage s' :=
  ⟨h.1.congr_clock mono ev, h.2⟩

/-- A closed comparison which adds inputs is closed along every increasing clock
which agrees with its clock eventually. -/
theorem Closed.congr_clock {X D : Endpoint source} {p : Retention X D} {s s' : ℕ → ℕ} {strict : Bool}
    (h : p.Closed s strict) (mono : StrictMono s') (ev : ∀ᶠ a in atTop, s' a = s a)
    (added : X.n + X.k < D.n + D.k) : p.Closed s' strict := by
  cases h with
  | unchanged => exact absurd added (lt_irrefl _)
  | stage here pairs => exact .stage (here.congr_clock mono ev) (pairs.congr_clock ev)

/-- With no old operation left, a pairing outside its front run with no quiet
operation after its last pair has no new operation left. -/
theorem ClosedPairs.nil_old {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} :
    ∀ {ys : List (Position source (D.n+D.k))}, ClosedPairs p s false false [] ys true → ys = []
  | _, .nil => rfl
  | _, .quiet _ placed _ => by
    rcases placed rfl with h | ⟨h, _⟩ | ⟨_, _, h, _⟩ <;> cases h

/-- A strict pairing with no quiet operation after its last pair pairs the last
old operation with the last new one. -/
theorem ClosedPairs.final_pair {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {front : Bool} :
    ∀ {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
    ClosedPairs p s front false xs ys true →
    xs = [] ∨ ∃ (xs' : List (Position source (X.n+X.k))) (ys' : List (Position source (D.n+D.k)))
      (x : Position source (X.n+X.k)) (y : Position source (D.n+D.k)) (g : Retention x.before y.before)
      (t : ℕ → ℕ), xs = xs' ++ [x] ∧ ys = ys' ++ [y] ∧ p.StepVia s x y g t
  | _, _, .nil => Or.inl rfl
  | _, _, .pair g t _ _ _ _ st _ rest => by
    rcases ClosedPairs.final_pair rest with e | ⟨xs', ys', x', y', g', t', h1, h2, st'⟩
    · subst e
      obtain rfl := ClosedPairs.nil_old rest
      exact Or.inr ⟨[], [], _, _, g, t, rfl, rfl, st⟩
    · exact Or.inr ⟨_ :: xs', _ :: ys', x', y', g', t', congrArg (List.cons _) h1,
        congrArg (List.cons _) h2, st'⟩
  | _, _, .quiet _ _ rest => by
    rcases ClosedPairs.final_pair rest with e | ⟨xs', ys', x', y', g', t', h1, h2, st'⟩
    · exact Or.inl e
    · exact Or.inr ⟨xs', _ :: ys', x', y', g', t', h1, congrArg (List.cons _) h2, st'⟩
  | _, _, .frontAdjust _ rest => by
    rcases ClosedPairs.final_pair rest with e | ⟨xs', ys', x', y', g', t', h1, h2, st'⟩
    · exact Or.inl e
    · exact Or.inr ⟨xs', _ :: ys', x', y', g', t', h1, congrArg (List.cons _) h2, st'⟩

/-- A strict closed comparison of a chart which ends with a restriction ends with
a restriction. -/
theorem ClosedThrough.ends_restrict {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    (h : p.ClosedThrough s true) {K : List Instruction} {l : ℕ}
    (hX : X.instructions = K ++ [.restrict l]) :
    ∃ (K' : List Instruction) (l' : ℕ), D.instructions = K' ++ [.restrict l'] := by
  rcases ClosedPairs.final_pair h.2.1 with e | ⟨xs', ys', x, y, g, t, h1, h2, st⟩
  · have empty : X.instructions = [] := by
      show X.path.map Position.instruction = []
      rw [e]
      rfl
    rw [empty] at hX
    simp at hX
  · have hx : x.instruction = .restrict l := by
      have e : X.instructions = xs'.map Position.instruction ++ [x.instruction] := by
        show X.path.map Position.instruction = _
        rw [h1, List.map_append]
        rfl
      rw [e] at hX
      have last := (List.append_inj' hX rfl).2
      simpa using last
    have step := st.2.2.1
    rw [hx] at step
    rcases step with ⟨_, e, _⟩ | ⟨_, _, _, _, e, _⟩ | ⟨_, _, e, _⟩ | ⟨_, l', _, _, _, e, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · cases e
    · cases e
    · cases e
    · refine ⟨ys'.map Position.instruction, l', ?_⟩
      show D.path.map Position.instruction = _
      rw [h2, List.map_append]
      simp [e]
    · cases e
    · cases e
    · cases e
    · cases e

end Retention

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- A strict closed realization of the start of a closed block on a section,
when that start is a section, is the section of a parent which a strict closed
comparison pairs with the parent of the base along the clock of the composite,
with the same insertion and the transverse input sent to the transverse input. -/
theorem Segment.member_section (solved : SolvedRoomCofinal source)
    {X Y G I V J : Endpoint source} (center : SectionOf X Y) (start : SectionOf G I)
    {B : Segment Y I V} (closed : B.retention.Closed B.clock) (quiet : B.retention.NoQuietStores)
    (p : Retention I J) {c : ℕ → ℕ} (through : p.ClosedThrough c true)
    (tailJ : Instruction.SelectTail I.instructions → Instruction.SelectTail J.instructions)
    (added : I.n + I.k < J.n + J.k) :
    ∃ (U : Endpoint source) (_ : SectionOf U J) (g : Retention X U),
      g.Closed (B.clock ∘ c) ∧ g.SameStage (B.clock ∘ c) ∧ g.NoQuietStores ∧ X.d = U.d ∧
      (B.retention.compose p).sameInsertion g ∧
      (g.ordinary (Fin.cast center.1.symm (Fin.last Y.n))).val = J.n := by
  have tailI : Instruction.SelectTail I.instructions := by
    rw [start.2.2.2.2]
    exact Instruction.SelectTail.restrict _ _
  have parents : (B.retention.compose p).SectionParents (B.clock ∘ c) :=
    Retention.compose_sectionParents_of_tail solved closed quiet tailI p through tailJ
  obtain ⟨U, K, before, g, t, sec, same, gclosed, dim, ins, pos, clock, rest, steps, only⟩ :=
    parents center (Or.inl rfl) [] (List.append_nil _).symm (fun _ h => (List.not_mem_nil h).elim)
  -- the realization ends with its restriction, so nothing follows the section
  obtain ⟨K', l', hJ⟩ := through.ends_restrict start.2.2.2.2
  have restNil : rest = [] := by
    by_contra ne
    obtain ⟨L, y, h⟩ : ∃ (L : List Instruction) (y : Instruction), rest = L ++ [y] :=
      ⟨rest.dropLast, rest.getLast ne, (List.dropLast_append_getLast ne).symm⟩
    have hy : y = .select := only y (by rw [h]; exact List.mem_append_right _ (List.mem_singleton_self _))
    have e : J.instructions = (K.instructions ++ L) ++ [y] := by rw [steps, h, List.append_assoc]
    have last := (List.append_inj' (hJ.symm.trans e) rfl).2
    rw [hy] at last
    cases last
  subst restNil
  obtain rfl : K = J := before.eq_of_le (by
    have h := congrArg List.length steps
    simp only [List.append_nil, Endpoint.instructions, List.length_map] at h
    omega)
  -- the clock of the comparison is the clock of the composite on a tail
  have tick : ∀ᶠ a in atTop, (B.clock ∘ c) a = t a := by
    filter_upwards [clock] with a ha
    have e1 : U.indexAt K (sec.2.2.2.1.trans before) a = a := congrFun sec.index_id a
    have e2 : X.indexAt Y (center.2.2.2.1.trans (Or.inl rfl)) ((B.clock ∘ c) a) = (B.clock ∘ c) a :=
      congrFun center.index_id _
    rw [e1, e2] at ha
    exact ha.symm
  have mono : StrictMono (B.clock ∘ c) := closed.strictMono.comp through.1.1.1
  have hn : Y.n ≤ I.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding B.retention.ordinary
  have hk : Y.k ≤ I.k := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding B.retention.free.toEmbedding
  have count : X.n + X.k < U.n + U.k := by
    have := center.1
    have := center.2.1
    have := sec.1
    have := sec.2.1
    omega
  exact ⟨U, sec, g, gclosed.congr_clock mono tick count, same.congr_clock mono tick,
    g.noQuietStores_of_count dim, dim, ins, pos⟩

#print axioms Retention.Closed.congr_clock
#print axioms Retention.ClosedThrough.ends_restrict
#print axioms Segment.member_section

end Hilbert16.CleanRoom
