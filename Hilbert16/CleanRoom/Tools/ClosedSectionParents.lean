import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.ClosedLiftParent
import Hilbert16.CleanRoom.Tools.ClosedPhysicalCenter
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CoarseBlockClauses
import Hilbert16.CleanRoom.Tools.FrontNormalization
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.StoredCenterStart
/-! # A strict closed start pairs the parents before the center sections

A strict closed start without quiet stores pairs the parent before every center
section of its old chart with the parent before a zero section of its new
chart, on the same stage, and the new chart holds only selections after that
section: the old operations there are selections, their partners are
selections, a quiet operation writes no name, and a quiet cut stands only in the
front run or before an old operation which is not a selection.
A closed start has room in front.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:233–245,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The parent before a center section, read from a strict closed start without
quiet stores: the partner parent on the same stage, a closed comparison of the
two parents, and only selections after the partner section. -/
theorem Closed.parent_before_section_select {Z I : Endpoint source} {p : Retention Z I} {s : ℕ → ℕ}
    (cl : p.Closed s) (quiet : p.NoQuietStores) {W J : Endpoint source}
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
  cases cl with
  | unchanged X =>
    refine ⟨W, J, pick, Retention.identity W, id, sect, identity_sameStage W, .unchanged W,
      identity_sameInsertion_earlier (sect.2.2.2.1.trans pick), fun i => ?_, rfl, ?_,
      Eventually.of_forall fun _ => rfl, ?_, tail, steps, only⟩
    · have le := (sect.2.2.2.1.trans pick).d_le
      exact ⟨⟨i.val, by omega⟩, rfl, rfl⟩
    · rfl
    · intro V
      refine Eventually.of_forall fun _ _ => Eventually.of_forall fun z => ?_
      rw [Retention.identity_project, Retention.identity_project]
  | stage _ pairs => exact pairs.parent_before_section quiet sect pick tail steps only

/-- A strict closed start without quiet stores pairs the parents before the
center sections. -/
theorem Closed.sectionParents {Z I : Endpoint source} {p : Retention Z I} {s : ℕ → ℕ}
    (cl : p.Closed s) (quiet : p.NoQuietStores) : p.SectionParents s := by
  intro W J sect pick tail steps only
  obtain ⟨U, K, before, q, t, sec, same, closed, keep, _, d, pos, clock, _, rest, eq, sel⟩ :=
    cl.parent_before_section_select quiet sect pick tail steps only
  exact ⟨U, K, before, q, t, sec, same, closed, d, keep, pos, clock, rest, eq, sel⟩

/-- At the zero section of its chart, a strict closed start without quiet
stores which ends with a restriction whenever its chart does has its own chart
as the zero section of the partner parent. -/
theorem Closed.zero_section {Z I : Endpoint source} {p : Retention Z I} {s : ℕ → ℕ}
    (cl : p.Closed s) (quiet : p.NoQuietStores) (last : p.LastKind) {W : Endpoint source}
    (sect : SectionOf W Z) :
    ∃ (U : Endpoint source) (q : Retention W U) (t : ℕ → ℕ) (sec : SectionOf U I),
      q.SameStage t ∧ q.Closed t ∧ p.sameInsertion q ∧ p.SlotsAlong q ∧ W.d = U.d ∧
      (q.ordinary (Fin.cast sect.1.symm (Fin.last Z.n))).val = I.n ∧
      (∀ᶠ a in atTop, t (U.indexAt I sec.2.2.2.1 a) = W.indexAt Z sect.2.2.2.1 (s a)) ∧
      p.AlongFree (fun x => q.project (U.inputAt I sec.2.2.2.1 x) = W.inputAt Z sect.2.2.2.1 (p.project x)) := by
  obtain ⟨U, K, before, q, t, sec, same, closed, keep, slots, d, pos, clock, maps, rest, eq, sel⟩ :=
    cl.parent_before_section_select quiet sect (Or.inl rfl) [] (by simp) (by simp)
  have lastZ : Z.instructions.getLast? = some (.restrict Z.n) := by
    rw [sect.2.2.2.2]
    simp
  obtain ⟨l', hl'⟩ := last _ lastZ
  -- nothing follows the partner section
  have restNil : rest = [] := by
    by_contra ne
    have hi : rest.getLast ne = .select := sel _ (List.getLast_mem ne)
    have e := (List.dropLast_append_getLast ne).symm
    rw [eq, e, hi] at hl'
    simp at hl'
  rw [restNil, List.append_nil] at eq
  have hK : K = I := by
    obtain h | ⟨x, hx, e⟩ := id before
    · exact h
    · exfalso
      have len := congrArg List.length eq
      simp only [Endpoint.instructions, List.length_map] at len
      obtain ⟨i, hi, ei⟩ := List.getElem_of_mem hx
      have at_i : I.path[i]? = some x := by rw [List.getElem?_eq_getElem hi, ei]
      have li := I.ordered _ _ at_i
      rw [e] at li
      omega
  subst hK
  exact ⟨U, q, t, sec, same, closed, keep, slots, d, pos, clock, maps⟩

/-- A closed start has room in front. -/
theorem Closed.frontRoom {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool}
    (h : p.Closed s strict) : p.FrontRoom := by
  cases h with
  | unchanged X => exact identity_frontRoom X
  | stage here _ => exact here.2.2.2.1

#print axioms Closed.parent_before_section_select
#print axioms Closed.sectionParents
#print axioms Closed.zero_section
#print axioms Closed.frontRoom

end Hilbert16.CleanRoom.Retention
