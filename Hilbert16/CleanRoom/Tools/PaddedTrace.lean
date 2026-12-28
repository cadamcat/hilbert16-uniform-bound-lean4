import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.ReplayedBlockWidth
import Hilbert16.CleanRoom.Tools.ReplayedThicknessList
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
/-! # A replay with quiet selections

A closed start may select its anchors once more, without an old operation,
directly before replaying an old selection, correction or restriction, and after
its last replayed operation. A replay with such quiet selections records, at
every quiet selection, the comparison of the old chart with the selected new
chart. A plain replay is one without quiet selections. Between two operations
which do not open, a replay has no quiet selection; a run of old selections is
replayed by a longer run of selections.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,302–318`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A quiet selection may stand before the rest of the old operations: at the
end, or before an old selection, correction or restriction. -/
def Instruction.QuietBefore : List Instruction → Prop
  | [] => True
  | .select :: _ => True
  | .adjust :: _ => True
  | .restrict _ :: _ => True
  | _ => False

/-- A replayed continuation with its running comparisons, which may select the
anchors of the replaying chart before an old selection, correction or
restriction, and at the end. -/
inductive Retention.PaddedTrace : {E D E' D' : Endpoint source} → Retention E D → Retention E' D' →
    List Instruction → List Instruction → Prop
  | nil {E D : Endpoint source} (p : Retention E D) : Retention.PaddedTrace p p [] []
  | cons {E D E₁ D₁ E' D' : Endpoint source} {p : Retention E D} {q : Retention E₁ D₁}
      {r : Retention E' D'} {i j : Instruction} {is js : List Instruction}
      (actual : ActualStep E E₁ i) (passive : p.Passive) (record : p.StepRecord q i j)
      (rest : Retention.PaddedTrace q r is js) : Retention.PaddedTrace p r (i :: is) (j :: js)
  | quiet {E D D₁ E' D' : Endpoint source} {p : Retention E D} {q : Retention E D₁}
      {r : Retention E' D'} {is js : List Instruction}
      (actual : ActualStep D D₁ .select) (passive : p.Passive) (same : q.sameInsertion p)
      (passive' : q.Passive) (slots : ∀ x, (q.slot x).val = (p.slot x).val)
      (maps : p.AdjacentMaps q) (opens : Instruction.QuietBefore is)
      (rest : Retention.PaddedTrace q r is js) : Retention.PaddedTrace p r is (.select :: js)

namespace Retention

variable {E D E' D' E'' D'' : Endpoint source}

/-- A replay is a replay with quiet selections. -/
theorem Trace.padded {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : p.Trace r is js) : p.PaddedTrace r is js := by
  induction h with
  | nil p => exact .nil p
  | cons actual passive record _ ih => exact .cons actual passive record ih
  | selected actual passive same passive' slots maps _ ih =>
    exact .quiet actual passive same passive' slots maps trivial ih

namespace PaddedTrace

/-- The replaying chart appends exactly the replayed operations and the quiet
selections, and the original chart is continued by the original ones. -/
theorem instructions {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : p.PaddedTrace r is js) :
    D'.instructions = D.instructions ++ js ∧ E'.instructions = E.instructions ++ is ∧
      D'.m = D.m ∧ D'.k = D.k := by
  induction h with
  | nil => exact ⟨by simp,by simp,rfl,rfl⟩
  | @cons E D E₁ D₁ E' D' p q r i j is js actual passive record rest ih =>
    obtain ⟨hD,hE,hm,hk⟩ := ih
    obtain ⟨_,act,_⟩ := record
    obtain ⟨cm,ck⟩ := act.counts
    refine ⟨?_,?_,hm.trans cm,hk.trans ck⟩
    · rw [hD,act.instructions]
      simp
    · rw [hE,actual.instructions]
      simp
  | @quiet E D D₁ E' D' p q r is js actual passive same passive' slots maps opens rest ih =>
    obtain ⟨hD,hE,hm,hk⟩ := ih
    obtain ⟨cm,ck⟩ := actual.counts
    refine ⟨?_,hE,hm.trans cm,hk.trans ck⟩
    rw [hD,actual.instructions]
    simp

/-- Both charts are continued. -/
theorem earlier {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : p.PaddedTrace r is js) : E.Earlier E' ∧ D.Earlier D' := by
  induction h with
  | nil => exact ⟨Or.inl rfl,Or.inl rfl⟩
  | cons actual _ record _ ih => exact ⟨actual.earlier.trans ih.1,record.2.1.earlier.trans ih.2⟩
  | quiet actual _ _ _ _ _ _ _ ih => exact ⟨ih.1,actual.earlier.trans ih.2⟩

/-- A replay of a concatenation splits into replays of its parts; a quiet
selection between the parts goes with the second one. -/
theorem split {p : Retention E D} {r : Retention E' D'} (is : List Instruction)
    {is' js : List Instruction} (h : p.PaddedTrace r (is ++ is') js) :
    ∃ (E₁ D₁ : Endpoint source) (q : Retention E₁ D₁) (js₁ js₂ : List Instruction),
      js = js₁ ++ js₂ ∧ p.PaddedTrace q is js₁ ∧ q.PaddedTrace r is' js₂ := by
  generalize eq : is ++ is' = all at h
  induction h generalizing is with
  | @nil E D p =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq
    exact ⟨E,D,p,[],[],rfl,.nil p,.nil p⟩
  | @cons E D E₁ D₁ E' D' p q r i j is₀ js₀ actual passive record rest ih =>
    cases is with
    | nil =>
      subst eq
      exact ⟨E,D,p,[],j :: js₀,rfl,.nil p,.cons actual passive record rest⟩
    | cons i₀ is₁ =>
      obtain ⟨rfl,eq'⟩ := List.cons_eq_cons.mp eq
      obtain ⟨E₂,D₂,q',js₁,js₂,hjs,first,second⟩ := ih is₁ eq'
      exact ⟨E₂,D₂,q',j :: js₁,js₂,by rw [hjs]; rfl,.cons actual passive record first,second⟩
  | @quiet E D D₁ E' D' p q r is₀ js₀ actual passive same passive' slots maps opens rest ih =>
    cases is with
    | nil =>
      subst eq
      exact ⟨E,D,p,[],.select :: js₀,rfl,.nil p,.quiet actual passive same passive' slots maps opens rest⟩
    | cons i₀ is₁ =>
      obtain ⟨E₂,D₂,q',js₁,js₂,hjs,first,second⟩ := ih (i₀ :: is₁) eq
      have opens' : Instruction.QuietBefore (i₀ :: is₁) := by
        rw [← eq] at opens
        revert opens
        cases i₀ <;> simp [Instruction.QuietBefore]
      exact ⟨E₂,D₂,q',.select :: js₁,js₂,by rw [hjs]; rfl,
        .quiet actual passive same passive' slots maps opens' first,second⟩

/-- A replay of nothing is a run of quiet selections. -/
theorem nil_selects {p : Retention E D} {r : Retention E' D'} {js : List Instruction}
    (h : p.PaddedTrace r [] js) : ∃ c, js = List.replicate c .select ∧ E = E' := by
  generalize eq : ([] : List Instruction) = is at h
  induction h with
  | nil => exact ⟨0,rfl,rfl⟩
  | cons => cases eq
  | quiet _ _ _ _ _ _ _ _ ih =>
    obtain ⟨c,hc,hE⟩ := ih eq
    exact ⟨c+1,by rw [hc]; rfl,hE⟩

/-- Quiet selections at the end of a replay of nothing stand before every
continuation before which a quiet selection may stand. -/
theorem append_quiet {p : Retention E D} {q : Retention E' D'} {r : Retention E'' D''}
    {js₁ is js₂ : List Instruction} (h : p.PaddedTrace q [] js₁) (opens : Instruction.QuietBefore is)
    (g : q.PaddedTrace r is js₂) : p.PaddedTrace r is (js₁ ++ js₂) := by
  revert g
  generalize eq : ([] : List Instruction) = is₀ at h
  induction h with
  | nil => exact fun g => g
  | cons => cases eq
  | quiet actual passive same passive' slots maps _ _ ih =>
    exact fun g => .quiet actual passive same passive' slots maps opens (ih eq g)

/-- A replay of operations none of which opens is a plain replay followed by
quiet selections. -/
theorem trace_of_closed {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : p.PaddedTrace r is js)
    (closed : ∀ i ∈ is, i ≠ .select ∧ i ≠ .adjust ∧ ∀ l, i ≠ .restrict l) :
    ∃ (E₁ D₁ : Endpoint source) (q : Retention E₁ D₁) (js₁ : List Instruction) (c : ℕ),
      js = js₁ ++ List.replicate c .select ∧ p.Trace q is js₁ ∧ q.PaddedTrace r [] (List.replicate c .select) := by
  revert closed
  induction h with
  | @nil E D p => exact fun _ => ⟨E,D,p,[],0,rfl,.nil p,.nil p⟩
  | @cons E D E₁ D₁ E' D' p q r i j is js actual passive record rest ih =>
    intro closed
    obtain ⟨E₂,D₂,q',js₁,c,hjs,tr,tail⟩ := ih (fun i hi => closed i (List.mem_cons_of_mem _ hi))
    exact ⟨E₂,D₂,q',j :: js₁,c,by rw [hjs]; rfl,.cons actual passive record tr,tail⟩
  | @quiet E D D₁ E' D' p q r is js actual passive same passive' slots maps opens rest ih =>
    intro closed
    cases is with
    | nil =>
      obtain ⟨c,hc,_⟩ := rest.nil_selects
      refine ⟨E,D,p,[],c+1,by rw [hc]; rfl,.nil p,?_⟩
      show p.PaddedTrace r [] (.select :: List.replicate c .select)
      rw [← hc]
      exact .quiet actual passive same passive' slots maps opens rest
    | cons i is' =>
      exfalso
      obtain ⟨h₁,h₂,h₃⟩ := closed i List.mem_cons_self
      cases i with
      | select => exact h₁ rfl
      | adjust => exact h₂ rfl
      | restrict l => exact h₃ l rfl
      | _ => exact opens

/-- An old selection, after quiet selections, is replayed by a selection. -/
theorem select_head {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : p.PaddedTrace r (.select :: is) js) :
    ∃ (E₁ D₁ : Endpoint source) (q : Retention E₁ D₁) (c : ℕ) (js' : List Instruction),
      js = List.replicate (c+1) .select ++ js' ∧ q.PaddedTrace r is js' ∧ E.Earlier E₁ ∧ D.Earlier D₁ ∧
        E₁.instructions = E.instructions ++ [.select] ∧ D₁.instructions = D.instructions ++ List.replicate (c+1) .select ∧
        E₁.n = E.n ∧ D₁.n = D.n := by
  generalize eq : (Instruction.select :: is) = all at h
  induction h with
  | nil => cases eq
  | @cons E D E₁ D₁ E' D' p q r i j is₀ js₀ actual passive record rest ih =>
    obtain ⟨rfl,rfl⟩ := List.cons_eq_cons.mp eq
    have hj : j = .select := record.select_eq
    subst hj
    exact ⟨E₁,D₁,q,0,js₀,rfl,rest,actual.earlier,record.2.1.earlier,actual.instructions,
      by simp [record.2.1.instructions],actual.ordinary_select rfl,record.2.1.ordinary_select rfl⟩
  | @quiet E D D₁ E' D' p q r is₀ js₀ actual passive same passive' slots maps opens rest ih =>
    obtain ⟨E₂,D₂,q',c,js',hjs,tr,hE,hD,iE,iD,nE,nD⟩ := ih eq
    refine ⟨E₂,D₂,q',c+1,js',by rw [hjs]; rfl,tr,hE,actual.earlier.trans hD,iE,?_,nE,
      nD.trans (actual.ordinary_select rfl)⟩
    simp [iD,actual.instructions,List.replicate_succ]

/-- An old correction, after quiet selections, is replayed by a correction. -/
theorem adjust_head {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : p.PaddedTrace r (.adjust :: is) js) :
    ∃ (E₁ D₁ : Endpoint source) (q : Retention E₁ D₁) (c : ℕ) (js' : List Instruction),
      js = List.replicate c .select ++ .adjust :: js' ∧ q.PaddedTrace r is js' ∧ E.Earlier E₁ ∧ D.Earlier D₁ ∧
        E₁.instructions = E.instructions ++ [.adjust] ∧
        D₁.instructions = D.instructions ++ (List.replicate c .select ++ [.adjust]) := by
  generalize eq : (Instruction.adjust :: is) = all at h
  induction h with
  | nil => cases eq
  | @cons E D E₁ D₁ E' D' p q r i j is₀ js₀ actual passive record rest ih =>
    obtain ⟨rfl,rfl⟩ := List.cons_eq_cons.mp eq
    have hj : j = .adjust := record.adjust_eq
    subst hj
    exact ⟨E₁,D₁,q,0,js₀,rfl,rest,actual.earlier,record.2.1.earlier,actual.instructions,
      by simp [record.2.1.instructions]⟩
  | @quiet E D D₁ E' D' p q r is₀ js₀ actual passive same passive' slots maps opens rest ih =>
    obtain ⟨E₂,D₂,q',c,js',hjs,tr,hE,hD,iE,iD⟩ := ih eq
    refine ⟨E₂,D₂,q',c+1,js',by rw [hjs]; rfl,tr,hE,actual.earlier.trans hD,iE,?_⟩
    simp [iD,actual.instructions,List.replicate_succ]

/-- A run of old selections, after quiet selections, is replayed by a run of at
least as many selections. -/
theorem select_run {r : Retention E' D'} :
    ∀ (c : ℕ) {E D : Endpoint source} {p : Retention E D} {is js : List Instruction},
      p.PaddedTrace r (List.replicate c .select ++ is) js →
      ∃ (E₁ D₁ : Endpoint source) (q : Retention E₁ D₁) (c' : ℕ) (js' : List Instruction),
        c ≤ c' ∧ js = List.replicate c' .select ++ js' ∧ q.PaddedTrace r is js' ∧ E.Earlier E₁ ∧ D.Earlier D₁ ∧
          E₁.instructions = E.instructions ++ List.replicate c .select ∧
          D₁.instructions = D.instructions ++ List.replicate c' .select ∧ E₁.n = E.n ∧ D₁.n = D.n
  | 0, E, D, p, is, js, h => ⟨E,D,p,0,js,le_rfl,rfl,h,Or.inl rfl,Or.inl rfl,by simp,by simp,rfl,rfl⟩
  | c+1, E, D, p, is, js, h => by
    rw [List.replicate_succ,List.cons_append] at h
    obtain ⟨E₁,D₁,q,c₁,js₁,hjs,tr,hE,hD,iE,iD,nE,nD⟩ := h.select_head
    obtain ⟨E₂,D₂,q',c₂,js₂,le,hjs₂,tr',hE',hD',iE',iD',nE',nD'⟩ := select_run c tr
    refine ⟨E₂,D₂,q',(c₁+1)+c₂,js₂,by omega,?_,tr',hE.trans hE',hD.trans hD',?_,?_,nE'.trans nE,nD'.trans nD⟩
    · rw [hjs,hjs₂,← List.append_assoc,← List.replicate_add]
    · simp only [iE',iE,List.append_assoc,List.singleton_append,List.replicate_succ]
    · rw [iD',iD,List.append_assoc,← List.replicate_add]

end PaddedTrace

end Retention

#print axioms Retention.Trace.padded
#print axioms Retention.PaddedTrace.instructions
#print axioms Retention.PaddedTrace.earlier
#print axioms Retention.PaddedTrace.split
#print axioms Retention.PaddedTrace.nil_selects
#print axioms Retention.PaddedTrace.append_quiet
#print axioms Retention.PaddedTrace.trace_of_closed
#print axioms Retention.PaddedTrace.select_head
#print axioms Retention.PaddedTrace.adjust_head
#print axioms Retention.PaddedTrace.select_run

end Hilbert16.CleanRoom
