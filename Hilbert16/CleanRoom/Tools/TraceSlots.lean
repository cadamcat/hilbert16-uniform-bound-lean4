import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.ReplayedThicknessList
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
/-! # Names, sizes and zero sections along a replayed continuation

Along a replayed continuation every old scalar name keeps its position,
every new name of the original side sits after all names of the replaying
start, both sides add the same number of names, and every comparison stays
passive with the same size of its passive block. A zero section followed by
selections is replayed, after selections of the replaying chart, by the same
zero section followed by selections.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:84–98,256–269,710–748`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A replayed operation adds a name on both sides or on neither. -/
theorem Retention.StepRecord.names {E D E₁ D₁ : Endpoint source} {p : Retention E D}
    {q : Retention E₁ D₁} {i j : Instruction} (actual : ActualStep E E₁ i) (record : p.StepRecord q i j) :
    (E₁.d = E.d+1 ∧ D₁.d = D.d+1) ∨ (E₁.d = E.d ∧ D₁.d = D.d) := by
  have act := record.2.1
  rcases record.1 with ⟨_,hi,hj⟩ | ⟨_,_,_,_,hi,hj,_⟩ | ⟨_,_,hi,hj⟩ | ⟨_,_,_,_,hi,hj,_⟩ |
    ⟨_,_,_,_,_,_,_,_,_,hi,hj,_⟩ | ⟨_,_,_,_,hi,hj,_,_⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
  · exact .inl ⟨actual.names_absorb hi,act.names_absorb hj⟩
  all_goals exact .inr ⟨actual.names_other (fun _ _ _ _ _ h => by rw [hi] at h; cases h),
    act.names_other (fun _ _ _ _ _ h => by rw [hj] at h; cases h)⟩

namespace Retention.Trace

variable {E D E' D' : Endpoint source}

/-- Every old scalar name keeps its position. -/
theorem slot_old {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : Trace p r is js) :
    ∀ x : Fin (E.d+1), ∃ y : Fin (E'.d+1), y.val = x.val ∧ (r.slot y).val = (p.slot x).val := by
  induction h with
  | nil p =>
    intro x
    exact ⟨x,rfl,rfl⟩
  | cons actual passive record rest ih =>
    intro x
    obtain ⟨y,hy,hs⟩ := record.2.2.2.2.1 x
    obtain ⟨y',hy',hs'⟩ := ih y
    exact ⟨y',hy'.trans hy,hs'.trans hs⟩
  | selected actual passive same passive' slots maps rest ih =>
    intro x
    obtain ⟨y,hy,hs⟩ := ih x
    exact ⟨y,hy,hs.trans (slots x)⟩

/-- Both sides add the same number of names. -/
theorem names {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : Trace p r is js) : E.d ≤ E'.d ∧ D.d ≤ D'.d ∧ E'.d - E.d = D'.d - D.d := by
  induction h with
  | nil => exact ⟨le_rfl,le_rfl,by simp⟩
  | cons actual passive record rest ih =>
    rcases record.names actual with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
  | @selected E D D₁ E' D' p q r l is js actual passive same passive' slots maps rest ih =>
    have : D₁.d = D.d := actual.names_other (fun _ _ _ _ _ h => by cases h)
    omega

/-- Every new name of the original side sits after all names of the
replaying start, in the same order. -/
theorem slot_new {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : Trace p r is js) :
    ∀ y : Fin (E'.d+1), E.d < y.val → (r.slot y).val = D.d + (y.val - E.d) := by
  induction h with
  | nil p =>
    intro y hy
    have := y.isLt
    omega
  | @cons E D E₁ D₁ E' D' p q r i j is js actual passive record rest ih =>
    intro y hy
    rcases record.names actual with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · by_cases le : y.val ≤ E₁.d
      · obtain ⟨y',hy',hs'⟩ := rest.slot_old ⟨y.val,by omega⟩
        have e : y' = y := Fin.ext hy'
        subst e
        rw [hs']
        exact record.2.2.2.2.2.1 ⟨y'.val,by omega⟩ hy
      · rw [ih y (by omega)]
        omega
    · rw [ih y (by omega)]
      omega
  | @selected E D D₁ E' D' p q r l is js actual passive same passive' slots maps rest ih =>
    intro y hy
    have : D₁.d = D.d := actual.names_other (fun _ _ _ _ _ h => by cases h)
    rw [ih y hy,this]

/-- Every comparison stays passive with the same size of its passive block. -/
theorem passive_size {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : Trace p r is js) (pass : p.Passive) : r.Passive ∧ D'.n - E'.n = D.n - E.n := by
  induction h with
  | nil => exact ⟨pass,rfl⟩
  | cons actual passive record rest ih =>
    obtain ⟨rp,rs⟩ := ih record.2.2.2.1
    exact ⟨rp,rs.trans record.2.2.1.2.2.2.symm⟩
  | selected actual passive same passive' slots maps rest ih =>
    obtain ⟨rp,rs⟩ := ih passive'
    exact ⟨rp,rs.trans same.2.2.2.symm⟩

/-- Selections are replayed by selections. -/
theorem selects_only {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : Trace p r is js) (all : ∀ x ∈ is, x = .select) : ∀ x ∈ js, x = .select := by
  induction h with
  | nil =>
    intro x hx
    cases hx
  | cons actual passive record rest ih =>
    have hi := all _ List.mem_cons_self
    subst hi
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact record.select_eq
    · exact ih (fun y hy => all y (List.mem_cons_of_mem _ hy)) x hx
  | selected actual passive same passive' slots maps rest ih =>
    exact absurd (all _ List.mem_cons_self) (by intro h; cases h)

set_option maxHeartbeats 2000000 in
private theorem restrict_head_aux {p : Retention E D} {r : Retention E' D'} {l : ℕ} {L js : List Instruction}
    (h : Trace p r L js) :
    ∀ (tail : List Instruction), L = .restrict l :: tail → p.Passive → D.n = E.n →
      (∀ x ∈ tail, x = .select) →
    ∃ (pre rest : List Instruction) (Dm DJ : Endpoint source), js = pre ++ .restrict l :: rest ∧
      (∀ x ∈ pre, x = .select) ∧ (∀ x ∈ rest, x = .select) ∧
      D.Earlier Dm ∧ Dm.Earlier DJ ∧ DJ.Earlier D' ∧
      Dm.instructions = D.instructions ++ pre ∧ DJ.instructions = Dm.instructions ++ [.restrict l] ∧
      D'.instructions = DJ.instructions ++ rest := by
  induction h with
  | nil =>
    intro tail hl
    cases hl
  | @cons E D E₁ D₁ E' D' p q r i j is js actual passive record rest ih =>
    intro tail hl pass size all
    obtain ⟨hi,his⟩ := List.cons.inj hl
    subst hi his
    have act := record.2.1
    rcases record.1 with ⟨_,hi,_⟩ | ⟨_,_,_,_,hi,_,_⟩ | ⟨_,_,hi,_⟩ | ⟨l₀,l',a,hD,hi,hj,hord⟩ |
      ⟨_,_,_,_,_,_,_,_,_,hi,_,_⟩ | ⟨_,_,_,_,hi,_,_,_⟩ | ⟨hi,_⟩ | ⟨hi,_⟩
    all_goals try cases hi
    have hl' : l' = l := by
      rw [← hord,pass.1,size,Nat.sub_self,zero_add]
      simp
    subst hl' hj
    exact ⟨[],js,D,D₁,rfl,(fun _ h => by cases h),rest.selects_only all,Or.inl rfl,act.earlier,
      rest.earlier.2,(by simp),act.instructions,rest.instructions.1⟩
  | @selected E D D₁ E' D' p q r l₁ is js actual passive same passive' slots maps rest ih =>
    intro tail hl pass size all
    have nD : D₁.n = D.n := actual.ordinary_select rfl
    obtain ⟨pre,rest',Dm,DJ,hjs,allPre,allRest,h₁,h₂,h₃,i₁,i₂,i₃⟩ :=
      ih tail hl passive' (nD.trans size) all
    refine ⟨.select :: pre,rest',Dm,DJ,by rw [hjs]; rfl,?_,allRest,actual.earlier.trans h₁,h₂,h₃,?_,i₂,i₃⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact allPre x hx
    · rw [i₁,actual.instructions]
      simp

/-- A zero section followed by selections is replayed, after selections
of the replaying chart, by the same zero section followed by selections,
when nothing was added to the ordinary inputs. -/
theorem restrict_head {p : Retention E D} {r : Retention E' D'} {l : ℕ} {tail js : List Instruction}
    (h : Trace p r (.restrict l :: tail) js) (pass : p.Passive) (size : D.n = E.n)
    (all : ∀ x ∈ tail, x = .select) :
    ∃ (pre rest : List Instruction) (Dm DJ : Endpoint source), js = pre ++ .restrict l :: rest ∧
      (∀ x ∈ pre, x = .select) ∧ (∀ x ∈ rest, x = .select) ∧
      D.Earlier Dm ∧ Dm.Earlier DJ ∧ DJ.Earlier D' ∧
      Dm.instructions = D.instructions ++ pre ∧ DJ.instructions = Dm.instructions ++ [.restrict l] ∧
      D'.instructions = DJ.instructions ++ rest :=
  restrict_head_aux h tail rfl pass size all

end Retention.Trace

#print axioms Retention.StepRecord.names
#print axioms Retention.Trace.slot_old
#print axioms Retention.Trace.names
#print axioms Retention.Trace.slot_new
#print axioms Retention.Trace.passive_size
#print axioms Retention.Trace.selects_only
#print axioms Retention.Trace.restrict_head

end Hilbert16.CleanRoom
