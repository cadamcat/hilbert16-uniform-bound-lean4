import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CutTrace
import Hilbert16.CleanRoom.Tools.PaddedThicknessList
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.ReplayedBlockWidth
import Hilbert16.CleanRoom.Tools.ReplayedRegularBlock
import Hilbert16.CleanRoom.Tools.ReplayedThicknessList
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Transport
/-! # The thickness list replayed with quiet selections and cuts

The thickness list after stores may be run with runs of quiet operations,
selections and product cuts: a run before its axis, a run before its
correction which holds a selection, and a run after the correction. A replay
with quiet selections and cuts of such a list is a list of the same kind on
the replaying chart: stores of as many names, a run, a store and an affine
move from its origin, the center block of the replaying chart, and runs
around one correction. Inside the stores, the axis and the center block
nothing opens, so there the replay is a plain replay.
Source: `05-elimination.tex:233–262,302–318,870–930`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The thickness list after stores, with runs of quiet operations. -/
def thicknessListC (S : List Instruction) {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀)
    (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁) (Y : Endpoint source) (e l a : ℕ) (z : Fin Y.n)
    (b : Space a) (u : Space 1) (r₁ r₂ r₃ : List Instruction) : List Instruction :=
  S ++ r₁ ++ [.absorb f,.affine b₀ c₀ L₀] ++
    ([.absorb ((PacketFormula.base (Fin.last Y.d) :
        PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z e l (e-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[e-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) ++
    (r₂ ++ [.adjust] ++ r₃)

/-- The thickness list is the one with a selection before its axis, two
selections before its correction and nothing after. -/
theorem thicknessListC_nil (S : List Instruction) {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀)
    (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁) (Y : Endpoint source) (e l a : ℕ) (z : Fin Y.n)
    (b : Space a) (u : Space 1) :
    thicknessListC S f b₀ c₀ L₀ Y e l a z b u [.select] [.select, .select] [] =
      thicknessList S f b₀ c₀ L₀ Y e l a z b u := by
  simp [thicknessListC, thicknessList]

/-- Quiet operations store no name. -/
theorem front_scalarStores : ∀ {l : List Instruction}, (∀ x ∈ l, x.Front) →
    (l.map Instruction.scalarStores).sum = 0
  | [], _ => rfl
  | x :: l, h => by
    have hx := h x List.mem_cons_self
    have rest := front_scalarStores (l := l) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.map_cons, List.sum_cons, rest]
    revert hx
    cases x <;> simp [Instruction.Front, Instruction.scalarStores]

private theorem move_not_front {a b : ℕ} {u : Space a} {v : Space b} (M : Move u v) :
    ¬ M.instruction.Front := by
  cases M <;> simp [Move.instruction, Instruction.Front]

/-- A quiet operation keeps the ordinary inputs. -/
theorem ActualStep.front_n {U V : Endpoint source} {i : Instruction} (actual : ActualStep U V i)
    (h : i.Front) : U.n = V.n := by
  cases actual with
  | absorb D f adm ok pos can => exact h.elim
  | move D M ok points => exact (move_not_front M h).elim
  | solve H idx reg ok s strict along => exact h.elim
  | narrow D O W cut points => rfl
  | select D s strict => rfl
  | adjust D offset small fixed ok => exact h.elim

/-- A quiet operation is replayed by a quiet operation, a selection by a
selection. -/
theorem Retention.StepRecord.front {E D E' D' : Endpoint source} {p : Retention E D}
    {q : Retention E' D'} {i j : Instruction} (record : p.StepRecord q i j) (h : i.Front) :
    j.Front := by
  rcases record.1 with ⟨_,hi,hj⟩ | ⟨_,_,_,_,hi,hj,_⟩ | ⟨_,_,hi,hj⟩ | ⟨_,_,_,_,hi,hj,_⟩ |
    ⟨_,_,_,_,_,_,_,_,_,hi,hj,_⟩ | ⟨_,_,_,_,hi,hj,_,_⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
  all_goals
    subst hi
    subst hj
  all_goals trivial

namespace Retention

/-- A replay is a replay with quiet selections and cuts. -/
theorem Trace.toCut {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'}
    {is js : List Instruction} (h : p.Trace r is js) : p.CutTrace r is js := by
  induction h with
  | nil p => exact .nil p
  | cons actual passive record _ ih => exact .cons actual passive record ih
  | selected actual passive same passive' slots maps _ ih =>
    exact .quiet actual trivial passive same passive' slots maps trivial ih

namespace CutTrace

variable {E D E' D' : Endpoint source}

/-- The replaying chart appends exactly the replayed operations and the quiet
ones, and the original chart is continued by the original ones. -/
theorem instructions {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : p.CutTrace r is js) :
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
  | @quiet E D D₁ E' D' p q r i is js actual front passive same passive' slots maps opens rest ih =>
    obtain ⟨hD,hE,hm,hk⟩ := ih
    obtain ⟨cm,ck⟩ := actual.counts
    refine ⟨?_,hE,hm.trans cm,hk.trans ck⟩
    rw [hD,actual.instructions]
    simp

/-- Both charts are continued. -/
theorem earlier {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : p.CutTrace r is js) : E.Earlier E' ∧ D.Earlier D' := by
  induction h with
  | nil => exact ⟨Or.inl rfl,Or.inl rfl⟩
  | cons actual _ record _ ih => exact ⟨actual.earlier.trans ih.1,record.2.1.earlier.trans ih.2⟩
  | quiet actual _ _ _ _ _ _ _ _ ih => exact ⟨ih.1,actual.earlier.trans ih.2⟩

/-- A replay of a concatenation whose first part does not open splits into a
plain replay of the first part and a replay of the rest. -/
theorem split_closed {p : Retention E D} {r : Retention E' D'} (is : List Instruction)
    (closed : ∀ i ∈ is, ¬ i.Opens)
    {is' js : List Instruction} (h : p.CutTrace r (is ++ is') js) :
    ∃ (E₁ D₁ : Endpoint source) (q : Retention E₁ D₁) (js₁ js₂ : List Instruction),
      js = js₁ ++ js₂ ∧ p.Trace q is js₁ ∧ q.CutTrace r is' js₂ := by
  revert closed
  generalize eq : is ++ is' = all at h
  induction h generalizing is with
  | @nil E D p =>
    intro _
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq
    exact ⟨E,D,p,[],[],rfl,.nil p,.nil p⟩
  | @cons E D E₁ D₁ E' D' p q r i j is₀ js₀ actual passive record rest ih =>
    intro closed
    cases is with
    | nil =>
      subst eq
      exact ⟨E,D,p,[],j :: js₀,rfl,.nil p,.cons actual passive record rest⟩
    | cons i₀ is₁ =>
      obtain ⟨rfl,eq'⟩ := List.cons_eq_cons.mp eq
      obtain ⟨E₂,D₂,q',js₁,js₂,hjs,first,second⟩ :=
        ih is₁ eq' (fun i hi => closed i (List.mem_cons_of_mem _ hi))
      exact ⟨E₂,D₂,q',j :: js₁,js₂,by rw [hjs]; rfl,.cons actual passive record first,second⟩
  | @quiet E D D₁ E' D' p q r i₁ is₀ js₀ actual front passive same passive' slots maps opens rest ih =>
    intro closed
    cases is with
    | nil =>
      subst eq
      exact ⟨E,D,p,[],i₁ :: js₀,rfl,.nil p,.quiet actual front passive same passive' slots maps opens rest⟩
    | cons i₀ is₁ =>
      exfalso
      rw [← eq] at opens
      exact closed i₀ List.mem_cons_self opens

/-- A replay of nothing is a run of quiet operations. -/
theorem nil_front {p : Retention E D} {r : Retention E' D'} {js : List Instruction}
    (h : p.CutTrace r [] js) : (∀ x ∈ js, x.Front) ∧ E = E' := by
  generalize eq : ([] : List Instruction) = is at h
  induction h with
  | nil => exact ⟨(fun _ h => by cases h), rfl⟩
  | cons => cases eq
  | quiet _ front _ _ _ _ _ _ _ ih =>
    obtain ⟨hjs, hE⟩ := ih eq
    refine ⟨fun x hx => ?_, hE⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact front
    · exact hjs x hx

/-- An old quiet operation, after quiet operations, is replayed by a quiet
operation, a selection by a selection. -/
theorem front_head {p : Retention E D} {r : Retention E' D'} {i : Instruction} {is js : List Instruction}
    (hi : i.Front) (h : p.CutTrace r (i :: is) js) :
    ∃ (E₁ D₁ : Endpoint source) (q : Retention E₁ D₁) (qs : List Instruction) (j : Instruction)
      (js' : List Instruction),
      js = qs ++ j :: js' ∧ (∀ x ∈ qs, x.Front) ∧ j.Front ∧ (i = .select → j = .select) ∧
        q.CutTrace r is js' ∧ E.Earlier E₁ ∧ D.Earlier D₁ ∧ E₁.instructions = E.instructions ++ [i] ∧
        D₁.instructions = D.instructions ++ (qs ++ [j]) ∧ E₁.n = E.n ∧ D₁.n = D.n := by
  generalize eq : i :: is = all at h
  induction h with
  | nil => cases eq
  | @cons E D E₁ D₁ E' D' p q r i₀ j is₀ js₀ actual passive record rest ih =>
    obtain ⟨rfl,rfl⟩ := List.cons_eq_cons.mp eq
    refine ⟨E₁,D₁,q,[],j,js₀,rfl,(fun _ h => by cases h),record.front hi,?_,rest,actual.earlier,
      record.2.1.earlier,actual.instructions,by simp [record.2.1.instructions],
      (actual.front_n hi).symm,(record.2.1.front_n (record.front hi)).symm⟩
    rintro rfl
    exact record.select_eq
  | @quiet E D D₁ E' D' p q r i₁ is₀ js₀ actual front passive same passive' slots maps opens rest ih =>
    obtain ⟨E₂,D₂,q',qs,j,js',hjs,hqs,hj,hsel,tr,hE,hD,iE,iD,nE,nD⟩ := ih eq
    refine ⟨E₂,D₂,q',i₁ :: qs,j,js',by rw [hjs]; rfl,?_,hj,hsel,tr,hE,actual.earlier.trans hD,iE,?_,nE,
      nD.trans (actual.front_n front).symm⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact front
      · exact hqs x hx
    · simp [iD,actual.instructions]

/-- An old correction, after quiet operations, is replayed by a correction. -/
theorem adjust_head {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : p.CutTrace r (.adjust :: is) js) :
    ∃ (E₁ D₁ : Endpoint source) (q : Retention E₁ D₁) (qs js' : List Instruction),
      js = qs ++ .adjust :: js' ∧ (∀ x ∈ qs, x.Front) ∧ q.CutTrace r is js' ∧ E.Earlier E₁ ∧
        D.Earlier D₁ ∧ E₁.instructions = E.instructions ++ [.adjust] ∧
        D₁.instructions = D.instructions ++ (qs ++ [.adjust]) := by
  generalize eq : (Instruction.adjust :: is) = all at h
  induction h with
  | nil => cases eq
  | @cons E D E₁ D₁ E' D' p q r i₀ j is₀ js₀ actual passive record rest ih =>
    obtain ⟨rfl,rfl⟩ := List.cons_eq_cons.mp eq
    have hj : j = .adjust := record.adjust_eq
    subst hj
    exact ⟨E₁,D₁,q,[],js₀,rfl,(fun _ h => by cases h),rest,actual.earlier,record.2.1.earlier,
      actual.instructions,by simp [record.2.1.instructions]⟩
  | @quiet E D D₁ E' D' p q r i₁ is₀ js₀ actual front passive same passive' slots maps opens rest ih =>
    obtain ⟨E₂,D₂,q',qs,js',hjs,hqs,tr,hE,hD,iE,iD⟩ := ih eq
    refine ⟨E₂,D₂,q',i₁ :: qs,js',by rw [hjs]; rfl,?_,tr,hE,actual.earlier.trans hD,iE,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact front
      · exact hqs x hx
    · simp [iD,actual.instructions]

/-- A run of old quiet operations, after quiet operations, is replayed by a
run of quiet operations which holds a selection where the old run does. -/
theorem front_run {r : Retention E' D'} :
    ∀ (qs : List Instruction), (∀ x ∈ qs, x.Front) → ∀ {E D : Endpoint source} {p : Retention E D}
      {is js : List Instruction}, p.CutTrace r (qs ++ is) js →
      ∃ (E₁ D₁ : Endpoint source) (q : Retention E₁ D₁) (qs' js' : List Instruction),
        js = qs' ++ js' ∧ (∀ x ∈ qs', x.Front) ∧ (Instruction.select ∈ qs → Instruction.select ∈ qs') ∧
          q.CutTrace r is js' ∧ E.Earlier E₁ ∧ D.Earlier D₁ ∧
          E₁.instructions = E.instructions ++ qs ∧ D₁.instructions = D.instructions ++ qs' ∧
          E₁.n = E.n ∧ D₁.n = D.n
  | [], _, E, D, p, is, js, h =>
    ⟨E,D,p,[],js,rfl,(fun _ h => by cases h),(fun h => by cases h),h,Or.inl rfl,Or.inl rfl,by simp,by simp,
      rfl,rfl⟩
  | i :: qs, hq, E, D, p, is, js, h => by
    rw [List.cons_append] at h
    obtain ⟨E₁,D₁,q,qs₁,j,js₁,hjs,hqs₁,hj,hsel,tr,hE,hD,iE,iD,nE,nD⟩ := h.front_head (hq i List.mem_cons_self)
    obtain ⟨E₂,D₂,q',qs₂,js₂,hjs₂,hqs₂,hsel₂,tr',hE',hD',iE',iD',nE',nD'⟩ :=
      front_run qs (fun x hx => hq x (List.mem_cons_of_mem _ hx)) tr
    refine ⟨E₂,D₂,q',qs₁ ++ j :: qs₂,js₂,?_,?_,?_,tr',hE.trans hE',hD.trans hD',?_,?_,nE'.trans nE,
      nD'.trans nD⟩
    · rw [hjs,hjs₂]
      simp
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact hqs₁ x hx
      · exact hj
      · exact hqs₂ x hx
    · intro hs
      rcases List.mem_cons.mp hs with e | hs
      · rw [hsel e.symm]
        simp
      · simp [hsel₂ hs]
    · rw [iE',iE]
      simp
    · rw [iD',iD]
      simp

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A passive replay with quiet selections and cuts of the thickness list
after stores of the ordinary inputs, with runs of quiet operations, is the
thickness list after as many stores on the replaying chart, with runs of quiet
operations, through its charts. -/
theorem stored_thickness_listC {p : Retention E D} {r : Retention E' D'} (pass : p.Passive)
    (S : List Instruction) (absorbs : ∀ i ∈ S, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f)
    {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀) (b₀ c₀ : Space N₁)
    (L₀ : Space N₁ ≃L[ℝ] Space N₁)
    {Y : Endpoint source} {e l a : ℕ} {z : Fin Y.n} (b : Space a) (u : Space 1)
    (dimY : Y.n = a+1) (lastz : z.val+1 = Y.n) (dY : Y.d = E.d + S.length + 1)
    {r₁ r₂ r₃ : List Instruction} (h₁ : ∀ x ∈ r₁, x.Front) (h₂ : ∀ x ∈ r₂, x.Front)
    (h₃ : ∀ x ∈ r₃, x.Front) (sel : Instruction.select ∈ r₂) {js : List Instruction}
    (trace : p.CutTrace r (thicknessListC S f b₀ c₀ L₀ Y e l a z b u r₁ r₂ r₃) js) :
    ∃ (X₂ V W₂ : Endpoint source) (S' : List Instruction) (f' : X₂.Expression) (c' : Space X₂.n)
      (L' : Space X₂.n ≃L[ℝ] Space X₂.n) (a' : ℕ) (z' : Fin V.n) (b' : Space a')
      (r₁' r₂' r₃' : List Instruction),
      V.n = a'+1 ∧ z'.val+1 = V.n ∧ V.d = D.d + S.length + 1 ∧ X₂.n = D.n ∧ V.n = X₂.n ∧
      S'.length = S.length ∧ (∀ i ∈ S', ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f) ∧
      (∀ x ∈ r₁', x.Front) ∧ (∀ x ∈ r₂', x.Front) ∧ (∀ x ∈ r₃', x.Front) ∧ Instruction.select ∈ r₂' ∧
      js = thicknessListC S' f' X₂.b c' L' V e l a' z' b' u r₁' r₂' r₃' ∧
      ∃ (_ : D.Earlier X₂) (_ : X₂.Earlier V) (_ : V.Earlier W₂) (_ : W₂.Earlier D'),
        X₂.instructions = D.instructions ++ S' ++ r₁' ∧
        V.instructions = X₂.instructions ++ [.absorb f',.affine X₂.b c' L'] ∧
        W₂.instructions = V.instructions ++
          [.absorb ((PacketFormula.base (Fin.last V.d) :
            PacketFormula (V.d+1) V.n V.m V.k).centerSum z' e l (e-1))] ++
          Replacement.regular b' u 0 ((PacketFormula.deriv (Fin.last a'))^[e-1]
            (.base (Fin.last V.d).castSucc : PacketFormula (V.d+2) (a'+1) V.m V.k)) ∧
        D'.instructions = W₂.instructions ++ (r₂' ++ [.adjust] ++ r₃') := by
  have trace' : p.CutTrace r (S ++ (r₁ ++ ([.absorb f,.affine b₀ c₀ L₀] ++
      (([.absorb ((PacketFormula.base (Fin.last Y.d) :
          PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z e l (e-1))] ++
        Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[e-1]
          (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) ++
      (r₂ ++ ([.adjust] ++ r₃)))))) js := by
    simpa only [thicknessListC, List.append_assoc] using trace
  -- the stores
  have closedS : ∀ i ∈ S, ¬ i.Opens := by
    intro i hi
    obtain ⟨_,_,_,_,_,rfl⟩ := absorbs i hi
    exact id
  obtain ⟨E₁,D₁,q₁,jsS,rest₁,rfl,trS,tr₁⟩ := trace'.split_closed S closedS
  obtain ⟨lenS,_,_,dE₁,dD₁,nD₁,allS⟩ := trS.absorb_block pass absorbs
  -- the run before the axis
  obtain ⟨E₀,D₀,q₀,r₁',rest₀,rfl,hr₁',_,tr₀,hE₀,hD₀,iE₀,iD₀,_,nD₀⟩ := tr₁.front_run r₁ h₁
  have dE₀ : E₀.d = E₁.d := by
    rw [Endpoint.d_of_instructions iE₀,front_scalarStores h₁,Nat.add_zero]
  have dD₀ : D₀.d = D₁.d := by
    rw [Endpoint.d_of_instructions iD₀,front_scalarStores hr₁',Nat.add_zero]
  -- the axis
  have closedA : ∀ i ∈ [Instruction.absorb f,.affine b₀ c₀ L₀], ¬ i.Opens := by
    intro i hi
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
    rcases hi with rfl | rfl <;> exact id
  obtain ⟨E₂,D₂,q₂,jsA,rest₂,rfl,trA,tr₂⟩ := tr₀.split_closed _ closedA
  obtain ⟨⟨f',c',L',hA⟩,pass₂,_,dE₂,dD₂,slotA,nD₂⟩ := trA.axis_block f b₀ c₀ L₀
  -- the center block
  have closedC : ∀ i ∈ ([.absorb ((PacketFormula.base (Fin.last Y.d) :
          PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z e l (e-1))] ++
        Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[e-1]
          (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))), ¬ i.Opens := by
    intro i hi
    simp only [Replacement.regular,Replacement.withFresh,List.singleton_append,List.mem_cons,
      List.mem_nil_iff,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> exact id
  obtain ⟨E₃,D₃,q₃,jsC,jsT,rfl,trC,trT⟩ := tr₂.split_closed _ closedC
  have slotLast : ∀ x : Fin (E₂.d+1), x.val = Y.d → (q₂.slot x).val = D₂.d := by
    intro x hx
    rw [slotA x (by omega)]
    omega
  obtain ⟨a',hV,z',hz',b',hC⟩ := trC.regular_center_block pass₂ b u dimY lastz slotLast
  -- the runs around the correction
  obtain ⟨E₄,D₄,q₄,r₂',rest₄,rfl,hr₂',sel₂,tr₄,_,_,_,_,_,_⟩ := trT.front_run r₂ h₂
  obtain ⟨E₅,D₅,q₅,qsA,rest₅,rfl,hqsA,tr₅,_,_,_,_⟩ := tr₄.adjust_head
  have tr₅' : q₅.CutTrace r (r₃ ++ []) rest₅ := by
    rw [List.append_nil]
    exact tr₅
  obtain ⟨E₆,D₆,q₆,r₃',rest₆,rfl,hr₃',_,tr₆,_,_,_,_,_,_⟩ := tr₅'.front_run r₃ h₃
  obtain ⟨hrest,_⟩ := tr₆.nil_front
  subst hA hC
  obtain ⟨iS,_,_,_⟩ := trS.instructions
  obtain ⟨iA,_,_,_⟩ := trA.instructions
  obtain ⟨iC,_,_,_⟩ := trC.instructions
  obtain ⟨iT,_,_,_⟩ := trT.instructions
  have tail : r₂' ++ (qsA ++ .adjust :: (r₃' ++ rest₆)) = (r₂' ++ qsA) ++ [.adjust] ++ (r₃' ++ rest₆) := by
    simp
  refine ⟨D₀,D₂,D₃,jsS,f',c',L',a',z',b',r₁',r₂' ++ qsA,r₃' ++ rest₆,hV,hz',by omega,nD₀.trans nD₁,nD₂,
    lenS,allS,hr₁',?_,?_,?_,?_,trS.earlier.2.trans hD₀,trA.earlier.2,trC.earlier.2,trT.earlier.2,?_,iA,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hr₂' x hx
    · exact hqsA x hx
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hr₃' x hx
    · exact hrest x hx
  · exact List.mem_append_left _ (sel₂ sel)
  · rw [tail]
    simp only [thicknessListC,List.append_assoc]
  · rw [iD₀,iS]
  · rw [iC]
    simp only [List.append_assoc]
  · rw [iT,tail]

end CutTrace

end Retention

#print axioms thicknessListC_nil
#print axioms front_scalarStores
#print axioms ActualStep.front_n
#print axioms Retention.StepRecord.front
#print axioms Retention.Trace.toCut
#print axioms Retention.CutTrace.instructions
#print axioms Retention.CutTrace.earlier
#print axioms Retention.CutTrace.split_closed
#print axioms Retention.CutTrace.nil_front
#print axioms Retention.CutTrace.front_head
#print axioms Retention.CutTrace.adjust_head
#print axioms Retention.CutTrace.front_run
#print axioms Retention.CutTrace.stored_thickness_listC

end Hilbert16.CleanRoom
