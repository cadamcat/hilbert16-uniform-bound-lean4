import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PaddedTrace
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.ReplayedBlockWidth
import Hilbert16.CleanRoom.Tools.ReplayedRegularBlock
import Hilbert16.CleanRoom.Tools.ReplayedThicknessList
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
/-! # The thickness list replayed with quiet selections

The thickness list after stores may be run with longer runs of selections: its
selection after the stores, its two selections before the correction, and a run
of selections after the correction. A replay with quiet selections of such a
list is a list of the same kind on the replaying chart: stores of as many
names, a run of selections, a store and an affine move from its origin, the
center block of the replaying chart, and runs of selections around one
correction. Inside the stores, the axis and the center block nothing opens, so
there the replay is a plain replay.
Source: `05-elimination.tex:233–262,302–318,870–930`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The thickness list after stores, with runs of selections. -/
def thicknessListR (S : List Instruction) {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀)
    (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁) (Y : Endpoint source) (e l a : ℕ) (z : Fin Y.n)
    (b : Space a) (u : Space 1) (k₁ k₂ k₃ : ℕ) : List Instruction :=
  S ++ List.replicate (k₁+1) .select ++ [.absorb f,.affine b₀ c₀ L₀] ++
    ([.absorb ((PacketFormula.base (Fin.last Y.d) :
        PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z e l (e-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[e-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) ++
    (List.replicate (k₂+2) .select ++ [.adjust] ++ List.replicate k₃ .select)

/-- The thickness list is the one with the shortest runs. -/
theorem thicknessListR_zero (S : List Instruction) {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀)
    (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁) (Y : Endpoint source) (e l a : ℕ) (z : Fin Y.n)
    (b : Space a) (u : Space 1) :
    thicknessListR S f b₀ c₀ L₀ Y e l a z b u 0 0 0 = thicknessList S f b₀ c₀ L₀ Y e l a z b u := by
  simp [thicknessListR, thicknessList]

/-- Selections store no name. -/
theorem replicate_select_stores (c : ℕ) :
    ((List.replicate c Instruction.select).map Instruction.scalarStores).sum = 0 := by
  simp [Instruction.scalarStores]

namespace Retention.PaddedTrace

variable {E D E' D' : Endpoint source}

/-- A replay of a concatenation whose first part does not open splits into a
plain replay of the first part and a replay of the rest. -/
theorem split_closed {p : Retention E D} {r : Retention E' D'} (is : List Instruction)
    (closed : ∀ i ∈ is, i ≠ .select ∧ i ≠ .adjust ∧ ∀ l, i ≠ .restrict l)
    {is' js : List Instruction} (h : p.PaddedTrace r (is ++ is') js) :
    ∃ (E₁ D₁ : Endpoint source) (q : Retention E₁ D₁) (js₁ js₂ : List Instruction),
      js = js₁ ++ js₂ ∧ p.Trace q is js₁ ∧ q.PaddedTrace r is' js₂ := by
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
  | @quiet E D D₁ E' D' p q r is₀ js₀ actual passive same passive' slots maps opens rest ih =>
    intro closed
    cases is with
    | nil =>
      subst eq
      exact ⟨E,D,p,[],.select :: js₀,rfl,.nil p,.quiet actual passive same passive' slots maps opens rest⟩
    | cons i₀ is₁ =>
      exfalso
      rw [← eq] at opens
      obtain ⟨h₁,h₂,h₃⟩ := closed i₀ List.mem_cons_self
      cases i₀ with
      | select => exact h₁ rfl
      | adjust => exact h₂ rfl
      | restrict l => exact h₃ l rfl
      | _ => exact opens

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A passive replay with quiet selections of the thickness list after stores
of the ordinary inputs, with runs of selections, is the thickness list after as
many stores on the replaying chart, with runs of selections, through its
charts. -/
theorem stored_thickness_listR {p : Retention E D} {r : Retention E' D'} (pass : p.Passive)
    (S : List Instruction) (absorbs : ∀ i ∈ S, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f)
    {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀) (b₀ c₀ : Space N₁)
    (L₀ : Space N₁ ≃L[ℝ] Space N₁)
    {Y : Endpoint source} {e l a : ℕ} {z : Fin Y.n} (b : Space a) (u : Space 1)
    (dimY : Y.n = a+1) (lastz : z.val+1 = Y.n) (dY : Y.d = E.d + S.length + 1) {k₁ k₂ k₃ : ℕ}
    {js : List Instruction}
    (trace : p.PaddedTrace r (thicknessListR S f b₀ c₀ L₀ Y e l a z b u k₁ k₂ k₃) js) :
    ∃ (X₂ V W₂ : Endpoint source) (S' : List Instruction) (f' : X₂.Expression) (c' : Space X₂.n)
      (L' : Space X₂.n ≃L[ℝ] Space X₂.n) (a' : ℕ) (z' : Fin V.n) (b' : Space a') (k₁' k₂' k₃' : ℕ),
      V.n = a'+1 ∧ z'.val+1 = V.n ∧ V.d = D.d + S.length + 1 ∧ X₂.n = D.n ∧ V.n = X₂.n ∧
      S'.length = S.length ∧ (∀ i ∈ S', ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f) ∧
      js = thicknessListR S' f' X₂.b c' L' V e l a' z' b' u k₁' k₂' k₃' ∧
      ∃ (_ : D.Earlier X₂) (_ : X₂.Earlier V) (_ : V.Earlier W₂) (_ : W₂.Earlier D'),
        X₂.instructions = D.instructions ++ S' ++ List.replicate (k₁'+1) .select ∧
        V.instructions = X₂.instructions ++ [.absorb f',.affine X₂.b c' L'] ∧
        W₂.instructions = V.instructions ++
          [.absorb ((PacketFormula.base (Fin.last V.d) :
            PacketFormula (V.d+1) V.n V.m V.k).centerSum z' e l (e-1))] ++
          Replacement.regular b' u 0 ((PacketFormula.deriv (Fin.last a'))^[e-1]
            (.base (Fin.last V.d).castSucc : PacketFormula (V.d+2) (a'+1) V.m V.k)) ∧
        D'.instructions = W₂.instructions ++
          (List.replicate (k₂'+2) .select ++ [.adjust] ++ List.replicate k₃' .select) := by
  have trace' : p.PaddedTrace r (S ++ (List.replicate (k₁+1) .select ++ ([.absorb f,.affine b₀ c₀ L₀] ++
      (([.absorb ((PacketFormula.base (Fin.last Y.d) :
          PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z e l (e-1))] ++
        Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[e-1]
          (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) ++
      (List.replicate (k₂+2) .select ++ ([.adjust] ++ List.replicate k₃ .select)))))) js := by
    simpa only [thicknessListR, List.append_assoc] using trace
  -- the stores
  have closedS : ∀ i ∈ S, i ≠ .select ∧ i ≠ .adjust ∧ ∀ l, i ≠ .restrict l := by
    intro i hi
    obtain ⟨_,_,_,_,_,rfl⟩ := absorbs i hi
    exact ⟨fun h => (by cases h),fun h => (by cases h),fun _ h => (by cases h)⟩
  obtain ⟨E₁,D₁,q₁,jsS,rest₁,rfl,trS,tr₁⟩ := trace'.split_closed S closedS
  obtain ⟨lenS,_,_,dE₁,dD₁,nD₁,allS⟩ := trS.absorb_block pass absorbs
  -- the first run of selections
  obtain ⟨E₀,D₀,q₀,c₀',rest₀,le₀,rfl,tr₀,hE₀,hD₀,iE₀,iD₀,_,nD₀⟩ := tr₁.select_run (k₁+1)
  have dE₀ : E₀.d = E₁.d := by
    rw [Endpoint.d_of_instructions iE₀,replicate_select_stores,Nat.add_zero]
  have dD₀ : D₀.d = D₁.d := by
    rw [Endpoint.d_of_instructions iD₀,replicate_select_stores,Nat.add_zero]
  obtain ⟨k₁',rfl⟩ : ∃ k, c₀' = k+1 := ⟨c₀'-1,by omega⟩
  -- the axis
  have closedA : ∀ i ∈ [Instruction.absorb f,.affine b₀ c₀ L₀],
      i ≠ .select ∧ i ≠ .adjust ∧ ∀ l, i ≠ .restrict l := by
    intro i hi
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
    rcases hi with rfl | rfl <;> exact ⟨fun h => (by cases h),fun h => (by cases h),fun _ h => (by cases h)⟩
  obtain ⟨E₂,D₂,q₂,jsA,rest₂,rfl,trA,tr₂⟩ := tr₀.split_closed _ closedA
  obtain ⟨⟨f',c',L',hA⟩,pass₂,_,dE₂,dD₂,slotA,nD₂⟩ := trA.axis_block f b₀ c₀ L₀
  -- the center block
  have closedC : ∀ i ∈ ([.absorb ((PacketFormula.base (Fin.last Y.d) :
          PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z e l (e-1))] ++
        Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[e-1]
          (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))),
      i ≠ .select ∧ i ≠ .adjust ∧ ∀ l, i ≠ .restrict l := by
    intro i hi
    simp only [Replacement.regular,Replacement.withFresh,List.singleton_append,List.mem_cons,
      List.mem_nil_iff,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨fun h => (by cases h),fun h => (by cases h),fun _ h => (by cases h)⟩
  obtain ⟨E₃,D₃,q₃,jsC,jsT,rfl,trC,trT⟩ := tr₂.split_closed _ closedC
  have slotLast : ∀ x : Fin (E₂.d+1), x.val = Y.d → (q₂.slot x).val = D₂.d := by
    intro x hx
    rw [slotA x (by omega)]
    omega
  obtain ⟨a',hV,z',hz',b',hC⟩ := trC.regular_center_block pass₂ b u dimY lastz slotLast
  -- the runs around the correction
  obtain ⟨E₄,D₄,q₄,c₂,rest₄,le₂,rfl,tr₄,_,_,_,_,_,_⟩ := trT.select_run (k₂+2)
  obtain ⟨E₅,D₅,q₅,c₃,rest₅,rfl,tr₅,_,_,_,_⟩ := tr₄.adjust_head
  have tr₅' : q₅.PaddedTrace r (List.replicate k₃ .select ++ []) rest₅ := by
    rw [List.append_nil]
    exact tr₅
  obtain ⟨E₆,D₆,q₆,c₄,rest₆,_,rfl,tr₆,_,_,_,_,_,_⟩ := tr₅'.select_run k₃
  obtain ⟨c₅,rfl,_⟩ := tr₆.nil_selects
  obtain ⟨k₂',hk₂⟩ : ∃ k, c₂ + c₃ = k+2 := ⟨c₂+c₃-2,by omega⟩
  have tail : List.replicate c₂ Instruction.select ++ (List.replicate c₃ .select ++ .adjust ::
      (List.replicate c₄ .select ++ List.replicate c₅ .select)) =
      List.replicate (k₂'+2) .select ++ [.adjust] ++ List.replicate (c₄+c₅) .select := by
    rw [← hk₂,List.replicate_add,List.replicate_add]
    simp only [List.append_assoc,List.cons_append,List.nil_append,List.singleton_append]
  subst hA hC
  obtain ⟨iS,_,_,_⟩ := trS.instructions
  obtain ⟨iA,_,_,_⟩ := trA.instructions
  obtain ⟨iC,_,_,_⟩ := trC.instructions
  obtain ⟨iT,_,_,_⟩ := trT.instructions
  refine ⟨D₀,D₂,D₃,jsS,f',c',L',a',z',b',k₁',k₂',c₄+c₅,hV,hz',by omega,nD₀.trans nD₁,nD₂,lenS,allS,?_,
    trS.earlier.2.trans hD₀,trA.earlier.2,trC.earlier.2,trT.earlier.2,?_,iA,?_,?_⟩
  · rw [tail]
    simp only [thicknessListR,List.append_assoc]
  · rw [iD₀,iS]
  · rw [iC]
    simp only [List.append_assoc]
  · rw [iT,tail]

end Retention.PaddedTrace

#print axioms thicknessListR_zero
#print axioms Retention.PaddedTrace.split_closed
#print axioms Retention.PaddedTrace.stored_thickness_listR

end Hilbert16.CleanRoom
