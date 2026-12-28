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
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.ReplayedRegularBlock
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Transport
import Hilbert16.PackageProofs.OrdinaryPromotion.ExponentTransport
/-! # The replayed stored thickness prefix

A passive replay of the stores, the normalized axis, the center block and
the final selections and correction of the projected center is the same
list of operations on the replaying chart: stores, an affine move from its
origin, the center block of the replaying chart, two selections and a
correction. The replay inserts no selection, since the list contains no
zero section.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:233–269,710–748,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A selection is replayed by a selection. -/
theorem Retention.StepRecord.select_eq {E D E' D' : Endpoint source} {p : Retention E D}
    {q : Retention E' D'} {j : Instruction} (record : p.StepRecord q .select j) : j = .select := by
  rcases record.1 with ⟨_,hi,hj⟩ | ⟨_,_,_,_,hi,hj,_⟩ | ⟨_,_,hi,hj⟩ | ⟨_,_,_,_,hi,hj,_⟩ |
    ⟨_,_,_,_,_,_,_,_,_,hi,hj,_⟩ | ⟨_,_,_,_,hi,hj,_,_⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
  all_goals first | exact hj | cases hi

/-- A correction is replayed by a correction. -/
theorem Retention.StepRecord.adjust_eq {E D E' D' : Endpoint source} {p : Retention E D}
    {q : Retention E' D'} {j : Instruction} (record : p.StepRecord q .adjust j) : j = .adjust := by
  rcases record.1 with ⟨_,hi,hj⟩ | ⟨_,_,_,_,hi,hj,_⟩ | ⟨_,_,hi,hj⟩ | ⟨_,_,_,_,hi,hj,_⟩ |
    ⟨_,_,_,_,_,_,_,_,_,hi,hj,_⟩ | ⟨_,_,_,_,hi,hj,_,_⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
  all_goals first | exact hj | cases hi

namespace Retention.Trace

/-- Two selections and a correction are replayed by two selections and a
correction. -/
theorem select_adjust_tail {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'}
    {js : List Instruction} (h : p.Trace r [.select,.select,.adjust] js) :
    js = [.select,.select,.adjust] := by
  obtain ⟨_,_,_,j₀,js₀,rfl,_,_,rec₀,tr₀⟩ := h.cons_inv (fun _ h => by cases h)
  obtain ⟨_,_,_,j₁,js₁,rfl,_,_,rec₁,tr₁⟩ := tr₀.cons_inv (fun _ h => by cases h)
  obtain ⟨_,_,_,j₂,js₂,rfl,_,_,rec₂,tr₂⟩ := tr₁.cons_inv (fun _ h => by cases h)
  rw [tr₂.nil_inv,rec₀.select_eq,rec₁.select_eq,rec₂.adjust_eq]

/-- A passive replay of stores is a list of as many stores; it adds as
many names on both sides, keeps the ordinary inputs of the replaying chart
and the size of the passive block, and stays passive. -/
theorem absorb_block {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'}
    {is js : List Instruction} (h : p.Trace r is js) (pass : p.Passive)
    (absorbs : ∀ i ∈ is, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f) :
    js.length = is.length ∧ r.Passive ∧ D'.n - E'.n = D.n - E.n ∧ E'.d = E.d + is.length ∧
      D'.d = D.d + is.length ∧ D'.n = D.n ∧
      ∀ j ∈ js, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), j = .absorb f := by
  induction h with
  | nil => exact ⟨rfl,pass,rfl,rfl,rfl,rfl,fun _ h => by cases h⟩
  | @cons E D E₁ D₁ E' D' p q r i j is js actual passive record rest ih =>
    obtain ⟨d,N,M,K,f,rfl⟩ := absorbs i (by simp)
    obtain ⟨_,_,_,_,hj⟩ := Retention.step_absorb_map record.1
    obtain ⟨len,rpass,size,dE,dD,nD,all⟩ := ih record.2.2.2.1 (fun i hi => absorbs i (by simp [hi]))
    have dE₁ : E₁.d = E.d+1 := actual.names_absorb rfl
    have dD₁ : D₁.d = D.d+1 := record.2.1.names_absorb hj
    have nD₁ : D₁.n = D.n := record.2.1.ordinary_absorb hj
    refine ⟨by simp [len],rpass,size.trans record.2.2.1.2.2.2.symm,?_,?_,nD.trans nD₁,?_⟩
    · simp only [List.length_cons]
      omega
    · simp only [List.length_cons]
      omega
    · intro j' hj'
      rcases List.mem_cons.mp hj' with rfl | hj'
      · exact ⟨_,_,_,_,_,hj⟩
      · exact all j' hj'
  | @selected E D D₁ E' D' p q r l is js actual passive same passive' slots maps rest ih =>
    obtain ⟨_,_,_,_,_,bad⟩ := absorbs (.restrict l) (by simp)
    cases bad

private theorem move_instruction_ne_select {N L : ℕ} {a : Space N} {c : Space L}
    (move : Move a c) : move.instruction ≠ .select := by
  cases move <;> intro eq <;> cases eq

/-- A selection keeps the ordinary inputs. -/
theorem _root_.Hilbert16.CleanRoom.ActualStep.ordinary_select {U V : Endpoint source} {i : Instruction}
    (h : ActualStep U V i) (hi : i = .select) : V.n = U.n := by
  cases h with
  | absorb => cases hi
  | move U M _ _ => exact absurd hi (move_instruction_ne_select M)
  | solve => cases hi
  | adjust => cases hi
  | narrow => cases hi
  | select => rfl

set_option maxHeartbeats 8000000 in
/-- A passive replay of the stored thickness prefix of a projected center
is the stored thickness prefix of the replaying chart, through its charts:
stores, a normalized axis from its origin, the center block of the replaying
chart, two selections and a correction. -/
theorem stored_thickness_list {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} (pass : p.Passive) (S : List Instruction)
    (absorbs : ∀ i ∈ S, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f)
    {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀) (b₀ c₀ : Space N₁)
    (L₀ : Space N₁ ≃L[ℝ] Space N₁)
    {Y : Endpoint source} {e l a : ℕ} {z : Fin Y.n} (b : Space a) (u : Space 1)
    (dimY : Y.n = a+1) (lastz : z.val+1 = Y.n) (dY : Y.d = E.d + S.length + 1) {js : List Instruction}
    (trace : p.Trace r (S ++ [.select] ++ [.absorb f,.affine b₀ c₀ L₀] ++
      ([.absorb ((PacketFormula.base (Fin.last Y.d) :
          PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z e l (e-1))] ++
        Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[e-1]
          (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) ++
      [.select,.select,.adjust]) js) :
    ∃ (X₂ V W₂ : Endpoint source) (S' : List Instruction) (f' : X₂.Expression) (c' : Space X₂.n)
      (L' : Space X₂.n ≃L[ℝ] Space X₂.n) (a' : ℕ) (z' : Fin V.n) (b' : Space a'),
      V.n = a'+1 ∧ z'.val+1 = V.n ∧ V.d = D.d + S.length + 1 ∧ X₂.n = D.n ∧ V.n = X₂.n ∧
      S'.length = S.length ∧ (∀ i ∈ S', ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f) ∧
      js = S' ++ [.select] ++ [.absorb f',.affine X₂.b c' L'] ++
        ([.absorb ((PacketFormula.base (Fin.last V.d) :
            PacketFormula (V.d+1) V.n V.m V.k).centerSum z' e l (e-1))] ++
          Replacement.regular b' u 0 ((PacketFormula.deriv (Fin.last a'))^[e-1]
            (.base (Fin.last V.d).castSucc : PacketFormula (V.d+2) (a'+1) V.m V.k))) ++
        [.select,.select,.adjust] ∧
      ∃ (_ : D.Earlier X₂) (_ : X₂.Earlier V) (_ : V.Earlier W₂) (_ : W₂.Earlier D'),
        X₂.instructions = D.instructions ++ S' ++ [.select] ∧
        V.instructions = X₂.instructions ++ [.absorb f',.affine X₂.b c' L'] ∧
        W₂.instructions = V.instructions ++
          [.absorb ((PacketFormula.base (Fin.last V.d) :
            PacketFormula (V.d+1) V.n V.m V.k).centerSum z' e l (e-1))] ++
          Replacement.regular b' u 0 ((PacketFormula.deriv (Fin.last a'))^[e-1]
            (.base (Fin.last V.d).castSucc : PacketFormula (V.d+2) (a'+1) V.m V.k)) ∧
        D'.instructions = W₂.instructions ++ [.select,.select,.adjust] := by
  have trace' : p.Trace r (S ++ ([.select] ++ ([.absorb f,.affine b₀ c₀ L₀] ++
      (([.absorb ((PacketFormula.base (Fin.last Y.d) :
          PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z e l (e-1))] ++
        Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[e-1]
          (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) ++
      [.select,.select,.adjust])))) js := by
    simpa only [List.append_assoc] using trace
  obtain ⟨E₁,D₁,q₁,js₁,rest₁,rfl,trS,tr₁⟩ := trace'.split S
  obtain ⟨lenS,pass₁,_,dE₁,dD₁,nD₁,allS⟩ := trS.absorb_block pass absorbs
  obtain ⟨E₀,D₀,q₀,jsSel,rest₀,rfl,trSel,tr₀⟩ := tr₁.split [.select]
  have eSel := trSel.earlier.2
  obtain ⟨iSel,_,_,_⟩ := trSel.instructions
  obtain ⟨E₀',D₀',q₀',j₀,js₀,hjs₀,act₀,_,rec₀,tr₀'⟩ := trSel.cons_inv (fun _ h => by cases h)
  obtain ⟨hnil,hE₀,hD₀,_⟩ := tr₀'.nil_inv_eq
  subst hE₀ hD₀
  have hj₀ : j₀ = .select := rec₀.select_eq
  subst hj₀
  rw [hnil] at hjs₀
  subst hjs₀
  have dE₀ : E₀'.d = E₁.d := act₀.names_other (fun _ _ _ _ _ h => by cases h)
  have dD₀ : D₀'.d = D₁.d := rec₀.2.1.names_other (fun _ _ _ _ _ h => by cases h)
  have nD₀ : D₀'.n = D₁.n := rec₀.2.1.ordinary_select rfl
  obtain ⟨E₂,D₂,q₂,jsA,rest₂,rfl,trA,tr₂⟩ := tr₀.split [.absorb f,.affine b₀ c₀ L₀]
  obtain ⟨⟨f',c',L',hA⟩,pass₂,_,dE₂,dD₂,slotA,nD₂⟩ := trA.axis_block f b₀ c₀ L₀
  obtain ⟨E₃,D₃,q₃,jsC,jsT,rfl,trC,trT⟩ := tr₂.split ([.absorb ((PacketFormula.base (Fin.last Y.d) :
          PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z e l (e-1))] ++
        Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[e-1]
          (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)))
  have slotLast : ∀ x : Fin (E₂.d+1), x.val = Y.d → (q₂.slot x).val = D₂.d := by
    intro x hx
    rw [slotA x (by omega)]
    omega
  obtain ⟨a',hV,z',hz',b',hC⟩ := trC.regular_center_block pass₂ b u dimY lastz slotLast
  have hT := trT.select_adjust_tail
  subst hA hC hT
  obtain ⟨iS,_,_,_⟩ := trS.instructions
  obtain ⟨iA,_,_,_⟩ := trA.instructions
  obtain ⟨iC,_,_,_⟩ := trC.instructions
  obtain ⟨iT,_,_,_⟩ := trT.instructions
  refine ⟨D₀',D₂,D₃,js₁,f',c',L',a',z',b',hV,hz',by omega,nD₀.trans nD₁,nD₂,lenS,allS,?_,
    trS.earlier.2.trans eSel,trA.earlier.2,trC.earlier.2,trT.earlier.2,by rw [iSel,iS],iA,?_,iT⟩
  · simp only [List.append_assoc]
  · rw [iC]
    simp only [List.append_assoc]

end Retention.Trace

#print axioms Retention.StepRecord.select_eq
#print axioms Retention.StepRecord.adjust_eq
#print axioms Retention.Trace.select_adjust_tail
#print axioms Retention.Trace.absorb_block
#print axioms Retention.Trace.stored_thickness_list
#print axioms ActualStep.ordinary_select

end Hilbert16.CleanRoom
