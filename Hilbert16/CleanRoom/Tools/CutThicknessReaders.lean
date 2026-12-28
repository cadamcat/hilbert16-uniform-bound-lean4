import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ArmedCorrections
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CutPairedReplay
import Hilbert16.CleanRoom.Tools.CutThicknessList
import Hilbert16.CleanRoom.Tools.CutTrace
import Hilbert16.CleanRoom.Tools.PaddedThicknessReaders
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.ReplayedBlockWidth
import Hilbert16.CleanRoom.Tools.ReplayedOrdinaryStores
import Hilbert16.CleanRoom.Tools.ReplayedThicknessWidth
import Hilbert16.CleanRoom.Tools.StoredCenterSection
import Hilbert16.CleanRoom.UnchangedSteps
/-! # The thickness list read through a replay with quiet selections and cuts

A replay with quiet selections and cuts of the thickness list after stores of
the ordinary inputs stores the shifted inputs in front, and is a thickness
list with runs of quiet operations: its corrections follow selections up to
cuts, and every regular width of an admitted chart is read exactly on the
chart which replays it, since quiet operations keep the inputs.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,302–318,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Instruction

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The stores of the thickness list with runs stand in front. -/
theorem thicknessListC_stores_split (S : List Instruction) {d₀ N₀ M₀ K₀ N₁ : ℕ}
    (f : PacketFormula d₀ N₀ M₀ K₀) (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁) (Y : Endpoint source)
    (e l a : ℕ) (z : Fin Y.n) (b : Space a) (u : Space 1) (r₁ r₂ r₃ : List Instruction) :
    thicknessListC S f b₀ c₀ L₀ Y e l a z b u r₁ r₂ r₃ =
      S ++ (r₁ ++ [.absorb f,.affine b₀ c₀ L₀] ++ ([.absorb ((PacketFormula.base (Fin.last Y.d) :
        PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z e l (e-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[e-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) ++
      (r₂ ++ [.adjust] ++ r₃)) := by
  simp only [thicknessListC, List.append_assoc]

/-- The thickness list with runs holds its correction. -/
theorem adjust_mem_thicknessListC (S : List Instruction) {d₀ N₀ M₀ K₀ N₁ : ℕ}
    (f : PacketFormula d₀ N₀ M₀ K₀) (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁) (Y : Endpoint source)
    (e l a : ℕ) (z : Fin Y.n) (b : Space a) (u : Space 1) (r₁ r₂ r₃ : List Instruction) :
    Instruction.adjust ∈ thicknessListC S f b₀ c₀ L₀ Y e l a z b u r₁ r₂ r₃ := by
  simp [thicknessListC]

/-- A quiet operation keeps the inputs. -/
theorem Instruction.Front.keepsInputs {i : Instruction} (h : i.Front) : i.keepsInputs := by
  cases i <;> trivial

/-- After a run of quiet operations holding a selection the record is set. -/
theorem armedAfterList_front_select : ∀ {a : Bool} {l : List Instruction}, (∀ x ∈ l, x.Front) →
    Instruction.select ∈ l → armedAfterList a l = true
  | _, [], _, h => by cases h
  | a, x :: l, hl, hs => by
    rw [armedAfterList_cons]
    rcases List.mem_cons.mp hs with e | hs
    · subst e
      exact armedAfterList_mono (fun _ => rfl) l (armedAfterList_front_true (fun y hy => hl y (by simp [hy])))
    · exact armedAfterList_front_select (fun y hy => hl y (by simp [hy])) hs
where
  armedAfterList_front_true : ∀ {l : List Instruction}, (∀ x ∈ l, x.Front) → armedAfterList true l = true
    | [], _ => rfl
    | x :: l, hl => by
      rw [armedAfterList_cons]
      have hx := hl x List.mem_cons_self
      have rest := armedAfterList_front_true (l := l) (fun y hy => hl y (by simp [hy]))
      revert hx rest
      cases x <;> simp [Instruction.Front, armedAfter]

/-- A quiet operation is not a correction. -/
theorem Instruction.Front.ne_adjust {i : Instruction} (h : i.Front) : i ≠ .adjust := by
  rintro rfl
  exact h

/-- The corrections of the thickness list with runs follow selections up to
cuts. -/
theorem thicknessListC_upToCuts (S : List Instruction)
    (absorbs : ∀ i ∈ S, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f)
    {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀) (b₀ c₀ : Space N₁)
    (L₀ : Space N₁ ≃L[ℝ] Space N₁) (Y : Endpoint source) (e l a : ℕ) (z : Fin Y.n) (b : Space a)
    (u : Space 1) {r₁ r₂ r₃ : List Instruction} (h₁ : ∀ x ∈ r₁, x.Front) (h₂ : ∀ x ∈ r₂, x.Front)
    (h₃ : ∀ x ∈ r₃, x.Front) (sel : Instruction.select ∈ r₂) :
    SelectsBeforeCorrectionsUpToCuts (thicknessListC S f b₀ c₀ L₀ Y e l a z b u r₁ r₂ r₃) := by
  apply ArmedCorrections.upToCuts
  have noAdjPre : ∀ i ∈ S ++ r₁ ++ [Instruction.absorb f,.affine b₀ c₀ L₀] ++
      ([.absorb ((PacketFormula.base (Fin.last Y.d) :
        PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z e l (e-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[e-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))), i ≠ .adjust := by
    intro i hi
    simp only [List.mem_append] at hi
    rcases hi with ((hS | hr) | hA) | hC
    · obtain ⟨_,_,_,_,_,rfl⟩ := absorbs i hS
      exact fun h => by cases h
    · exact (h₁ i hr).ne_adjust
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl <;> exact fun h => by cases h
    · simp only [Replacement.regular, Replacement.withFresh, List.mem_cons,
        List.mem_nil_iff, or_false] at hC
      rcases hC with rfl | rfl | rfl | rfl | rfl | rfl <;> exact fun h => by cases h
  unfold thicknessListC
  rw [ArmedCorrections.append]
  refine ⟨ArmedCorrections.of_no_adjust noAdjPre, ?_⟩
  rw [ArmedCorrections.append, ArmedCorrections.append]
  refine ⟨⟨ArmedCorrections.of_no_adjust fun i hi => (h₂ i hi).ne_adjust, ?_⟩,
    ArmedCorrections.of_no_adjust fun i hi => (h₃ i hi).ne_adjust⟩
  exact ⟨fun _ => armedAfterList_front_select h₂ sel, trivial⟩

/-- A passive replay with quiet selections and cuts of stores of shifted
ordinary inputs followed by any list stores the inputs shifted by the passive
block in front. -/
theorem Retention.CutTrace.front_stores {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} (pass : p.Passive) (S : List Instruction)
    (absorbs : ∀ i ∈ S, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f) {o : ℕ}
    (stores : ∀ t < S.length, ∃ i, S[t]? = some i ∧ i.StoresInput (o + t))
    {rest js : List Instruction} (trace : p.CutTrace r (S ++ rest) js) :
    ∀ t < S.length, ∃ j, js[t]? = some j ∧ j.StoresInput ((D.n - E.n) + o + t) := by
  have closedS : ∀ i ∈ S, ¬ i.Opens := by
    intro i hi
    obtain ⟨_,_,_,_,_,rfl⟩ := absorbs i hi
    exact id
  obtain ⟨E₁,D₁,q,js₁,js₂,rfl,trS,_⟩ := trace.split_closed S closedS
  have noRestrict : ∀ s l : ℕ, S[s]? ≠ some (Instruction.restrict l) := by
    intro s l h
    obtain ⟨_,_,_,_,_,e⟩ := absorbs _ (List.mem_of_getElem? h)
    cases e
  have front := trS.front_stores pass noRestrict stores
  intro t ht
  obtain ⟨j,hj,st⟩ := front t ht
  refine ⟨j,?_,st⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
  exact hj

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The block of a retested start between its stage at the original chart and
its stage at the chart of the thickness list, read off a passive replay of the
list with quiet selections and cuts, is a thickness list with runs of quiet
operations after stores of the shifted ordinary inputs. -/
theorem Segment.block_thickness_listC {X W W' : Endpoint source} (Q : Segment X W W')
    {cs : List (Change X.m X.k)}
    {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀) (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁)
    {Y : Endpoint source} {e l a : ℕ} {z : Fin Y.n} (b : Space a) (u : Space 1)
    (dimY : Y.n = a+1) (lastz : z.val+1 = Y.n) (dY : Y.d = X.d + X.n + 1)
    (list : cs.flatMap Change.instructions = thicknessList X.ordinaryStores f b₀ c₀ L₀ Y e l a z b u)
    {E₁ D₁ : Endpoint source} {g : Retention E₁ D₁} (pass : Q.retention.Passive)
    (trace : Q.retention.CutTrace g (cs.flatMap Change.instructions) (Q.changes.flatMap Change.instructions)) :
    ∃ (S : List Instruction) (d₁ N₂ M₁ K₁ N₃ : ℕ) (f' : PacketFormula d₁ N₂ M₁ K₁) (b₁ c₁ : Space N₃)
      (L₁ : Space N₃ ≃L[ℝ] Space N₃) (V : Endpoint source) (a' : ℕ) (z' : Fin V.n) (b' : Space a')
      (r₁ r₂ r₃ : List Instruction),
      V.n = a'+1 ∧ z'.val+1 = V.n ∧ V.d = W.d + S.length + 1 ∧ S.length = X.n ∧
      (∀ i ∈ S, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f) ∧
      (∀ t < S.length, ∃ i, S[t]? = some i ∧ i.StoresInput ((W.n - X.n) + 0 + t)) ∧
      (∀ x ∈ r₁, x.Front) ∧ (∀ x ∈ r₂, x.Front) ∧ (∀ x ∈ r₃, x.Front) ∧ Instruction.select ∈ r₂ ∧
      Q.changes.flatMap Change.instructions = thicknessListC S f' b₁ c₁ L₁ V e l a' z' b' u r₁ r₂ r₃ := by
  have lenS : X.ordinaryStores.length = X.n := by simp [Endpoint.ordinaryStores]
  rw [list, ← thicknessListC_nil] at trace
  obtain ⟨X₂,V,W₂,S',f',c',L',a',z',b',r₁,r₂,r₃,hV,hz,hVd,_,_,hlen,habs,hr₁,hr₂,hr₃,hsel,hjs,_⟩ :=
    trace.stored_thickness_listC pass X.ordinaryStores X.ordinaryStores_absorbs f b₀ c₀ L₀ b u dimY lastz
      (by rw [dY,lenS]) (by simp [Instruction.Front]) (by simp [Instruction.Front]) (by simp) (by simp)
  have traceS := trace
  rw [thicknessListC_stores_split] at traceS
  have front := traceS.front_stores pass X.ordinaryStores X.ordinaryStores_absorbs X.ordinaryStores_stores
  have stores : ∀ t < S'.length, ∃ i, S'[t]? = some i ∧ i.StoresInput ((W.n - X.n) + 0 + t) := by
    intro t ht
    obtain ⟨j,hj,st⟩ := front t (by omega)
    refine ⟨j,?_,st⟩
    rw [hjs, thicknessListC_stores_split, List.getElem?_append_left ht] at hj
    exact hj
  exact ⟨S',_,_,_,_,_,f',X₂.b,c',L',V,a',z',b',r₁,r₂,r₃,hV,hz,by rw [hVd,hlen],hlen.trans lenS,habs,
    stores,hr₁,hr₂,hr₃,hsel,hjs⟩

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every regular width with a moderate unit of an admitted chart is read
exactly on the chart which replays the block of the thickness list with runs
of quiet operations. -/
theorem Segment.replayed_block_widthC (calculus : Packages.FormulaPacketClosure source)
    {X W W' J K : Endpoint source} (G : Segment X J K) (passG : G.retention.Passive) (dim : J.n = K.n)
    (keep : ∀ a < J.n-X.n, ∀ sh ∈ G.shape, sh.keeps (.ordinary a) (.ordinary a))
    (kept : J.AnchorsKept K G.earlier) (hXW : X.n ≤ W.n)
    (p : Retention W J) (pass : p.Passive) (out : Retention W' K) {js : List Instruction}
    (trace : p.Trace out (W'.instructions.drop W.path.length) js)
    (S : List Instruction) {d₁ N₂ M₁ K₁ N₃ : ℕ} (f' : PacketFormula d₁ N₂ M₁ K₁) (b₁ c₁ : Space N₃)
    (L₁ : Space N₃ ≃L[ℝ] Space N₃) {V : Endpoint source} {e l a' : ℕ} {z' : Fin V.n} (b' : Space a')
    (u : Space 1) (hV : V.n = a'+1) (hz : z'.val+1 = V.n) (hVd : V.d = W.d + S.length + 1)
    (hlen : S.length = X.n) (habs : ∀ i ∈ S, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f)
    (stores : ∀ t < S.length, ∃ i, S[t]? = some i ∧ i.StoresInput ((W.n - X.n) + 0 + t))
    {r₁ r₂ r₃ : List Instruction} (h₁ : ∀ x ∈ r₁, x.Front) (h₂ : ∀ x ∈ r₂, x.Front)
    (h₃ : ∀ x ∈ r₃, x.Front) (sel : Instruction.select ∈ r₂)
    (list : W'.instructions.drop W.path.length = thicknessListC S f' b₁ c₁ L₁ V e l a' z' b' u r₁ r₂ r₃)
    (w : StageWidth J) (reg : w.Regular J) (paid : w.moderateUnit J) :
    ∃ v : StageWidth K, HEq v.exponent w.exponent ∧ v.Regular K ∧ v.moderateUnit K ∧
      Set.EqOn (v.current K) (w.current J ∘ G.atStart) K.field.core.realDomain := by
  have instrK : K.instructions = J.instructions ++ js := trace.instructions.1
  have traceP := trace.toCut
  rw [list] at traceP
  obtain ⟨X₂,V₂,W₂,S',f'',c'',L'',a'',z'',b'',r₁',r₂',r₃',hV₂,hz₂,_,_,hVX,hlen',habs',hr₁',hr₂',hr₃',_,hjs,
    e₁,e₂,e₃,e₄,iS,iA,iC,iT⟩ :=
    traceP.stored_thickness_listC pass S habs f' b₁ c₁ L₁ b' u hV hz hVd h₁ h₂ h₃ sel
  have traceS := traceP
  rw [thicknessListC_stores_split] at traceS
  have stores' := traceS.front_stores pass S habs stores
  have hWJ : W.n ≤ J.n := by simpa using Fintype.card_le_of_embedding p.ordinary
  have hlenJ : J.instructions.length = J.path.length := by simp [Endpoint.instructions]
  rw [List.append_assoc] at iS
  refine G.replayed_thickness_width_of_tail calculus passG dim keep kept ?_
    (S' ++ r₁') ?_ e₁ e₂ e₃ e₄ iS f'' c'' L'' iA b'' u hV₂ hz₂ hVX iC _ iT ?_ w reg paid
  · intro t ht
    obtain ⟨i,hi,st⟩ := stores' t (by omega)
    refine ⟨i,?_,?_⟩
    · rw [instrK,List.getElem?_append_right (show J.instructions.length ≤ J.path.length + t by omega),
        hlenJ,Nat.add_sub_cancel_left]
      exact hi
    · have shift : (J.n - W.n) + ((W.n - X.n) + 0) + t = (J.n - X.n) + t := by omega
      rw [← shift]
      exact st
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨_,_,_,_,_,rfl⟩ := habs' i hi
      trivial
    · exact (hr₁' i hi).keepsInputs
  · intro i hi
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | rfl) | hi
    · exact (hr₂' i hi).keepsInputs
    · trivial
    · exact (hr₃' i hi).keepsInputs

#print axioms thicknessListC_stores_split
#print axioms adjust_mem_thicknessListC
#print axioms Instruction.Front.keepsInputs
#print axioms armedAfterList_front_select
#print axioms thicknessListC_upToCuts
#print axioms Retention.CutTrace.front_stores
#print axioms Segment.block_thickness_listC
#print axioms Segment.replayed_block_widthC

end Hilbert16.CleanRoom
