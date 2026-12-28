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
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.ReplayedOrdinaryStores
import Hilbert16.CleanRoom.Tools.ReplayedThicknessList
import Hilbert16.CleanRoom.Tools.ReplayedThicknessWidth
import Hilbert16.CleanRoom.Tools.StoredCenterSection
import Hilbert16.CleanRoom.UnchangedSteps
/-! # The stored inputs of a replayed thickness list

The list of the thickness stores the ordinary inputs at its front, then
normalizes the direction, forms the center sum, replaces the regular
coordinate and re-anchors. It holds no restriction. A passive replay of
it stores the shifted ordinary inputs at the same positions.
Source: `05-elimination.tex:84–98,254–269,636–673,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The tail of the thickness list holds no restriction. -/
theorem thickness_tail_no_restrict {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀) (b₀ c₀ : Space N₁)
    (L₀ : Space N₁ ≃L[ℝ] Space N₁) {Y : Endpoint source} {e l a : ℕ} (z : Fin Y.n) (b : Space a)
    (u : Space 1) (r : ℕ) :
    Instruction.restrict r ∉ [.select] ++ ([.absorb f,.affine b₀ c₀ L₀] ++
      (([.absorb ((PacketFormula.base (Fin.last Y.d) :
          PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z e l (e-1))] ++
        Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[e-1]
          (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) ++
      [.select,.select,.adjust])) := by
  simp [Replacement.regular,Replacement.withFresh]

/-- A passive replay of a list which stores ordinary inputs at its front
and holds no restriction stores the shifted inputs at the same
positions. -/
theorem Retention.Trace.literal_front_stores {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} (pass : p.Passive) (S tail : List Instruction)
    (absorbs : ∀ i ∈ S, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f)
    (noRestrict : ∀ l, Instruction.restrict l ∉ tail) {js : List Instruction}
    (trace : p.Trace r (S ++ tail) js) {o : ℕ}
    (stores : ∀ t < S.length, ∃ i, S[t]? = some i ∧ i.StoresInput (o + t)) :
    ∀ t < S.length, ∃ j, js[t]? = some j ∧ j.StoresInput ((D.n - E.n) + o + t) := by
  refine trace.front_stores pass ?_ ?_
  · intro s l h
    rcases List.mem_append.mp (List.mem_of_getElem? h) with hS | hT
    · obtain ⟨_,_,_,_,_,e⟩ := absorbs _ hS
      cases e
    · exact noRestrict l hT
  · intro t ht
    obtain ⟨i,hi,st⟩ := stores t ht
    exact ⟨i,by rw [List.getElem?_append_left ht]; exact hi,st⟩

/-- The stores of the ordinary inputs store each input at its position. -/
theorem Endpoint.ordinaryStores_stores (X : Endpoint source) :
    ∀ t < X.ordinaryStores.length, ∃ i, X.ordinaryStores[t]? = some i ∧ i.StoresInput (0 + t) := by
  intro t ht
  simp only [Endpoint.ordinaryStores,List.length_ofFn] at ht
  refine ⟨Instruction.absorb (PacketFormula.ordinary ⟨t,ht⟩ : PacketFormula (X.d+t+1) X.n X.m X.k),?_,
    ⟨t,ht⟩,by simp,rfl⟩
  simp [Endpoint.ordinaryStores,ht]

/-- The stores of the ordinary inputs are stores. -/
theorem Endpoint.ordinaryStores_absorbs (X : Endpoint source) :
    ∀ i ∈ X.ordinaryStores, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f := by
  intro i hi
  simp only [Endpoint.ordinaryStores,List.mem_ofFn] at hi
  obtain ⟨c,rfl⟩ := hi
  exact ⟨_,_,_,_,_,rfl⟩

/-- The number of names of a chart is the number of its stores. -/
theorem Endpoint.d_eq_stores (E : Endpoint source) :
    E.d = (E.instructions.map Instruction.scalarStores).sum := by
  rw [← E.scalarStores]
  simp [Position.scalarStores,Endpoint.instructions,List.map_map,Function.comp_def]

/-- A continuation adds the names it stores. -/
theorem Endpoint.d_of_instructions {X Y : Endpoint source} {L : List Instruction}
    (h : Y.instructions = X.instructions ++ L) : Y.d = X.d + (L.map Instruction.scalarStores).sum := by
  rw [Y.d_eq_stores,X.d_eq_stores,h,List.map_append,List.sum_append]

/-- The stores of the ordinary inputs add one name for each input. -/
theorem Endpoint.ordinaryStores_names (X : Endpoint source) :
    (X.ordinaryStores.map Instruction.scalarStores).sum = X.n := by
  simp [Endpoint.ordinaryStores,Instruction.scalarStores,List.map_ofFn,Function.comp_def,List.sum_ofFn]

/-- The list of the thickness after given stores: the normalized
direction, the center sum, the regular replacement and the re-anchoring. -/
def thicknessList (S : List Instruction) {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀)
    (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁) (Y : Endpoint source) (e l a : ℕ) (z : Fin Y.n)
    (b : Space a) (u : Space 1) : List Instruction :=
  S ++ [.select] ++ [.absorb f,.affine b₀ c₀ L₀] ++
    ([.absorb ((PacketFormula.base (Fin.last Y.d) :
        PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z e l (e-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[e-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) ++
    [.select,.select,.adjust]

/-- Every operation of the thickness list after stores keeps the room or
is the final adjustment. -/
theorem thicknessList_keepsRoom (S : List Instruction)
    (absorbs : ∀ i ∈ S, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f)
    {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀)
    (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁) (Y : Endpoint source) (e l a : ℕ) (z : Fin Y.n)
    (b : Space a) (u : Space 1) :
    ∀ i ∈ thicknessList S f b₀ c₀ L₀ Y e l a z b u, i.KeepsRoom ∨ i = .adjust := by
  have hS : ∀ i ∈ S, i.KeepsRoom ∨ i = .adjust := by
    intro i hi
    obtain ⟨_,_,_,_,_,rfl⟩ := absorbs i hi
    exact Or.inl trivial
  intro i hi
  by_cases hiS : i ∈ S
  · exact hS i hiS
  · simp [thicknessList,Replacement.regular,Replacement.withFresh,hiS] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Instruction.KeepsRoom]

/-- A list without corrections followed by two selections and a correction
has every correction directly after a selection. -/
theorem selects_append_tail (A : List Instruction) (noAdj : ∀ i ∈ A, i ≠ .adjust) :
    Instruction.SelectsBeforeCorrections (A ++ [.select,.select,.adjust]) := by
  intro j hj
  by_cases hlt : j < A.length
  · rw [List.getElem?_append_left hlt] at hj
    exact absurd rfl (noAdj _ (List.mem_of_getElem? hj))
  · rw [List.getElem?_append_right (show A.length ≤ j by omega)] at hj
    obtain ⟨d,hd⟩ : ∃ d, d = j - A.length := ⟨_,rfl⟩
    rw [← hd] at hj
    have h3 : d < 3 := by
      by_contra hc
      rw [List.getElem?_eq_none (show [Instruction.select,.select,.adjust].length ≤ d by simp; omega)] at hj
      cases hj
    interval_cases d
    · simp at hj
    · simp at hj
    · refine ⟨j - 1,by omega,?_⟩
      rw [List.getElem?_append_right (show A.length ≤ j - 1 by omega),show j - 1 - A.length = 1 by omega]
      rfl

/-- Every correction of the thickness list after stores follows a
selection. -/
theorem thicknessList_selects (S : List Instruction)
    (absorbs : ∀ i ∈ S, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f)
    {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀)
    (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁) (Y : Endpoint source) (e l a : ℕ) (z : Fin Y.n)
    (b : Space a) (u : Space 1) :
    Instruction.SelectsBeforeCorrections (thicknessList S f b₀ c₀ L₀ Y e l a z b u) := by
  have hS : ∀ i ∈ S, i ≠ .adjust := by
    intro i hi
    obtain ⟨_,_,_,_,_,rfl⟩ := absorbs i hi
    exact fun h => by cases h
  apply selects_append_tail
  intro i hi
  by_cases hiS : i ∈ S
  · exact hS i hiS
  · simp [Replacement.regular,Replacement.withFresh,hiS] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The thickness list is its stores followed by a tail without
restrictions. -/
theorem thicknessList_split (S : List Instruction) {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀)
    (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁) (Y : Endpoint source) (e l a : ℕ) (z : Fin Y.n)
    (b : Space a) (u : Space 1) :
    ∃ tail, thicknessList S f b₀ c₀ L₀ Y e l a z b u = S ++ tail ∧ ∀ r, Instruction.restrict r ∉ tail := by
  refine ⟨_,?_,thickness_tail_no_restrict (e := e) (l := l) f b₀ c₀ L₀ z b u⟩
  simp only [thicknessList,List.append_assoc]

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A passive replay of the thickness list after stores of the ordinary
inputs is the thickness list after stores of the shifted inputs. -/
theorem Retention.Trace.thickness_list_stores {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} (pass : p.Passive) (S : List Instruction)
    (absorbs : ∀ i ∈ S, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f) {o : ℕ}
    (stores : ∀ t < S.length, ∃ i, S[t]? = some i ∧ i.StoresInput (o + t))
    {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀) (b₀ c₀ : Space N₁)
    (L₀ : Space N₁ ≃L[ℝ] Space N₁) {Y : Endpoint source} {e l a : ℕ} {z : Fin Y.n} (b : Space a) (u : Space 1)
    (dimY : Y.n = a+1) (lastz : z.val+1 = Y.n) (dY : Y.d = E.d + S.length + 1) {js : List Instruction}
    (trace : p.Trace r (thicknessList S f b₀ c₀ L₀ Y e l a z b u) js) :
    ∃ (X₂ V W₂ : Endpoint source) (S' : List Instruction) (f' : X₂.Expression) (c' : Space X₂.n)
      (L' : Space X₂.n ≃L[ℝ] Space X₂.n) (a' : ℕ) (z' : Fin V.n) (b' : Space a'),
      V.n = a'+1 ∧ z'.val+1 = V.n ∧ V.d = D.d + S.length + 1 ∧ X₂.n = D.n ∧ V.n = X₂.n ∧
      S'.length = S.length ∧ (∀ i ∈ S', ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f) ∧
      (∀ t < S'.length, ∃ i, S'[t]? = some i ∧ i.StoresInput ((D.n - E.n) + o + t)) ∧
      js = thicknessList S' f' X₂.b c' L' V e l a' z' b' u ∧
      ∃ (_ : D.Earlier X₂) (_ : X₂.Earlier V) (_ : V.Earlier W₂) (_ : W₂.Earlier D'),
        X₂.instructions = D.instructions ++ S' ++ [.select] ∧
        V.instructions = X₂.instructions ++ [.absorb f',.affine X₂.b c' L'] ∧
        W₂.instructions = V.instructions ++
          [.absorb ((PacketFormula.base (Fin.last V.d) :
            PacketFormula (V.d+1) V.n V.m V.k).centerSum z' e l (e-1))] ++
          Replacement.regular b' u 0 ((PacketFormula.deriv (Fin.last a'))^[e-1]
            (.base (Fin.last V.d).castSucc : PacketFormula (V.d+2) (a'+1) V.m V.k)) ∧
        D'.instructions = W₂.instructions ++ [.select,.select,.adjust] := by
  obtain ⟨X₂,V,W₂,S',f',c',L',a',z',b',hV,hz,hVd,hX₂,hVX,hlen,habs,hjs,rest⟩ :=
    Retention.Trace.stored_thickness_list pass S absorbs f b₀ c₀ L₀ b u dimY lastz dY trace
  obtain ⟨tail,split,clean⟩ := thicknessList_split S f b₀ c₀ L₀ Y e l a z b u
  rw [split] at trace
  have front := trace.literal_front_stores pass S tail absorbs clean stores
  refine ⟨X₂,V,W₂,S',f',c',L',a',z',b',hV,hz,hVd,hX₂,hVX,hlen,habs,fun t ht => ?_,hjs,rest⟩
  obtain ⟨j,hj,st⟩ := front t (hlen ▸ ht)
  refine ⟨j,?_,st⟩
  rw [hjs] at hj
  simp only [thicknessList,List.append_assoc] at hj
  rwa [List.getElem?_append_left ht] at hj

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The block of a retested start between its stage at the original chart
and its stage at the chart of the thickness list is a thickness list after
stores of the shifted ordinary inputs. -/
theorem Segment.block_thickness_list {X W W' : Endpoint source} (Q : Segment X W W') {cs : List (Change X.m X.k)}
    {d₀ N₀ M₀ K₀ N₁ : ℕ} (f : PacketFormula d₀ N₀ M₀ K₀) (b₀ c₀ : Space N₁) (L₀ : Space N₁ ≃L[ℝ] Space N₁)
    {Y : Endpoint source} {e l a : ℕ} {z : Fin Y.n} (b : Space a) (u : Space 1)
    (dimY : Y.n = a+1) (lastz : z.val+1 = Y.n) (dY : Y.d = X.d + X.n + 1)
    (list : cs.flatMap Change.instructions = thicknessList X.ordinaryStores f b₀ c₀ L₀ Y e l a z b u)
    (traceW : (W = X ∧ Q.changes.flatMap Change.instructions = cs.flatMap Change.instructions) ∨
      ∃ (E₀ E₁ D₁ : Endpoint source) (q₁ : Retention E₀ W) (q₂ : Retention E₁ D₁), E₀ = X ∧ q₁.Passive ∧
        q₁.Trace q₂ (cs.flatMap Change.instructions) (Q.changes.flatMap Change.instructions)) :
    ∃ (S : List Instruction) (d₁ N₂ M₁ K₁ N₃ : ℕ) (f' : PacketFormula d₁ N₂ M₁ K₁) (b₁ c₁ : Space N₃)
      (L₁ : Space N₃ ≃L[ℝ] Space N₃) (V : Endpoint source) (a' : ℕ) (z' : Fin V.n) (b' : Space a'),
      V.n = a'+1 ∧ z'.val+1 = V.n ∧ V.d = W.d + S.length + 1 ∧ S.length = X.n ∧
      (∀ i ∈ S, ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f) ∧
      (∀ t < S.length, ∃ i, S[t]? = some i ∧ i.StoresInput ((W.n - X.n) + 0 + t)) ∧
      Q.changes.flatMap Change.instructions = thicknessList S f' b₁ c₁ L₁ V e l a' z' b' u := by
  have lenS : X.ordinaryStores.length = X.n := by simp [Endpoint.ordinaryStores]
  rcases traceW with ⟨hW,eq⟩ | ⟨E₀,E₁,D₁,q₁,q₂,hE,pass,trace⟩
  · subst W
    refine ⟨X.ordinaryStores,_,_,_,_,_,f,b₀,c₀,L₀,Y,a,z,b,dimY,lastz,by rw [dY,lenS],lenS,
      X.ordinaryStores_absorbs,fun t ht => ?_,eq.trans list⟩
    simpa using X.ordinaryStores_stores t ht
  · subst E₀
    rw [list] at trace
    obtain ⟨X₂,V,W₂,S',f',c',L',a',z',b',hV,hz,hVd,_,_,hlen,habs,stores,hjs,_⟩ :=
      trace.thickness_list_stores pass X.ordinaryStores X.ordinaryStores_absorbs X.ordinaryStores_stores
        f b₀ c₀ L₀ b u dimY lastz (by rw [dY,lenS])
    exact ⟨S',_,_,_,_,_,f',X₂.b,c',L',V,a',z',b',hV,hz,by rw [hVd,hlen],hlen.trans lenS,habs,stores,hjs⟩

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every regular width with a moderate unit of an admitted chart is read
exactly on the chart which replays the block of the thickness list. -/
theorem Segment.replayed_block_width (calculus : Packages.FormulaPacketClosure source)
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
    (list : W'.instructions.drop W.path.length = thicknessList S f' b₁ c₁ L₁ V e l a' z' b' u)
    (w : StageWidth J) (reg : w.Regular J) (paid : w.moderateUnit J) :
    ∃ v : StageWidth K, HEq v.exponent w.exponent ∧ v.Regular K ∧ v.moderateUnit K ∧
      Set.EqOn (v.current K) (w.current J ∘ G.atStart) K.field.core.realDomain := by
  have instrK : K.instructions = J.instructions ++ js := trace.instructions.1
  rw [list] at trace
  obtain ⟨X₂,V₂,W₂,S',f'',c'',L'',a'',z'',b'',hV₂,hz₂,_,_,hVX,hlen',habs',stores',hjs,h₁,h₂,h₃,h₄,iS,iA,iC,iT⟩ :=
    trace.thickness_list_stores pass S habs stores f' b₁ c₁ L₁ b' u hV hz hVd
  have hWJ : W.n ≤ J.n := by simpa using Fintype.card_le_of_embedding p.ordinary
  have hlenJ : J.instructions.length = J.path.length := by simp [Endpoint.instructions]
  rw [List.append_assoc] at iS
  refine G.replayed_thickness_width calculus passG dim keep kept ?_ (S' ++ [.select]) ?_ h₁ h₂ h₃ h₄ iS f'' c'' L''
    iA b'' u hV₂ hz₂ hVX iC iT w reg paid
  · intro t ht
    obtain ⟨i,hi,st⟩ := stores' t (by omega)
    refine ⟨i,?_,?_⟩
    · rw [instrK,hjs,List.getElem?_append_right (show J.instructions.length ≤ J.path.length + t by omega),
        hlenJ,Nat.add_sub_cancel_left]
      simp only [thicknessList,List.append_assoc]
      rw [List.getElem?_append_left (show t < S'.length by omega)]
      exact hi
    · have shift : (J.n - W.n) + ((W.n - X.n) + 0) + t = (J.n - X.n) + t := by omega
      rw [← shift]
      exact st
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨_,_,_,_,_,rfl⟩ := habs' i hi
      trivial
    · rw [List.mem_singleton.mp hi]
      trivial

#print axioms Segment.block_thickness_list
#print axioms Segment.replayed_block_width
#print axioms Endpoint.d_eq_stores
#print axioms Endpoint.d_of_instructions
#print axioms Endpoint.ordinaryStores_names
#print axioms thicknessList_split
#print axioms thicknessList_keepsRoom
#print axioms selects_append_tail
#print axioms thicknessList_selects
#print axioms Retention.Trace.thickness_list_stores
#print axioms thickness_tail_no_restrict
#print axioms Retention.Trace.literal_front_stores
#print axioms Endpoint.ordinaryStores_stores
#print axioms Endpoint.ordinaryStores_absorbs

end Hilbert16.CleanRoom
