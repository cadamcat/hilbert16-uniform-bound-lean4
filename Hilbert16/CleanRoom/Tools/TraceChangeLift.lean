import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedSwap
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionSingleChanges
import Hilbert16.CleanRoom.Tools.RetestGroupedLength
import Hilbert16.CleanRoom.Tools.RetestLiteralFactors
import Hilbert16.CleanRoom.Transport
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The changes of a replayed continuation

A continuation replayed operation by operation consists of the same
structural changes on the replaying chart. A regular replacement stores
its operand and its equation at the next new names of the replaying
chart; the equation and the solve read those names through the running
comparison, so the replaying chart may carry more names than the
original one. Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem shifted_base {e n : ℕ} (σ : Fin n ↪ Fin (e+n))
    (x : Space n) (y : Space (e+n)) (shift : ∀ i, (σ i).val = e+i.val)
    (base : ∀ i, y (σ i) = x i) (extra : ∀ i, i ∉ range σ → y i = 0) :
    y = Fin.append (0 : Space e) x := by
  funext j
  induction j using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    apply extra
    rintro ⟨l,hl⟩
    have eq := congrArg Fin.val hl
    simp only [Fin.val_castAdd,shift] at eq
    omega
  | right i =>
    rw [Fin.append_right]
    have eq : σ i = Fin.natAdd e i := Fin.ext (shift i)
    rw [← eq,base]

private theorem append_one_assoc {e n : ℕ} (a : Space e) (b : Space n) (c : Space 1) :
    Fin.append (Fin.append a b) c = Fin.append a (Fin.append b c) := by
  simpa only [Fin.cast_refl,Function.comp_id] using Fin.append_assoc a b c

private theorem absorb_retype {d n m k d' n' m' k' : ℕ}
    (f : PacketFormula d n m k) (hd : d = d') (hn : n = n') (hm : m = m') (hk : k = k') :
    ∃ f' : PacketFormula d' n' m' k', Instruction.absorb f = Instruction.absorb f' := by
  subst d' n' m' k'
  exact ⟨f,rfl⟩

private def Instruction.baseReceipt (i : Instruction) (n : ℕ) (b : Space n) : Prop :=
  match i with
  | .solve c r _ => HEq b (Fin.append c r)
  | _ => True

private theorem Move.baseReceipt {n l : ℕ} {b : Space n} {c : Space l} (M : Move b c) :
    M.instruction.baseReceipt n b := by
  cases M <;> trivial

private theorem ActualStep.baseReceipt {U V : Endpoint source} {i : Instruction} (h : ActualStep U V i) :
    i.baseReceipt U.n U.b := by
  cases h
  case move => exact Move.baseReceipt _
  all_goals trivial

namespace Retention

variable {E D E' D' : Endpoint source}

/-- The name with index `a` of the original chart sits at index `v`. -/
def NameAt (p : Retention E D) (a v : ℕ) : Prop :=
  ∀ x : Fin (E.d+1), x.val = a → (p.slot x).val = v

theorem StepRecord.nameAt {p : Retention E D} {q : Retention E' D'} {i j : Instruction}
    (record : p.StepRecord q i j) {a v : ℕ} (ha : a ≤ E.d) (h : p.NameAt a v) : q.NameAt a v := by
  intro y hy
  obtain ⟨y',hy',hs⟩ := record.2.2.2.2.1 ⟨a,by omega⟩
  have same : y = y' := Fin.ext (by rw [hy,hy'])
  subst same
  exact hs.trans (h _ rfl)

theorem StepRecord.nameAt_new {p : Retention E D} {q : Retention E' D'} {i j : Instruction}
    (record : p.StepRecord q i j) : q.NameAt (E.d+1) (D.d+1) := by
  intro y hy
  rw [record.2.2.2.2.2.1 y (by omega),hy]
  omega

namespace Trace

theorem cons_inv_TraceChangeLift {p : Retention E D} {r : Retention E' D'} {i : Instruction} {is js : List Instruction}
    (tr : p.Trace r (i :: is) js) (hi : ∀ l, i ≠ .restrict l) :
    ∃ (E₁ D₁ : Endpoint source) (q : Retention E₁ D₁) (j : Instruction) (js' : List Instruction),
      js = j :: js' ∧ ActualStep E E₁ i ∧ p.Passive ∧ p.StepRecord q i j ∧ q.Trace r is js' := by
  cases tr with
  | cons actual passive record rest => exact ⟨_,_,_,_,_,rfl,actual,passive,record,rest⟩
  | selected => exact (hi _ rfl).elim

theorem single_inv {p : Retention E D} {r : Retention E' D'} {i : Instruction} {js : List Instruction}
    (tr : p.Trace r [i] js) (hi : ∀ l, i ≠ .restrict l) :
    ∃ j : Instruction, js = [j] ∧ ActualStep E E' i ∧ p.Passive ∧ p.StepRecord r i j := by
  cases tr with
  | cons actual passive record rest =>
    cases rest
    exact ⟨_,rfl,actual,passive,record⟩
  | selected => exact (hi _ rfl).elim

/-- The size of the added passive block is constant. -/
theorem size {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : p.Trace r is js) : D'.n - E'.n = D.n - E.n := by
  induction h with
  | nil => rfl
  | cons _ _ record _ ih => exact ih.trans record.2.2.1.2.2.2.symm
  | selected _ _ same _ _ _ _ ih => exact ih.trans same.2.2.2.symm

/-- The embedding of the nodes is constant. -/
theorem node {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : p.Trace r is js) : HEq p.node r.node := by
  induction h with
  | nil => exact HEq.rfl
  | cons _ _ record _ ih => exact record.2.2.1.1.trans ih
  | selected _ _ same _ _ _ _ ih => exact same.1.trans ih

/-- The literal factors of the replayed operations are the zero
extensions of the original ones. -/
theorem literals {p : Retention E D} {r : Retention E' D'} {is js : List Instruction}
    (h : p.Trace r is js) {a b : ℕ} (old : E.m = a) (new : D.m = b) (e : Fin a ↪o Fin b)
    (hnode : HEq p.node e) :
    js.flatMap (Instruction.literalExponents b) =
      (is.flatMap (Instruction.literalExponents a)).map (Hilbert16.FlagSequences.extendScaleCoefficient e) := by
  induction h with
  | nil => rfl
  | cons actual _ record _ ih =>
    simp only [List.flatMap_cons,List.map_append]
    rw [record.1.literals_cast old new e hnode,
      ih (actual.counts.1.trans old) (record.2.1.counts.1.trans new) (record.2.2.1.1.symm.trans hnode)]
  | selected actual _ same _ _ _ _ ih =>
    simp only [List.flatMap_cons]
    rw [ih old (actual.counts.1.trans new) (same.1.symm.trans hnode)]
    rfl

end Trace

/-- The replayed interchange has the same two final coordinates and
fixes the first passive block; no names are read. -/
theorem step_regular_affine_named {U V : Endpoint source} (p : Retention U V) (pass : p.Passive)
    {e : ℕ} (size : V.n - U.n = e) {n : ℕ} (b : Space n) (z w : Space 1) {j : Instruction}
    (step : p.step (.affine (Fin.append (Fin.append b z) w)
        (Fin.append (Fin.append b w) z) (Replacement.swap n)) j) :
    let b' := Fin.append (0 : Space e) b
    j = .affine (Fin.append (Fin.append b' z) w)
      (Fin.append (Fin.append b' w) z) (Replacement.swap (e+n)) := by
  have le : U.n ≤ V.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  rcases step with ⟨_,bad,_⟩ | ⟨c,L,c',L',old,new,ret⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hn,hb,hc,hL⟩ := Instruction.affine.inj old
  rcases U with ⟨TU,MU,KU,NU,dU,GU,bU,YU,BU,HU⟩
  rcases V with ⟨TV,MV,KV,NV,dV,GV,bV,YV,BV,HV⟩
  change n+2 = NU at hn
  change NU ≤ NV at le
  change NV-NU = e at size
  have hN : NV = (e+n)+2 := by omega
  subst NU
  subst NV
  have eq : Fin.append (Fin.append b z) w = bU := eq_of_heq hb
  have shift : ∀ i, (p.ordinary i).val = e+i.val := by
    intro i
    simpa only [size] using pass.1 i
  have base : bV = Fin.append (Fin.append (Fin.append (0 : Space e) b) z) w := by
    have read : bV = Fin.append (0 : Space e) bU :=
      shifted_base p.ordinary bU bV shift p.base pass.2
    rw [read,← eq,← append_one_assoc (0 : Space e) (Fin.append b z) w,
      ← append_one_assoc (0 : Space e) b z]
  have ceq : Fin.append (Fin.append b w) z = c := eq_of_heq hc
  have Leq : Replacement.swap n = L := eq_of_heq hL
  let oldBase : Space (n+1+1) := Fin.append (m := n+1) (n := 1) (Fin.append b z) w
  let oldTarget : Space (n+1+1) := Fin.append (m := n+1) (n := 1) (Fin.append b w) z
  let newBase : Space (e+n+1+1) :=
    Fin.append (m := e+n+1) (n := 1)
      (Fin.append (m := e+n) (n := 1) (Fin.append (0 : Space e) b) z) w
  have eq₀ : oldBase = bU := eq
  have eq₁ : oldTarget = c := ceq
  have eq₂ : newBase = bV := base.symm
  have ret' : RetainedAffine p.ordinary oldBase oldTarget
      (Replacement.swap n) newBase c' L' := by
    change RetainedAffine p.ordinary bU c L bV c' L' at ret
    simpa only [eq₀,eq₁,Leq,eq₂] using ret
  obtain ⟨hc',hL'⟩ := RetainedAffine.exchange
    (b' := Fin.append (0 : Space e) b) shift (by omega) ret'
  change j = .affine bV c' L' at new
  rw [base,hc',hL'] at new
  exact new

/-- The replayed regular equation compares the fresh coordinate with
the position of the replayed operand. -/
theorem step_regular_equation_named {U V : Endpoint source} (p : Retention U V) (pass : p.Passive)
    {e M K d' : ℕ} (size : V.n - U.n = e) (hm : V.m = M) (hk : V.k = K) (hd' : V.d = d')
    {d n m k : ℕ} (name : p.NameAt d d') {j : Instruction}
    (step : p.step (.absorb (Replacement.regularEquation d n m k)) j) :
    j = .absorb (Replacement.regularEquation d' (e+n) M K) := by
  have le : U.n ≤ V.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  rcases step with ⟨f,old,new⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hd,hn,hM,hK,hf⟩ := Instruction.absorb.inj old
  rcases U with ⟨TU,MU,KU,NU,dU,GU,bU,YU,BU,HU⟩
  rcases V with ⟨TV,MV,KV,NV,dV,GV,bV,YV,BV,HV⟩
  change d+1 = dU+1 at hd
  change n+2 = NU at hn
  change m = MU at hM
  change k = KU at hK
  change MV = M at hm
  change KV = K at hk
  change NU ≤ NV at le
  change NV-NU = e at size
  change dV = d' at hd'
  have ord : NV = (e+n)+2 := by omega
  have count : dU = d := by omega
  subst NU MU KU MV KV NV dU dV
  have feq := eq_of_heq hf
  subst f
  have slot : p.slot (Fin.last d) = Fin.last d' := Fin.ext (by rw [Fin.val_last]; exact name _ (Fin.val_last d))
  have fresh : p.ordinary (Replacement.fresh n) = Replacement.fresh (e+n) := by
    apply Fin.ext
    rw [pass.1]
    simp only [Replacement.fresh,Fin.val_castSucc,Fin.val_last]
    omega
  rw [new]
  simp [Retention.raise,Replacement.regularEquation,PacketFormula.diff,PacketFormula.map,slot,fresh]

/-- The replayed last-coordinate solve selects the position of the
replayed equation, with the origin of the passive block prepended. -/
theorem step_last_solve_named {U U' V V' : Endpoint source} (p : Retention U V) (pass : p.Passive)
    {e d' : ℕ} (size : V.n - U.n = e) (hd' : V.d = d'+1) {d n : ℕ} (name : p.NameAt (d+1) (d'+1))
    (b : Space n) (z : Space 1) {j : Instruction}
    (step : p.step (.solve b z (fun _ => Fin.last (d+1))) j)
    (actual : ActualStep U U' (.solve b z (fun _ => Fin.last (d+1)))) (actual' : ActualStep V V' j) :
    j = .solve (Fin.append (0 : Space e) b) z (fun _ => Fin.last (d'+1)) := by
  have oldBase := actual.baseReceipt
  have newBase := actual'.baseReceipt
  have le : U.n ≤ V.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  rcases step with ⟨_,bad,_⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨l,l',q,c,c',r,idx,hu,hv,old,new,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hl,hq,hd,hc,hr,hi⟩ := Instruction.solve.inj old
  subst l q
  have re := eq_of_heq hr
  subst r
  have ce := eq_of_heq hc
  subst c
  rw [new] at newBase
  rcases U with ⟨TU,MU,KU,NU,dU,GU,bU,YU,BU,HU⟩
  rcases V with ⟨TV,MV,KV,NV,dV,GV,bV,YV,BV,HV⟩
  change NU = n+1 at hu
  change NV = l'+1 at hv
  change NV-NU = e at size
  change NU ≤ NV at le
  change dV = d'+1 at hd'
  have lEq : l' = e+n := by omega
  change d+1 = dU at hd
  subst l' NU NV dU dV
  have idxeq := eq_of_heq hi
  subst idx
  change HEq bU (Fin.append b z) at oldBase
  change HEq bV (Fin.append c' z) at newBase
  have shift : ∀ i, (p.ordinary i).val = e+i.val := by
    intro i
    simpa only [size] using pass.1 i
  have base : bV = Fin.append (0 : Space e) bU :=
    shifted_base p.ordinary bU bV shift p.base pass.2
  have oldEq : bU = Fin.append b z := eq_of_heq oldBase
  have newEq : bV = Fin.append c' z := eq_of_heq newBase
  have full : Fin.append c' z = Fin.append (Fin.append (0 : Space e) b) z := by
    rw [← newEq,base,oldEq,← append_one_assoc (0 : Space e) b z]
  have eq : c' = Fin.append (0 : Space e) b := by
    funext i
    have read := congrFun full (Fin.castAdd 1 i)
    simpa only [Fin.append_left] using read
  rw [new]
  change Instruction.solve c' z (p.slot ∘ (fun _ => Fin.last (d+1))) = _
  have slot : p.slot (Fin.last (d+1)) = Fin.last (d'+1) :=
    Fin.ext (by rw [Fin.val_last]; exact name _ (Fin.val_last (d+1)))
  rw [eq]
  simp only [Function.comp_def, slot]

end Retention

/-- The shape of a replayed structural change: a coordinate change keeps
its data on the retained inputs, after the passive block, and is the
identity on the added ones; a regular replacement keeps its regular data. -/
def Shape.Replayed {m₀ k₀ m₁ k₁ : ℕ} : Shape m₀ k₀ → Shape m₁ k₁ → Prop
  | .affine (n := n₀) b c L, .affine (n := n₁) b' c' L' =>
      ∃ σ : Fin n₀ ↪ Fin n₁, (∀ i, (σ i).val = (n₁ - n₀) + i.val) ∧ RetainedAffine σ b c L b' c' L'
  | .regular _ u v, .regular _ u' v' => u = u' ∧ v = v'
  | _, _ => False

/-- A structural change of a single operation which is neither a
coordinate change nor a section has no shape. -/
theorem Change.single_shape_none {M K : ℕ} (c : Change M K) (h : c.Structural) {i : Instruction}
    (one : c.instructions = [i]) (ha : ∀ (l : ℕ) (b c₀ : Space l) (L : Space l ≃L[ℝ] Space l), i ≠ .affine b c₀ L)
    (hr : ∀ l, i ≠ .restrict l) : c.shape = none := by
  cases c <;> simp [Change.Structural] at h <;> try contradiction
  all_goals simp [Change.instructions,Replacement.regular,Replacement.withFresh,Replacement.system] at one
  all_goals first
    | rfl
    | (subst one; exact (ha _ _ _ _ rfl).elim)
    | (subst one; exact (hr _ rfl).elim)

/-- A structural change of a single coordinate change has its shape. -/
theorem Change.single_affine_shape {M K : ℕ} (c : Change M K) (h : c.Structural)
    {l : ℕ} {b c₀ : Space l} {L : Space l ≃L[ℝ] Space l}
    (one : c.instructions = [.affine b c₀ L]) : c.shape = some (.affine b c₀ L) := by
  cases c <;> simp [Change.Structural] at h <;> try contradiction
  all_goals simp [Change.instructions,Replacement.regular,Replacement.withFresh,Replacement.system] at one
  obtain ⟨rfl,hb,hc,hL⟩ := one
  cases hb
  cases hc
  cases hL
  rfl

/-- The five replayed operations of a regular replacement form the
regular replacement of the replaying chart at its next new names. -/
theorem Change.replay_traced_regular {d n m' k' : ℕ} (b : Space n) (z w : Space 1)
    (f : PacketFormula d (n+1) m' k') {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} {js : List Instruction} (tr : p.Trace r (Replacement.regular b z w f) js) :
    ∃ c : Change D.m D.k, c.Structural ∧ c.Replayable ∧ c.instructions = js ∧ c.shape.isSome = true ∧
      (∃ (n' : ℕ) (b' : Space n'), c.shape = some (.regular b' z w)) ∧
      (∀ a < D.n - E.n, ∀ sh, c.shape = some sh → sh.keeps (.ordinary a) (.ordinary a)) ∧
      ∀ a, (∀ sh, (Change.regular b z w f : Change m' k').shape = some sh → sh.keeps (.ordinary a) (.ordinary a)) →
        ∀ sh, c.shape = some sh → sh.keeps (.ordinary (D.n - E.n + a)) (.ordinary (D.n - E.n + a)) := by
  unfold Replacement.regular Replacement.withFresh at tr
  obtain ⟨E₁,D₁,p₁,j₁,js₁,rfl,act₁,pass₀,rec₁,tr₁⟩ := tr.cons_inv_TraceChangeLift (fun _ h => by cases h)
  obtain ⟨E₂,D₂,p₂,j₂,js₂,rfl,act₂,pass₁,rec₂,tr₂⟩ := tr₁.cons_inv_TraceChangeLift (fun _ h => by cases h)
  obtain ⟨E₃,D₃,p₃,j₃,js₃,rfl,act₃,pass₂,rec₃,tr₃⟩ := tr₂.cons_inv_TraceChangeLift (fun _ h => by cases h)
  obtain ⟨E₄,D₄,p₄,j₄,js₄,rfl,act₄,pass₃,rec₄,tr₄⟩ := tr₃.cons_inv_TraceChangeLift (fun _ h => by cases h)
  obtain ⟨j₅,rfl,act₅,pass₄,rec₅⟩ := tr₄.single_inv (fun _ h => by cases h)
  -- the operand
  obtain ⟨f₀,old₁,new₁⟩ : ∃ f₀ : PacketFormula (E.d+1) E.n E.m E.k,
      Instruction.absorb f = .absorb f₀ ∧ j₁ = .absorb (p.raise f₀) := by
    rcases rec₁.1 with h | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ |
      ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
      ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩
    · exact h
    all_goals cases bad
  obtain ⟨hd,hn,_,_,_⟩ := Instruction.absorb.inj old₁
  have leN : E.n ≤ D.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  let e := D.n - E.n
  obtain ⟨f',read⟩ := absorb_retype (p.raise f₀) rfl (show D.n = (e+n)+1 by omega) rfl rfl
  -- counts along the five operations
  have dE₁ : E₁.d = E.d+1 := act₁.names_absorb rfl
  have dD₁ : D₁.d = D.d+1 := rec₁.2.1.names_absorb new₁
  have passive₂ : j₂ = .passive w := by
    rcases rec₂.1 with ⟨_,bad,_⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨q,r',old,new⟩ |
      ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
      ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
    exact new.trans old.symm
  have dE₂ : E₂.d = E₁.d := act₂.names_other (fun _ _ _ _ _ h => by cases h)
  have dD₂ : D₂.d = D₁.d := rec₂.2.1.names_other (fun _ _ _ _ _ h => by rw [passive₂] at h; cases h)
  have size₁ : D₁.n - E₁.n = e := rec₁.2.2.1.2.2.2.symm
  have size₂ : D₂.n - E₂.n = e := rec₂.2.2.1.2.2.2.symm.trans size₁
  have size₃ : D₃.n - E₃.n = e := rec₃.2.2.1.2.2.2.symm.trans size₂
  have size₄ : D₄.n - E₄.n = e := rec₄.2.2.1.2.2.2.symm.trans size₃
  have affine₃ := p₂.step_regular_affine_named rec₂.2.2.2.1 size₂ b z w rec₃.1
  have dE₃ : E₃.d = E₂.d := act₃.names_other (fun _ _ _ _ _ h => by cases h)
  have dD₃ : D₃.d = D₂.d := rec₃.2.1.names_other (fun _ _ _ _ _ h => by rw [affine₃] at h; cases h)
  have mD₃ : D₃.m = D.m :=
    rec₃.2.1.counts.1.trans (rec₂.2.1.counts.1.trans rec₁.2.1.counts.1)
  have kD₃ : D₃.k = D.k :=
    rec₃.2.1.counts.2.trans (rec₂.2.1.counts.2.trans rec₁.2.1.counts.2)
  -- the operand name
  have name₁ : p₁.NameAt (E.d+1) (D.d+1) := rec₁.nameAt_new
  have name₂ : p₂.NameAt (E.d+1) (D.d+1) := rec₂.nameAt (by omega) name₁
  have name₃ : p₃.NameAt (E.d+1) (D.d+1) := rec₃.nameAt (by omega) name₂
  have dEq : d = E.d+1 := hd
  subst dEq
  have equation₄ := p₃.step_regular_equation_named rec₃.2.2.2.1 size₃ mD₃ kD₃ (by omega) name₃ rec₄.1
  have dE₄ : E₄.d = E₃.d+1 := act₄.names_absorb rfl
  have dD₄ : D₄.d = D₃.d+1 := rec₄.2.1.names_absorb equation₄
  have name₄ : p₄.NameAt (E₃.d+1) (D₃.d+1) := rec₄.nameAt_new
  have name₄' : p₄.NameAt (E.d+1+1) (D.d+1+1) := by
    intro x hx
    rw [name₄ x (by omega)]
    omega
  have solve₅ := p₄.step_last_solve_named rec₄.2.2.2.1 size₄ (by omega) name₄' (Fin.append b w) z rec₅.1 act₅ rec₅.2.1
  rw [← append_one_assoc] at solve₅
  let b' := Fin.append (0 : Space e) b
  refine ⟨.regular b' z w f',trivial,trivial,?_,rfl,⟨_,b',rfl⟩,?_,?_⟩
  · rw [read] at new₁
    rw [new₁,passive₂,affine₃,equation₄,solve₅]
    rfl
  · intro a ha sh hsh
    obtain rfl : sh = .regular b' z w := Option.some.inj hsh.symm
    exact ⟨by change a < e+n; omega,rfl⟩
  · intro a old sh hsh
    obtain rfl : sh = .regular b' z w := Option.some.inj hsh.symm
    obtain ⟨small,_⟩ := old _ rfl
    change a < n at small
    exact ⟨by change D.n - E.n + a < e+n; omega,rfl⟩

/-- A structural change of a single operation which is not a
restriction is replayable. -/
theorem Change.replayable_of_single {M K : ℕ} (c : Change M K) (h : c.Structural) {j : Instruction}
    (one : c.instructions = [j]) (hj : ∀ l, j ≠ .restrict l) : c.Replayable := by
  cases c with
  | block d b root fs idx =>
    simp [Change.instructions,Replacement.system] at one
  | restrict l =>
    simp only [Change.instructions,List.cons.injEq,and_true] at one
    exact (hj l one.symm).elim
  | thickness => exact False.elim h
  | scaling => exact False.elim h
  | promotion => exact False.elim h
  | _ => trivial

/-- An operation paired with an operation which is not a restriction is
not a restriction. -/
theorem Retention.step_not_restrict {E D : Endpoint source} {g : Retention E D} {i j : Instruction}
    (st : g.step i j) (hi : ∀ l, i ≠ .restrict l) : ∀ l, j ≠ .restrict l := by
  rcases st with ⟨_,rfl,rfl⟩ | ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,rfl,rfl⟩ |
    ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,_⟩ |
    ⟨_,_,_,_,rfl,rfl,_,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · intro l h
    cases h
  · intro l h
    cases h
  · intro l h
    cases h
  · exact (hi _ rfl).elim
  all_goals
    intro l h
    cases h

/-- A replayable change of a single operation is replayed as a
replayable change. -/
theorem Change.replay_single_replayable {M K : ℕ} {E D : Endpoint source} (c : Change M K)
    (hs : c.Structural) (h : c.Replayable) {i j : Instruction} (one : c.instructions = [i])
    (hi : ∀ l, i ≠ .restrict l) (p : Retention E D) (pass : p.Passive) (pair : p.step i j) :
    ∃ c' : Change D.m D.k, c'.Structural ∧ c'.Replayable ∧ c'.instructions = [j] ∧
      c.shape.isSome = c'.shape.isSome ∧ Option.Rel Shape.Replayed c.shape c'.shape ∧
      (∀ a < D.n-E.n, ∀ sh, c'.shape = some sh → sh.keeps (.ordinary a) (.ordinary a)) ∧
      ∀ a, (∀ sh, c.shape = some sh → sh.keeps (.ordinary a) (.ordinary a)) →
        ∀ sh, c'.shape = some sh → sh.keeps (.ordinary (D.n-E.n+a)) (.ordinary (D.n-E.n+a)) := by
  obtain ⟨c',struct,eq,shape,keep,move⟩ := Change.replay_single c hs one p pass pair
  refine ⟨c',struct,Change.replayable_of_single c' struct eq (Retention.step_not_restrict pair hi),eq,shape,?_,keep,
    move⟩
  have hj := Retention.step_not_restrict pair hi
  rcases pair with ⟨f,rfl,rfl⟩ | ⟨cE,L,cD,L',rfl,rfl,aff⟩ | ⟨q,r,rfl,rfl⟩ |
    ⟨l,l',he,hd,rfl,rfl,last⟩ | ⟨l,l',q,b,b',r,idx,he,hd,rfl,rfl,unknown⟩ |
    ⟨U,W,U',W',rfl,rfl,_,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [c.single_shape_none hs one (fun _ _ _ _ h => by cases h) hi,
      c'.single_shape_none struct eq (fun _ _ _ _ h => by cases h) hj]
    exact .none
  · rw [c.single_affine_shape hs one,c'.single_affine_shape struct eq]
    exact .some ⟨p.ordinary,pass.1,aff⟩
  · rw [c.single_shape_none hs one (fun _ _ _ _ h => by cases h) hi,
      c'.single_shape_none struct eq (fun _ _ _ _ h => by cases h) hj]
    exact .none
  · exact (hi _ rfl).elim
  all_goals
    rw [c.single_shape_none hs one (fun _ _ _ _ h => by cases h) hi,
      c'.single_shape_none struct eq (fun _ _ _ _ h => by cases h) hj]
    exact .none

/-- Each replayable change is replayed as a structural change of the
replaying chart with the same presence of a shape. -/
theorem Change.replay_traced {m' k' : ℕ} (c : Change m' k') (h : c.Replayable)
    {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'} {js : List Instruction}
    (tr : p.Trace r c.instructions js) :
    ∃ c' : Change D.m D.k, c'.Structural ∧ c'.Replayable ∧ c'.instructions = js ∧
      c.shape.isSome = c'.shape.isSome ∧ Option.Rel Shape.Replayed c.shape c'.shape ∧
      (∀ a < D.n - E.n, ∀ sh, c'.shape = some sh → sh.keeps (.ordinary a) (.ordinary a)) ∧
      ∀ a, (∀ sh, c.shape = some sh → sh.keeps (.ordinary a) (.ordinary a)) →
        ∀ sh, c'.shape = some sh → sh.keeps (.ordinary (D.n - E.n + a)) (.ordinary (D.n - E.n + a)) := by
  cases c <;> try exact False.elim h
  case regular b z w f =>
    obtain ⟨c',struct,rep,eq,shape,⟨n',b',reg⟩,keep,move⟩ := Change.replay_traced_regular b z w f tr
    refine ⟨c',struct,rep,eq,shape.symm,?_,keep,move⟩
    rw [reg]
    exact .some ⟨rfl,rfl⟩
  all_goals
    obtain ⟨j,rfl,_,pass,record⟩ := tr.single_inv (fun _ h => by cases h)
    exact Change.replay_single_replayable _ (by trivial) h rfl (fun _ h => by cases h) p pass record.1

/-- A replayed list of replayable changes gives one structural change
for each original change. -/
theorem Change.replay_traced_list {m' k' : ℕ} (cs : List (Change m' k')) (h : ∀ c ∈ cs, c.Replayable)
    {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'} {js : List Instruction}
    (tr : p.Trace r (cs.flatMap Change.instructions) js) {e M K : ℕ}
    (size : D.n - E.n = e) (hm : D.m = M) (hk : D.k = K) :
    ∃ cs' : List (Change M K), cs'.flatMap Change.instructions = js ∧
      (∀ c ∈ cs', c.Structural) ∧ (∀ c ∈ cs', c.Replayable) ∧
      (cs.filterMap Change.shape).length = (cs'.filterMap Change.shape).length ∧
      cs'.length = cs.length ∧
      (∀ a < e, ∀ sh ∈ cs'.filterMap Change.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
      (∀ a, (∀ sh ∈ cs.filterMap Change.shape, sh.keeps (.ordinary a) (.ordinary a)) →
        ∀ sh ∈ cs'.filterMap Change.shape, sh.keeps (.ordinary (e + a)) (.ordinary (e + a))) ∧
      List.Forall₂ Shape.Replayed (cs.filterMap Change.shape) (cs'.filterMap Change.shape) := by
  induction cs generalizing E D js with
  | nil =>
    cases tr
    exact ⟨[],rfl,by simp,by simp,rfl,rfl,by simp,by simp,.nil⟩
  | cons c cs ih =>
    rw [List.flatMap_cons] at tr
    obtain ⟨E₁,D₁,q,js₁,js₂,rfl,first,second⟩ := tr.split c.instructions
    obtain ⟨c',struct,rep,eq,shape,rel,keep,move⟩ := c.replay_traced (h c (by simp)) first
    obtain ⟨_,_,cm,ck⟩ := first.instructions
    obtain ⟨cs',eqs,structs,reps,shapes,length,keeps,moves,rels⟩ := ih (fun c hc => h c (by simp [hc])) second
      (first.size.trans size) (cm.trans hm) (ck.trans hk)
    subst size hm hk
    refine ⟨c' :: cs',?_,?_,?_,?_,by simp [length],?_,?_,?_⟩
    · rw [List.flatMap_cons,eq,eqs]
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact struct
      · exact structs a ha
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact rep
      · exact reps a ha
    · cases hc : c.shape <;> cases hc' : c'.shape <;>
        simp [hc,hc',shapes] at shape ⊢
    · intro a ha sh hsh
      rcases List.mem_filterMap.mp hsh with ⟨c'',mem,readShape⟩
      rcases List.mem_cons.mp mem with same | mem
      · exact keep a ha sh (same ▸ readShape)
      · exact keeps a ha sh (List.mem_filterMap.mpr ⟨c'',mem,readShape⟩)
    · intro a old sh hsh
      rcases List.mem_filterMap.mp hsh with ⟨c'',mem,readShape⟩
      rcases List.mem_cons.mp mem with same | mem
      · exact move a (fun sh₀ h₀ => old sh₀ (List.mem_filterMap.mpr ⟨c,List.mem_cons.mpr (Or.inl rfl),h₀⟩))
          sh (same ▸ readShape)
      · refine moves a (fun sh₀ h₀ => old sh₀ ?_) sh (List.mem_filterMap.mpr ⟨c'',mem,readShape⟩)
        rcases List.mem_filterMap.mp h₀ with ⟨c₀,m₀,r₀⟩
        exact List.mem_filterMap.mpr ⟨c₀,List.mem_cons.mpr (Or.inr m₀),r₀⟩
    · rw [List.filterMap_cons,List.filterMap_cons]
      generalize c.shape = x at rel ⊢
      generalize c'.shape = y at rel ⊢
      cases rel with
      | none => exact rels
      | some r => exact .cons r rels

#print axioms Change.single_shape_none
#print axioms Change.single_affine_shape
#print axioms Retention.Trace.literals
#print axioms Retention.step_regular_affine_named
#print axioms Retention.step_regular_equation_named
#print axioms Retention.step_last_solve_named
#print axioms Change.replay_traced_regular
#print axioms Change.replayable_of_single
#print axioms Retention.step_not_restrict
#print axioms Change.replay_single_replayable
#print axioms Change.replay_traced_list

end Hilbert16.CleanRoom
