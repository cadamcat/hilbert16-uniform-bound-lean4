import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.OldList
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.LocalElimination.TestLaws
/-! # Independence of the calculated fields from the anchor regime

A completed operation on a retained field list has the same selection
predicate on every actual anchor regime. The subsequent ordinary
calculation uses that list on the selected room; the regime records
only the cofinal inputs of that room. Source:
`04-calculus.tex:223–241,607–615`, `05-elimination.tex:383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts

namespace Calculation

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  (X : Fin (s+1) → PacketCore Tag F n b) (A B : PacketRegimeWitness (X 0))
  (v : Space (n+k) → ℝ) (spec : PacketCore Tag F n b → Prop)

/-- The selected operation is independent of the anchor regime on
the entire retained list of operands. -/
theorem done_regime_irrel (K : PacketCore Tag F n b) : Done X A v spec K ↔ Done X B v spec K := by
  constructor <;> intro H
  · exact done_of_core X B v spec H.1 H.2.1.choose H.2.1.choose_spec H.2.2.1 H.2.2.2.2
  · exact done_of_core X A v spec H.1 H.2.1.choose H.2.1.choose_spec H.2.2.1 H.2.2.2.2

end Calculation

namespace PacketFormula

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

open private operation from Hilbert16.CleanRoom.PacketFormula
open private follow from Hilbert16.CleanRoom.PacketFormula

universe u v

private theorem heq_apply_of_types {α α' : Type u} {β β' : Type v} (a : α = α') (b : β = β')
    {f : α → β} {g : α' → β'} (hf : HEq f g) {x : α} {y : α'} (hx : HEq x y) :
    HEq (f x) (g y) := by
  subst α' β'
  rw [eq_of_heq hf,eq_of_heq hx]

private theorem heq_comp_of_types {α α' β β' γ γ' : Type} (a : α = α') (b : β = β') (c : γ = γ')
    {f : β → γ} {f' : β' → γ'} {g : α → β} {g' : α' → β'}
    (hf : HEq f f') (hg : HEq g g') : HEq (f ∘ g) (f' ∘ g') := by
  subst α' β' γ'
  rw [eq_of_heq hf,eq_of_heq hg]

private theorem heq_id_of_type {α β : Type} (same : α = β) : HEq (@id α) (@id β) := by
  subst β
  rfl

private theorem castSucc_heq {a b : ℕ} (same : a = b) : HEq (@Fin.castSucc a) (@Fin.castSucc b) := by
  subst b
  rfl

private theorem last_heq {a b : ℕ} (same : a = b) : HEq (Fin.last a) (Fin.last b) := by
  subst b
  rfl

private theorem zero_heq {a b : ℕ} (same : a = b) : HEq (0 : Fin (a+1)) (0 : Fin (b+1)) := by
  subst b
  rfl

private theorem elim0_heq {a b : ℕ} (same : a = b) :
    HEq (Fin.elim0 : Fin 0 → Fin (a+1)) (Fin.elim0 : Fin 0 → Fin (b+1)) := by
  subst b
  rfl

private theorem cons_heq {a b r : ℕ} (same : a = b) {i : Fin a} {j : Fin b}
    {f : Fin r → Fin a} {g : Fin r → Fin b} (head : HEq i j) (tail : HEq f g) :
    HEq (Fin.cons (α := fun _ => Fin a) i f) (Fin.cons (α := fun _ => Fin b) j g) := by
  subst b
  rw [eq_of_heq head,eq_of_heq tail]

private theorem cores_heq {a b' : ℕ} (same : a=b')
    {Y : Fin a → RealPacketField Tag F n b} {Z : Fin b' → RealPacketField Tag F n b} (h : HEq Y Z) :
    HEq (fun i => (Y i).core) (fun i => (Z i).core) := by
  subst b'
  rw [eq_of_heq h]

private theorem done_heq {a b' : ℕ} (same : a = b')
    {X : Fin (a+1) → PacketCore Tag F n b} {Y : Fin (b'+1) → PacketCore Tag F n b}
    (h : HEq X Y) (A : PacketRegimeWitness (X 0)) (B : PacketRegimeWitness (Y 0))
    (v : Space (n+k) → ℝ) (spec : PacketCore Tag F n b → Prop) (Q : PacketCore Tag F n b) :
    Calculation.Done X A v spec Q ↔ Calculation.Done Y B v spec Q := by
  subst b'
  obtain rfl := eq_of_heq h
  exact Calculation.done_regime_irrel X A B v spec Q

/-- Equality of the actual retained field list and its old slot indices. -/
private structure SameState (S T : CurrentState Tag F b d) : Prop where
  count : S.count = T.count
  fields : HEq S.field T.field
  original : HEq S.original T.original

private theorem SameState.indexType {S T : CurrentState Tag F b d} (h : SameState S T) :
    Fin (S.count+1) = Fin (T.count+1) := congrArg (fun a => Fin (a+1)) h.count

private theorem SameState.cores {S T : CurrentState Tag F b d} (h : SameState S T) : HEq S.cores T.cores :=
  cores_heq (congrArg (· + 1) h.count) h.fields

private theorem SameState.core {S T : CurrentState Tag F b d} (h : SameState S T)
    {i : Fin (S.count+1)} {j : Fin (T.count+1)} (same : HEq i j) : S.cores i = T.cores j :=
  eq_of_heq (heq_apply_of_types h.indexType rfl h.cores same)

/-- The two results retain the same current field list and the same
retained and selected input positions. -/
private structure SameExecution {S T : CurrentState Tag F b d} (a : S.Execution) (b' : T.Execution) : Prop where
  next : SameState a.change.next b'.change.next
  keep : HEq a.change.keep b'.change.keep
  slot : HEq a.slot b'.slot

private theorem SameExecution.result {S T : CurrentState Tag F b d} {a : S.Execution} {b' : T.Execution}
    (h : SameExecution a b') : a.result S = b'.result T :=
  eq_of_heq (heq_apply_of_types h.next.indexType rfl h.next.fields h.slot)

private theorem SameExecution.lookup {S T : CurrentState Tag F b d} (h : SameState S T) (i : Fin (d+1)) :
    SameExecution (S.lookup i) (T.lookup i) :=
  ⟨h,heq_id_of_type h.indexType,heq_apply_of_types rfl h.indexType h.original HEq.rfl⟩

private theorem append_list_heq {a b' : ℕ} (same : a = b')
    {Y : Fin a → RealPacketField Tag F n b} {Z : Fin b' → RealPacketField Tag F n b}
    (h : HEq Y Z) {U : Set (Space n)} {V : Set (Space k)}
    (insideY : ∀ i, Inside (Y i).core U V) (insideZ : ∀ i, Inside (Z i).core U V)
    (lawY : ∀ i, ComplexDatumLaw (recut (Y i).core U V (insideY i)))
    (lawZ : ∀ i, ComplexDatumLaw (recut (Z i).core U V (insideZ i)))
    {Q Q' : RealPacketField Tag F n b} (eq : Q=Q') :
    HEq (Fin.snoc (α := fun _ => RealPacketField Tag F n b) (fun i => recutField U V (Y i) (insideY i) (lawY i)) Q)
      (Fin.snoc (α := fun _ => RealPacketField Tag F n b) (fun i => recutField U V (Z i) (insideZ i) (lawZ i)) Q') := by
  subst b' Q'
  obtain rfl := eq_of_heq h
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem SameExecution.append {S T : CurrentState Tag F b d} (h : SameState S T)
    {v : Space (n+k) → ℝ} {spec : PacketCore Tag F n b → Prop} {Q Q' : PacketCore Tag F n b}
    (eq : Q = Q') (left : Calculation.Done S.cores S.regime v spec Q)
    (right : Calculation.Done T.cores T.regime v spec Q') :
    SameExecution (S.append Q left) (T.append Q' right) := by
  subst Q'
  have dim : (S.append Q left).change.next.count = (T.append Q right).change.next.count :=
    congrArg (· + 1) h.count
  have result : left.field = right.field := by unfold Calculation.Done.field; rfl
  have lawS (i : Fin (S.count+1)) : ComplexDatumLaw
      (recut (S.cores i) Q.ordinaryDomain Q.freeDomain (left.2.1.choose i)) := by
    simpa only [Fin.snoc_castSucc] using left.2.1.choose_spec.1.complex i.castSucc
  have lawT (i : Fin (T.count+1)) : ComplexDatumLaw
      (recut (T.cores i) Q.ordinaryDomain Q.freeDomain (right.2.1.choose i)) := by
    simpa only [Fin.snoc_castSucc] using right.2.1.choose_spec.1.complex i.castSucc
  have fields := append_list_heq (congrArg (· + 1) h.count) h.fields left.2.1.choose right.2.1.choose lawS lawT result
  have keep : HEq (S.append Q left).change.keep (T.append Q right).change.keep :=
    castSucc_heq (congrArg (· + 1) h.count)
  have original : HEq (S.append Q left).change.next.original (T.append Q right).change.next.original := by
    rw [(S.append Q left).change.original,(T.append Q right).change.original]
    exact heq_comp_of_types rfl h.indexType (congrArg (fun a => Fin (a+1)) dim) keep h.original
  exact ⟨⟨dim,fields,original⟩,keep,last_heq (congrArg (· + 1) h.count)⟩

private theorem SameExecution.after {S T : CurrentState Tag F b d} (h : SameState S T)
    {a : S.Change} {b' : T.Change} (hNext : SameState a.next b'.next) (hKeep : HEq a.keep b'.keep)
    {x : a.next.Execution} {y : b'.next.Execution} (hxy : SameExecution x y) :
    SameExecution (.after a x) (.after b' y) := by
  refine ⟨hxy.next,?_,hxy.slot⟩
  change HEq (x.change.keep ∘ a.keep) (y.change.keep ∘ b'.keep)
  exact heq_comp_of_types h.indexType hNext.indexType hxy.next.indexType hxy.keep hKeep

private theorem SameExecution.follow {S T : CurrentState Tag F b d} (h : SameState S T)
    {a : S.Execution} {b' : T.Execution} (hab : SameExecution a b')
    {x : a.change.next.Execution} {y : b'.change.next.Execution} (hxy : SameExecution x y) :
    SameExecution (follow a x) (follow b' y) :=
  SameExecution.after h hab.next hab.keep hxy

private inductive OptionMatch {α β : Type*} (R : α → β → Prop) : Option α → Option β → Prop
  | none : OptionMatch R none none
  | some {a b} : R a b → OptionMatch R (some a) (some b)

private theorem OptionMatch.bind {α β γ δ : Type*} {R : α → β → Prop} {S : γ → δ → Prop}
    {a : Option α} {b' : Option β} (h : OptionMatch R a b') {f : α → Option γ} {g : β → Option δ}
    (step : ∀ x y, R x y → OptionMatch S (f x) (g y)) : OptionMatch S (a.bind f) (b'.bind g) := by
  cases h with
  | none => exact .none
  | some h => exact step _ _ h

private theorem OptionMatch.map_eq {α β γ : Type*} {R : α → β → Prop} {a : Option α} {b' : Option β}
    (h : OptionMatch R a b') {f : α → γ} {g : β → γ} (eq : ∀ x y, R x y → f x = g y) : a.map f = b'.map g := by
  cases h with
  | none => rfl
  | some h => exact congrArg (Option.some : γ → Option γ) (eq _ _ h)

private theorem choose_eq {α : Type*} {p q : α → Prop} (hp : ∃ x,p x) (hq : ∃ x,q x)
    (eq : p=q) : hp.choose = hq.choose := by subst q; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem operation_same {S T : CurrentState Tag F b d} (h : SameState S T)
    (v : Space (n+k) → ℝ) (spec : PacketCore Tag F n b → Prop) :
    OptionMatch SameExecution (operation S v spec) (operation T v spec) := by
  classical
  have eq : Calculation.Done S.cores S.regime v spec = Calculation.Done T.cores T.regime v spec :=
    funext fun Q => propext (done_heq h.count h.cores S.regime T.regime v spec Q)
  by_cases ready : ∃ Q, Calculation.Done S.cores S.regime v spec Q
  · have ready' : ∃ Q, Calculation.Done T.cores T.regime v spec Q := eq ▸ ready
    unfold operation
    rw [dif_pos ready,dif_pos ready']
    exact .some (SameExecution.append h (choose_eq ready ready' eq) ready.choose_spec ready'.choose_spec)
  · have ready' : ¬ ∃ Q, Calculation.Done T.cores T.regime v spec Q := eq ▸ ready
    unfold operation
    rw [dif_neg ready,dif_neg ready']
    exact .none

private structure SameArguments {S T : CurrentState Tag F b d} {r : ℕ} (a : Arguments S r) (b' : Arguments T r) : Prop where
  next : SameState a.change.next b'.change.next
  keep : HEq a.change.keep b'.change.keep
  selected : HEq a.selected b'.selected

private theorem SameArguments.cons {S T : CurrentState Tag F b d} (h : SameState S T) {r : ℕ}
    {a : S.Execution} {b' : T.Execution} (hab : SameExecution a b')
    {x : Arguments a.change.next r} {y : Arguments b'.change.next r} (hxy : SameArguments x y) :
    SameArguments (.cons a x) (.cons b' y) := by
  refine ⟨hxy.next,?_,?_⟩
  · change HEq (x.change.keep ∘ a.change.keep) (y.change.keep ∘ b'.change.keep)
    exact heq_comp_of_types h.indexType hab.next.indexType hxy.next.indexType hxy.keep hab.keep
  · change HEq (Fin.cons (α := fun _ => Fin (x.change.next.count+1)) (x.change.keep a.slot) x.selected)
      (Fin.cons (α := fun _ => Fin (y.change.next.count+1)) (y.change.keep b'.slot) y.selected)
    exact cons_heq (congrArg (· + 1) hxy.next.count)
      (heq_apply_of_types hab.next.indexType hxy.next.indexType hxy.keep hab.slot) hxy.selected

private theorem collect_same (r : ℕ)
    (f g : Fin r → (S : CurrentState Tag F b d) → Option S.Execution)
    (same : ∀ i {S T}, SameState S T → OptionMatch SameExecution (f i S) (g i T))
    {S T : CurrentState Tag F b d} (h : SameState S T) :
    OptionMatch SameArguments (collectCurrent r f S) (collectCurrent r g T) := by
  induction r generalizing S T with
  | zero =>
    exact .some ⟨h,heq_id_of_type h.indexType,elim0_heq h.count⟩
  | succ r ih =>
    simp only [collectCurrent]
    apply OptionMatch.bind (same 0 h)
    intro a b' hab
    apply OptionMatch.bind (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => same i.succ) hab.next)
    intro x y hxy
    exact .some (SameArguments.cons h hab hxy)

private theorem binary_same (Y : Fin (d+1) → RealPacketField Tag F n b)
    (f g : PacketFormula (d+1) n m k) (p : PacketPolynomial 2) (v : Space (n+k) → ℝ)
    (hf : ∀ {S T}, SameState S T → OptionMatch SameExecution (interpretOn Y f S) (interpretOn Y f T))
    (hg : ∀ {S T}, SameState S T → OptionMatch SameExecution (interpretOn Y g S) (interpretOn Y g T))
    {S T : CurrentState Tag F b d} (h : SameState S T) :
    OptionMatch SameExecution
      (do let X ← interpretOn Y f S
          let Z ← interpretOn Y g X.change.next
          let Q ← operation Z.change.next v (Calculation.binary (Z.change.next.cores 0)
            (Z.change.next.cores (Z.change.keep X.slot)) (Z.change.next.cores Z.slot) p)
          pure (follow (follow X Z) Q))
      (do let X ← interpretOn Y f T
          let Z ← interpretOn Y g X.change.next
          let Q ← operation Z.change.next v (Calculation.binary (Z.change.next.cores 0)
            (Z.change.next.cores (Z.change.keep X.slot)) (Z.change.next.cores Z.slot) p)
          pure (follow (follow X Z) Q)) := by
  apply OptionMatch.bind (hf h)
  intro X X' hx
  apply OptionMatch.bind (hg hx.next)
  intro Z Z' hz
  have zero := zero_heq hz.next.count
  have kept := heq_apply_of_types hx.next.indexType hz.next.indexType hz.keep hx.slot
  rw [hz.next.core zero,hz.next.core kept,hz.next.core hz.slot]
  apply OptionMatch.bind (operation_same hz.next v _)
  intro Q Q' hQ
  exact .some (SameExecution.follow h (SameExecution.follow h hx hz) hQ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- Each finite formula preserves equality of the retained field
list, even when its two actual reference regimes differ. -/
private theorem interpretOn_same (Y : Fin (d+1) → RealPacketField Tag F n b)
    (f : PacketFormula (d+1) n m k) {S T : CurrentState Tag F b d} (h : SameState S T) :
    OptionMatch SameExecution (interpretOn Y f S) (interpretOn Y f T) := by
  induction f generalizing S T with
  | base i => exact .some (SameExecution.lookup h i)
  | ordinary j => exact operation_same h _ _
  | const c => exact operation_same h _ _
  | monomial γ =>
    simp only [interpretOn]
    have zero := zero_heq h.count
    rw [h.core zero]
    exact operation_same h _ _
  | add f g hf hg | mul f g hf hg => exact binary_same Y f g _ _ hf hg h
  | deriv j f hf | freeDeriv j f hf =>
    simp only [interpretOn]
    apply OptionMatch.bind (hf h)
    intro X X' hx
    rw [hx.next.core hx.slot]
    apply OptionMatch.bind (operation_same hx.next _ _)
    intro Q Q' hQ
    exact .some (SameExecution.follow h hx hQ)
  | analytic r G U fs ih =>
    simp only [interpretOn]
    apply OptionMatch.bind (collect_same r _ _ (fun i => ih i) h)
    intro Z Z' hz
    have zero := zero_heq hz.next.count
    have args : (fun i => Z.change.next.cores (Z.selected i)) = fun i => Z'.change.next.cores (Z'.selected i) :=
      funext fun i => hz.next.core (heq_apply_of_types rfl hz.next.indexType hz.selected (HEq.rfl : HEq i i))
    rw [hz.next.core zero,args]
    apply OptionMatch.bind (operation_same hz.next _ _)
    intro Q Q' hQ
    exact .some (SameExecution.after h hz.next hz.keep hQ)

/-- Every formula, including raw operands before a solve, selects the
same literal field when only the anchor regime is changed. -/
theorem interpret_regime_irrel (Y : Fin (d+1) → RealPacketField Tag F n b)
    (A B : PacketRegimeWitness (Y 0).core) (f : PacketFormula (d+1) n m k) : interpret Y A f = interpret Y B f := by
  exact OptionMatch.map_eq (interpretOn_same Y f (show SameState (CurrentState.initial Y A) (CurrentState.initial Y B) from
    ⟨rfl,HEq.rfl,HEq.rfl⟩)) fun _ _ h => h.result

/-- A finite list evaluated once gives the same literal fields on every anchor regime. -/
theorem evaluatedList_regime_irrel (Y : Fin (d+1) → RealPacketField Tag F n b)
    (A B : PacketRegimeWitness (Y 0).core) {s : ℕ} (fs : Fin s → PacketFormula (d+1) n m k) :
    (Stage.evaluateList Y A fs).map Stage.evaluatedList =
      (Stage.evaluateList Y B fs).map Stage.evaluatedList := by
  refine OptionMatch.map_eq (collect_same s _ _ (fun i => interpretOn_same Y (fs i))
    (show SameState (CurrentState.initial Y A) (CurrentState.initial Y B) from ⟨rfl,HEq.rfl,HEq.rfl⟩)) ?_
  intro x y h
  funext j
  induction j using Fin.addCases with
  | left j =>
    unfold Stage.evaluatedList
    rw [Stage.evaluatedSlot_stored,Stage.evaluatedSlot_stored]
    exact eq_of_heq (heq_apply_of_types h.next.indexType rfl h.next.fields
      (heq_apply_of_types rfl h.next.indexType h.keep (HEq.rfl : HEq j j)))
  | right j =>
    unfold Stage.evaluatedList
    rw [Stage.evaluatedSlot_result,Stage.evaluatedSlot_result]
    exact eq_of_heq (heq_apply_of_types h.next.indexType rfl h.next.fields
      (heq_apply_of_types rfl h.next.indexType h.selected (HEq.rfl : HEq j j)))

end PacketFormula

#print axioms PacketFormula.evaluatedList_regime_irrel
#print axioms Calculation.done_regime_irrel
#print axioms PacketFormula.interpret_regime_irrel

end Hilbert16.CleanRoom
