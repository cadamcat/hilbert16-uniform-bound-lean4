import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
/-!
# Retaining a calculation under a flag insertion

A comparison of two histories uses the actual slots, instructions,
maps and samples of every prefix. At an added level the old exponents
are extended by zero. No new ordinary variable is substituted until
this comparison is complete.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.FlagSequences

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The stores, and only the stores, add a scalar name to a history. -/
def Instruction.scalarStores : Instruction → ℕ
  | .absorb _ => 1
  | _ => 0

namespace Position

/-- Count actual scalar insertions in a list of positions. -/
def scalarStores {N : ℕ} (ps : List (Position source N)) : ℕ :=
  (ps.map (fun p => p.instruction.scalarStores)).sum

theorem append_scalarStores {E : Endpoint source} {N : ℕ}
    (ps : List (Position source (E.n+E.k))) (i : Instruction)
    (f : Space N → Space (E.n+E.k)) (s : ℕ → ℕ) :
    scalarStores (Position.append E ps i f s) = scalarStores ps + i.scalarStores := by
  simp [scalarStores,Position.append,List.map_map,Function.comp_def]

theorem scalarStores_steps {N M : ℕ} {ps : List (Position source N)} {qs : List (Position source M)}
    (h : List.Forall₂ (fun p q => p.instruction.scalarStores=q.instruction.scalarStores) ps qs) :
    scalarStores ps=scalarStores qs := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp only [scalarStores,List.map_cons,List.sum_cons] at ih ⊢
    rw [h,ih]

end Position

namespace StageChain

variable {Tag : Type} {M K N d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}
  {free : Fin k ↪o Fin K}

set_option backward.isDefEq.respectTransparency false in
/-- The scalar tuple starts with its distinguished root name and grows
by exactly one at each store. -/
theorem scalarStores (H : StageChain source free Y B) : Position.scalarStores H.path=d := by
  induction H with
  | start => rfl
  | absorb H ready f adm ok pos can ih =>
    simp only [path]
    refine (Position.append_scalarStores (E := H.endpoint) H.path (.absorb f) _ _).trans ?_
    exact congrArg (· + 1) ih
  | move H M ok points ih =>
    simp only [path]
    refine (Position.append_scalarStores (E := H.endpoint) H.path M.instruction _ _).trans ?_
    cases M <;> simpa only [Move.instruction,Instruction.scalarStores,add_zero] using ih
  | implicit H idx ready reg ok s strict along ih =>
    simp only [path]
    refine (Position.append_scalarStores (E := H.endpoint) H.path (.solve _ _ idx) _ _).trans ?_
    exact (Nat.add_zero _).trans ih
  | adjust H offset small fixed ok ih =>
    simp only [path]
    refine (Position.append_scalarStores (E := H.endpoint) H.path .adjust _ _).trans ?_
    exact (Nat.add_zero _).trans ih
  | narrow H U W h points ih =>
    simp only [path]
    refine (Position.append_scalarStores (E := H.endpoint) H.path (.narrow U W) _ _).trans ?_
    exact (Nat.add_zero _).trans ih
  | subsequence H s strict ih =>
    simp only [path]
    refine (Position.append_scalarStores (E := H.endpoint) H.path .select _ _).trans ?_
    exact (Nat.add_zero _).trans ih

end StageChain

theorem Endpoint.scalarStores (E : Endpoint source) : Position.scalarStores E.path=E.d :=
  E.history.chain.scalarStores

/-- The retained indices of two histories. Old free slots stay free,
old dependent slots stay dependent, and the old triangular relations
do not involve any inserted slot. Source: `02-flags.tex:94–130`,
`04-calculus.tex:1107–1137`. -/
structure Retention (E D : Endpoint source) where
  node : Fin E.m ↪o Fin D.m
  free : Fin E.k ↪o Fin D.k
  ordinary : Fin E.n ↪ Fin D.n
  slot : Fin (E.d + 1) ↪o Fin (D.d + 1)
  zero : slot 0 = 0
  base : ∀ i, D.b (ordinary i) = E.b i
  original : ∀ i, node (E.oldNode i) = D.oldNode i
  oldFree : ∀ i, free (E.oldFree i) = D.oldFree i
  freeNode : ∀ i, node (E.F.freeNode i) = D.F.freeNode (free i)
  dependent : ∀ i, i ∉ range E.F.freeNode → node i ∉ range D.F.freeNode
  coefficients : ∀ i, i ∉ range E.F.freeNode → ∀ j,
    D.F.coefficient (node i) (node j) = E.F.coefficient i j
  unused : ∀ i, i ∉ range E.F.freeNode → ∀ j, j ∉ range node →
    D.F.coefficient (node i) j = 0

namespace Retention

variable {E D : Endpoint source} (p : Retention E D)

/-- All old scalar names have distinct, ordered positions in the new list. -/
theorem d_le (p : Retention E D) : E.d ≤ D.d := by
  have card := Fintype.card_le_of_injective p.slot p.slot.injective
  simp only [Fintype.card_fin] at card
  omega

/-- Appending a name on both sides preserves every earlier assigned
position and sends the new final source slot to the actual new final slot. -/
def appendSlots {a b : ℕ} (f : Fin a ↪o Fin b) : Fin (a+1) ↪o Fin (b+1) :=
  OrderEmbedding.ofStrictMono (Fin.lastCases (Fin.last b) (fun i => (f i).castSucc)) (by
    intro i j h
    induction i using Fin.lastCases with
    | last => exact False.elim (not_lt_of_ge (Fin.le_last j) h)
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa only [Fin.lastCases_castSucc,Fin.lastCases_last] using Fin.castSucc_lt_last (f i)
      | cast j =>
        simp only [Fin.lastCases_castSucc,Fin.castSucc_lt_castSucc_iff]
        exact f.strictMono (Fin.castSucc_lt_castSucc_iff.mp h))

@[simp] theorem appendSlots_cast {a b : ℕ} (f : Fin a ↪o Fin b) (i : Fin a) :
    appendSlots f i.castSucc = (f i).castSucc := by
  change Fin.lastCases (motive := fun _ => Fin (b+1)) (Fin.last b)
    (fun j => (f j).castSucc) i.castSucc = _
  exact Fin.lastCases_castSucc i

@[simp] theorem appendSlots_last {a b : ℕ} (f : Fin a ↪o Fin b) :
    appendSlots f (Fin.last a) = Fin.last b := by
  change Fin.lastCases (motive := fun _ => Fin (b+1)) (Fin.last b)
    (fun j => (f j).castSucc) (Fin.last a) = _
  exact Fin.lastCases_last

/-- Adding a scalar to just the target does not change any old position. -/
def extraSlot {a b : ℕ} (f : Fin a ↪o Fin b) : Fin a ↪o Fin (b+1) :=
  f.trans Fin.castSuccOrderEmb

@[simp] theorem extraSlot_apply {a b : ℕ} (f : Fin a ↪o Fin b) (i : Fin a) :
    extraSlot f i = (f i).castSucc := rfl

/-- The append operation preserves the designated root name. -/
theorem appendSlots_zero : appendSlots p.slot 0 = 0 := by
  change appendSlots p.slot ((0 : Fin (E.d+1)).castSucc) = _
  rw [appendSlots_cast,p.zero]
  rfl

/-- At equal actual counts an ordered embedding is the original index cast. -/
theorem slot_eq_cast (count : E.d=D.d) (i : Fin (E.d+1)) :
    p.slot i = Fin.cast (congrArg Nat.succ count) i := by
  let back : Fin (D.d+1) ↪o Fin (E.d+1) := Fin.castLEOrderEmb (by omega)
  let f : Fin (E.d+1) ↪o Fin (E.d+1) := p.slot.trans back
  have eq := OrderHom.eq_id_of_injective f.toOrderHom f.injective
  apply Fin.ext
  have atI := congrArg (fun g : Fin (E.d+1) →o Fin (E.d+1) => g i) eq
  have vals : (f.toOrderHom i).val = (OrderHom.id i).val := congrArg Fin.val atI
  change (p.slot i).val=i.val at vals ⊢
  exact vals

#print axioms d_le
#print axioms appendSlots_cast
#print axioms appendSlots_last
#print axioms appendSlots_zero
#print axioms extraSlot_apply
#print axioms slot_eq_cast

def project {𝕜 : Type} (x : Fin (D.n + D.k) → 𝕜) : Fin (E.n + E.k) → 𝕜 :=
  Fin.append (fun i => x (Fin.castAdd D.k (p.ordinary i)))
    (fun j => x (Fin.natAdd D.n (p.free j)))

def raise (f : PacketFormula (E.d + 1) E.n E.m E.k) :
    PacketFormula (D.d + 1) D.n D.m D.k :=
  f.map p.slot p.ordinary p.free (extendScaleCoefficient p.node)

/-- Equality of terminal analytic germs in both signs, with the old
ordinary inputs retained. Source: `04-calculus.tex:1109–1117,1121–1133`. -/
def arrays (i : Fin (E.d + 1)) : Prop :=
  (∀ sign (γ : Space E.m),
    let f := (((E.slots i).core.tree.array sign).coeff (exponentOfCoordinates E.m γ) :
      Germ (𝓝 E.b) ℂ)
    (((D.slots (p.slot i)).core.tree.array sign).coeff
        (exponentOfCoordinates D.m (extendScaleCoefficient p.node γ)) : Germ (𝓝 D.b) ℂ) =
      ((Quotient.out f ∘ (coordinateSelector (𝕜 := ℝ) p.ordinary)) : Germ (𝓝 D.b) ℂ)) ∧
  (∀ sign (γ : Space D.m) j, j ∉ range p.node → γ j ≠ 0 →
    ((D.slots (p.slot i)).core.tree.array sign).coeff (exponentOfCoordinates D.m γ) = 0)

/-- Real equality is asserted on the admitted common room. Both the
anchors and their clock are those of the two calculations.
Source: `04-calculus.tex:1121–1135`, `05-elimination.tex:35–48,256–262`. -/
def SameStage (sub : ℕ → ℕ) : Prop :=
  StrictMono sub ∧
  (∀ᶠ a in atTop, p.project (D.anchors.point a) = E.anchors.point (sub a)) ∧
  (∀ᶠ a in atTop, D.index a = E.index (sub a)) ∧
  (∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
    ∀ x, dist (D.field.ordinaryInput x) D.b < r →
    dist (D.field.freeInput x) (D.field.freeInput (D.anchors.point a)) < ε →
    x ∈ D.field.core.realDomain ∧ p.project x ∈ E.field.core.realDomain ∧
    D.input x = E.input (p.project x) ∧
    (∀ i, D.field.scale x (p.node i) = E.field.scale (p.project x) i) ∧
    ∀ i, (D.slots (p.slot i)).value x = (E.slots i).value (p.project x)) ∧
  ∀ i, p.arrays i

/-- Embedding of the independent inputs, including the free block. -/
def position (i : Fin (E.n + E.k)) : Fin (D.n + D.k) :=
  Fin.addCases (fun j => Fin.castAdd D.k (p.ordinary j))
    (fun j => Fin.natAdd D.n (p.free j)) i

/-- Compare the exact syntax at a step. Analytic functions, their
domains, derivative indices and all arithmetic are retained by
`raise`. The same equation indices are used in each implicit system.
Source: `04-calculus.tex:1121–1135`, `05-elimination.tex:256–269`. -/
def step (i j : Instruction) : Prop :=
  (∃ f, i = .absorb f ∧ j = .absorb (p.raise f)) ∨
  (∃ c L c' L', i = .affine E.b c L ∧ j = .affine D.b c' L' ∧
    RetainedAffine p.ordinary E.b c L D.b c' L') ∨
  (∃ (q : ℕ) (r : Space q), i = .passive r ∧ j = .passive r) ∨
  (∃ (l l' : ℕ) (a : E.n = l + 1), D.n = l' + 1 ∧
    i = .restrict l ∧ j = .restrict l' ∧
    (p.ordinary (Fin.cast a.symm (Fin.last l))).val = l') ∨
  (∃ (l l' q : ℕ) (c : Space l) (c' : Space l') (r : Space q) (idx : Fin q → Fin (E.d + 1))
      (a : E.n = l + q) (a' : D.n = l' + q),
    i = .solve c r idx ∧ j = .solve c' r (p.slot ∘ idx) ∧
    ∀ z : Fin q, p.ordinary (Fin.cast a.symm (Fin.natAdd l z)) = Fin.cast a'.symm (Fin.natAdd l' z)) ∨
  (∃ (U : Set (Space E.n)) (W : Set (Space E.k)) (U' : Set (Space D.n)) (W' : Set (Space D.k)),
    i = .narrow U W ∧ j = .narrow U' W' ∧
    MapsTo (fun t => t ∘ p.ordinary) U' U ∧ MapsTo (fun x => x ∘ p.free) W' W) ∨
  (i = .select ∧ j = .select) ∨ (i = .adjust ∧ j = .adjust)

/-- The added bounded variables are centered and passive. Placing them
first allows the final unknown block of every old equation to remain
the final block. Source: `04-calculus.tex:1121–1133`. -/
def Passive : Prop :=
  (∀ i, (p.ordinary i).val = (D.n - E.n) + i.val) ∧
  ∀ j, j ∉ range p.ordinary → D.b j = 0

/-- The extra ordinary variables stay in their one passive block
and the embeddings of the nodes and free variables are unchanged
throughout the retest. Source: `04-calculus.tex:1107–1137`. -/
def sameInsertion {U V : Endpoint source} (g : Retention U V) : Prop :=
  HEq g.node p.node ∧ HEq g.free p.free ∧ g.Passive ∧ V.n - U.n = D.n - E.n

/-- Choose a common cofinal sequence for the finite comparison
before any new restriction. Only this first selection may be
omitted in matching the instruction lists. Every map and clock
is still read from the full actual sequence of positions.
Source: `04-calculus.tex:34–42,73–77,1107–1137`,
`05-elimination.tex:43–48,256–262`. -/
def PlainSteps (sub : ℕ → ℕ) : Prop :=
  ∃ skip : ℕ, skip ≤ 1 ∧ (skip = 1 → D.instructions[0]? = some .select) ∧
  List.Forall₂ (fun old new =>
    ∃ (g : Retention old.before new.before) (s : ℕ → ℕ), g.SameStage s ∧ p.sameInsertion g ∧
      g.step old.instruction new.instruction ∧
      (∀ᶠ a in atTop, s (new.index a) = old.index (sub a)) ∧
      ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (D.anchors.point a),
        g.project (new.input x) = old.input (p.project x))
    E.path (D.path.drop skip)

/-- The synchronized one-for-one retest, including its possible first
selection. This is the special case with no extra stored scalars. -/
def chronological (sub : ℕ → ℕ) : Prop :=
  p.SameStage sub ∧ p.Passive ∧ p.PlainSteps sub

/-- The only additional positions permitted before a matched operation
are scalar stores and quiet room changes. -/
def quiet : Instruction → Prop
  | .absorb _ | .select | .narrow .. => True
  | _ => False

/-- The extra stores are names that are not assigned to an old scalar. -/
def quietWithNames (p : Retention E D) (i : Instruction) : Prop :=
  quiet i ∧ match i with
    | .absorb (count := d) _ => d ∉ range (fun j => (p.slot j).val)
    | _ => True

universe u v

/-- Match every old position; only the indicated quiet new positions
may be omitted from this ordered correspondence. -/
inductive PairedPaths {α : Type u} {β : Type v} (matchStep : α → β → Prop) (extra : β → Prop) :
    List α → List β → Prop where
  | nil : PairedPaths matchStep extra [] []
  | pair {x y xs ys} : matchStep x y → PairedPaths matchStep extra xs ys →
      PairedPaths matchStep extra (x :: xs) (y :: ys)
  | quiet {y xs ys} : extra y → PairedPaths matchStep extra xs ys →
      PairedPaths matchStep extra xs (y :: ys)

namespace PairedPaths

variable {α β γ δ : Type*} {R : α → β → Prop} {Q : β → Prop}
  {xs : List α} {ys : List β}

/-- Every new position is either paired with an old position or is quiet. -/
theorem target_mem (h : PairedPaths R Q xs ys) (y : β) (mem : y ∈ ys) :
    Q y ∨ ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp at mem
  | @pair x q xs ys rel rest ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Or.inr ⟨x,List.mem_cons_self,rel⟩
    · rcases ih mem with quiet | ⟨old,oldMem,step⟩
      · exact Or.inl quiet
      · exact Or.inr ⟨old,List.mem_cons_of_mem _ oldMem,step⟩
  | @quiet q xs ys isQuiet rest ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Or.inl isQuiet
    · exact ih mem

/-- Transport the two actual paths, preserving both kinds of positions. -/
theorem map (h : PairedPaths R Q xs ys) (f : α → γ) (g : β → δ)
    {R' : γ → δ → Prop} {Q' : δ → Prop}
    (pair : ∀ x y, R x y → R' (f x) (g y)) (quiet : ∀ y, Q y → Q' (g y)) :
    PairedPaths R' Q' (xs.map f) (ys.map g) := by
  induction h with
  | nil => exact .nil
  | pair rel rest ih => exact .pair (pair _ _ rel) ih
  | quiet rel rest ih => exact .quiet (quiet _ rel) ih

/-- The selected prefix correspondence continues through a later list. -/
theorem append (h : PairedPaths R Q xs ys) {xs' : List α} {ys' : List β}
    (tail : PairedPaths R Q xs' ys') : PairedPaths R Q (xs++xs') (ys++ys') := by
  induction h with
  | nil => exact tail
  | pair rel rest ih => exact .pair rel ih
  | quiet rel rest ih => exact .quiet rel ih

#print axioms target_mem
#print axioms map
#print axioms append

end PairedPaths

/-- Every matched step uses the restriction of the final scalar
embedding, including the actual name appended at a matched store. A new
position without a partner is quiet, or a point correction; a correction
without a partner is invisible to the old chart, since the next pair compares
the anchors on the retained inputs. -/
def EmbeddedSteps (sub : ℕ → ℕ) : Prop :=
  PairedPaths (fun (old : Position source (E.n+E.k)) (new : Position source (D.n+D.k)) =>
    ∃ (g : Retention old.before new.before) (s : ℕ → ℕ), g.SameStage s ∧ p.sameInsertion g ∧
      g.step old.instruction new.instruction ∧
      (∀ i : Fin (old.before.d+1), ∃ j : Fin (E.d+1),
        j.val=i.val ∧ (p.slot j).val=(g.slot i).val) ∧
      (match old.instruction with
       | .absorb _ => ∃ j : Fin (E.d+1), j.val=old.before.d+1 ∧ (p.slot j).val=new.before.d+1
       | _ => True) ∧
      (∀ᶠ a in atTop, s (new.index a) = old.index (sub a)) ∧
      ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (D.anchors.point a),
        g.project (new.input x) = old.input (p.project x))
    (fun new => p.quietWithNames new.instruction ∨ new.instruction = .adjust) E.path D.path

/-- A chronological retention may keep the plain finite recipe or
include additional quiet instructions with the matched scalar positions. -/
def Chronological (sub : ℕ → ℕ) : Prop :=
  p.SameStage sub ∧ p.Passive ∧ (p.PlainSteps sub ∨ p.EmbeddedSteps sub)

theorem chronological.general {p : Retention E D} {sub : ℕ → ℕ}
    (h : p.chronological sub) : p.Chronological sub := ⟨h.1,h.2.1,Or.inl h.2.2⟩

#print axioms chronological.general

/-- Matched literal instructions introduce the same number of names. -/
theorem step.scalarStores {i j : Instruction} (h : p.step i j) : i.scalarStores=j.scalarStores := by
  rcases h with ⟨_,rfl,rfl⟩ | ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,rfl,rfl⟩ |
    ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,_⟩ |
    ⟨_,_,_,_,rfl,rfl,_,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

/-- A retest that has no unmatched stores has equal actual scalar
counts. This is a property of that replay, not of its retention map. -/
theorem chronological.count {p : Retention E D} {sub : ℕ → ℕ} (h : p.chronological sub) : E.d=D.d := by
  obtain ⟨_,_,skip,bound,selected,steps⟩ := h
  have paired : Position.scalarStores E.path = Position.scalarStores (D.path.drop skip) := by
    apply Position.scalarStores_steps
    apply steps.imp
    rintro old new ⟨g,t,_,_,step,_,_⟩
    exact Retention.step.scalarStores g step
  have dropped : Position.scalarStores (D.path.drop skip)=Position.scalarStores D.path := by
    rcases Nat.eq_zero_or_pos skip with rfl | pos
    · rfl
    have one : skip=1 := by omega
    obtain first := selected one
    rw [one]
    unfold Endpoint.instructions at first
    cases path : D.path with
    | nil => simp [path] at first
    | cons q qs =>
      rw [path] at first
      simp only [List.map_cons,List.getElem?_cons_zero,Option.some.injEq] at first
      simp [Position.scalarStores,first,Instruction.scalarStores]
  rw [dropped,E.scalarStores,D.scalarStores] at paired
  exact paired

#print axioms StageChain.scalarStores
#print axioms Endpoint.scalarStores
#print axioms chronological.count

/-- A nonselection at the beginning of the target history must
be matched to an actual earlier instruction. -/
theorem chronological.length_of_no_selection {p : Retention E D} {sub : ℕ → ℕ}
    (h : p.chronological sub) (first : D.instructions[0]? ≠ some .select) :
    E.path.length = D.path.length := by
  obtain ⟨_,_,skip,bound,select,steps⟩ := h
  have zero : skip = 0 := by
    have ne := mt select first
    omega
  subst skip
  exact steps.length_eq

#print axioms chronological.length_of_no_selection

end Retention

end Hilbert16.CleanRoom
