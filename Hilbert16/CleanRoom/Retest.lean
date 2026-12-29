import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.RetainedAffine
/-!
# Retaining a calculation under a flag insertion

A comparison of two histories uses the actual slots, instructions,
maps and samples of every prefix. At an added level the old exponents
are extended by zero. No new ordinary variable is substituted until
this comparison is complete.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.FlagSequences

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Position

end Position

namespace StageChain

variable {Tag : Type} {M K N d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}
  {free : Fin k ↪o Fin K}

end StageChain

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

end Retention

end Hilbert16.CleanRoom
