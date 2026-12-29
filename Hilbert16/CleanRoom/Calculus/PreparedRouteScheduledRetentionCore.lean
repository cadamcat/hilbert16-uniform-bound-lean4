import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
/-! # Retaining the names and positions of a prepared calculation -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft Hilbert16.FlagSequences Hilbert16.LocalElimination
open scoped Topology

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

def ScheduledPreparedEndpoint.field (E : ScheduledPreparedEndpoint source) := E.slots 0

/-- The selected insertion identifies the old scale, ordinary, free
and scalar names. The old dependent nodes use the original triangular
coefficients. Source: `02-flags.tex:94–130`; `04-calculus.tex:1107–1137`. -/
structure ScheduledPreparedRetention (E D : ScheduledPreparedEndpoint source) where
  node : Fin E.m ↪o Fin D.m
  free : Fin E.k ↪o Fin D.k
  ordinary : Fin E.n ↪ Fin D.n
  slot : Fin (E.d + 1) ↪o Fin (D.d + 1)
  zero : slot 0 = 0
  base : ∀ i, D.b (ordinary i) = E.b i
  original : ∀ i, node (E.chain.rootMap.oldNode i) = D.chain.rootMap.oldNode i
  originalFree : ∀ i, free (E.oldFree i) = D.oldFree i
  freeNode : ∀ i, node (E.F.freeNode i) = D.F.freeNode (free i)
  dependent : ∀ i, i ∉ range E.F.freeNode → node i ∉ range D.F.freeNode
  coefficients : ∀ i, i ∉ range E.F.freeNode → ∀ j,
    D.F.coefficient (node i) (node j) = E.F.coefficient i j
  unused : ∀ i, i ∉ range E.F.freeNode → ∀ j, j ∉ range node → D.F.coefficient (node i) j = 0

namespace ScheduledPreparedRetention

variable {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)

def project {𝕜 : Type} (x : Fin (D.n + D.k) → 𝕜) : Fin (E.n + E.k) → 𝕜 :=
  Fin.append (fun i => x (Fin.castAdd D.k (p.ordinary i))) (fun j => x (Fin.natAdd D.n (p.free j)))

def raise (f : PacketFormula (E.d + 1) E.n E.m E.k) : PacketFormula (D.d + 1) D.n D.m D.k :=
  f.map p.slot p.ordinary p.free (extendScaleCoefficient p.node)

def coefficientPullback : ComplexOrdinaryGerm E.b →+* ComplexOrdinaryGerm D.b :=
  let map : Space D.n →L[ℝ] Space E.n := coordinateSelector p.ordinary
  ComplexOrdinaryGerm.pullback map (map.analyticAt D.b) (funext p.base)

/-- Old terminal germs are pulled back and no coefficients are inserted
at exponents outside the retained image. Source: `04-calculus.tex:1107–1137`. -/
def RetainsArray (old : PairedArray E.m E.n E.b) (new : PairedArray D.m D.n D.b) : Prop :=
  (∀ sign ν, (new sign).coeff (raiseExponent p.node ν) = p.coefficientPullback ((old sign).coeff ν)) ∧
  ∀ sign ν, ν ∉ range (raiseExponent p.node) → (new sign).coeff ν = 0

def arrays (i : Fin (E.d + 1)) : Prop :=
  p.RetainsArray (E.slots i).core.tree.array (D.slots (p.slot i)).core.tree.array

def BackgroundArrays : Prop :=
  ∀ i ∉ range E.F.freeNode,
    p.RetainsArray (E.field.core.backgroundAtlas i).tree.array
      (D.field.core.backgroundAtlas (p.node i)).tree.array

/-- At exponent zero the two signed arrays read the same ordinary
limiting germ under the retained projection.
Source: `04-calculus.tex:197–209,561–586,1121–1133`. -/
def zeroCoefficients (i : Fin (E.d + 1)) : Prop :=
  ∀ sign, ((D.slots (p.slot i)).core.tree.array sign).coeff 0 =
    p.coefficientPullback (((E.slots i).core.tree.array sign).coeff 0)

/-- The stage's real identities hold on the same pair of actual
admissible rooms as the fixed chronological comparison. -/
structure AtPoint (x : Space (D.n + D.k)) : Prop where
  target : x ∈ D.field.core.realDomain
  original : p.project x ∈ E.field.core.realDomain
  map : D.chain.rootMap.map x = E.chain.rootMap.map (p.project x)
  scale : ∀ i, D.field.scale x (p.node i) = E.field.scale (p.project x) i
  value : ∀ i, (D.slots (p.slot i)).value x = (E.slots i).value (p.project x)

/-- The chosen pair of stages is tested on its common anchored room
and on the selected reference clock.
Source: `04-calculus.tex:1121–1135`; `05-elimination.tex:35–48,256–262`. -/
structure SameStage (sub : ℕ → ℕ) (compare : Fin (E.d + 1) → Prop := p.arrays) : Prop where
  strict : StrictMono sub
  anchors : ∀ᶠ a in atTop, p.project (D.anchors.point a) = E.anchors.point (sub a)
  clock : ∀ᶠ a in atTop, D.chain.index a = E.chain.index (sub a)
  common : ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
    ∀ x, dist (D.field.ordinaryInput x) D.b < r →
      dist (D.field.freeInput x) (D.field.freeInput (D.anchors.point a)) < ε → p.AtPoint x
  arrays : ∀ i, compare i

/-- Passive inserted ordinary parameters precede the old physical
ordinary block. Source: `04-calculus.tex:1121–1133`. -/
def Passive : Prop :=
  (∀ i, (p.ordinary i).val = (D.n - E.n) + i.val) ∧ ∀ j, j ∉ range p.ordinary → D.b j = 0

def sameInsertion {E' D' : ScheduledPreparedEndpoint source} (g : ScheduledPreparedRetention E' D') : Prop :=
  HEq g.node p.node ∧ HEq g.free p.free ∧ g.Passive ∧ D'.n - E'.n = D.n - E.n

/-- Match actual instruction syntax and retained indices at a paired
position. Source: `04-calculus.tex:1121–1135`; `05-elimination.tex:256–269`. -/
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

/-- At each matched pair of prefixes, compare the selected slots
on that pair's own retained coordinate maps.
Source: `04-calculus.tex:1121–1133`. -/
abbrev SlotComparison (source : RootCertificate P A) :=
  (U W : ScheduledPreparedEndpoint source) → ScheduledPreparedRetention U W → Fin (U.d + 1) → Prop

end ScheduledPreparedRetention

end Hilbert16.CleanRoom
