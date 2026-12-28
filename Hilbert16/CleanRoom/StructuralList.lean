import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Structural data retained when Taylor depths vary

Read limiting arguments from the calculated expression packets and
regular equations from the selected slots of the implicit step.
Formulas stored between two coordinate changes do not constitute
further changes of coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- An ordered tuple of analytic ordinary germs. -/
structure GermTuple where
  n : ℕ
  b : Space n
  count : ℕ
  germs : Fin count → Bool → ComplexOrdinaryGerm b

def GermTuple.read {s : ℕ} (Y : Fin s → RealPacketField T F n b) : GermTuple :=
  ⟨n, b, s, fun i sign => ((Y i).core.tree.array sign).coeff 0⟩

namespace Position

variable {N : ℕ} (p : Position source N)

/-- The equation tuple is taken immediately before its solve.
Source: `05-elimination.tex:319–328,478–493,660–668`. -/
def equation (p : Position source N) (g : GermTuple) : Prop :=
  ∃ (l q : ℕ) (c : Space l) (r : Space q) (indices : Fin q → Fin (p.before.d + 1)),
    p.instruction = .solve c r indices ∧ g = GermTuple.read (p.before.slots ∘ indices)

open Classical in
def equationTuple (p : Position source N) : Option GermTuple :=
  if h : ∃ g, p.equation g then some h.choose else none

end Position

namespace Endpoint

/-- Prefix just before instruction `j`, with the endpoint used after
the last instruction. -/
def atStep (E : Endpoint source) (j : ℕ) : Endpoint source :=
  ((E.path[j]?).map Position.before).getD E

end Endpoint

namespace Segment

variable {X I E : Endpoint source} (C : Segment X I E)

def shape := C.changes.filterMap Change.shape

def boundary (j : ℕ) : ℕ :=
  I.instructions.length + ((C.changes.take j).flatMap Change.instructions).length

def stage (j : ℕ) : Endpoint source := E.atStep (C.boundary j)

def structuralIndex (j : ℕ) : ℕ := ((C.changes.take j).filterMap Change.shape).length

/-- Positions in one change, with the independent arguments of
its defining equation. -/
def inside (j : ℕ) : List (Position source (E.n + E.k)) :=
  (E.path.drop (C.boundary j)).take (C.boundary (j + 1) - C.boundary j)

/-- All instructions in this interval of the structural list,
in chronological order. This includes the scalar operations stored
before the corresponding change of variables. -/
def interval (a : ℕ) : List (Position source (E.n + E.k)) :=
  ((List.range C.changes.length).filter (fun j => C.structuralIndex j == a)).flatMap C.inside

def equations (a : ℕ) := (C.interval a).filterMap Position.equationTuple

def sites (a : ℕ) := (C.interval a).flatMap Position.sites

end Segment

/-- Fixed data of the family on the active augmented chart. In
particular, changing the width realization can change this data, but
changing the requested record accuracy cannot.
Source: `05-elimination.tex:403–435,649–673,970–982`. -/
structure PrefixData (I : Endpoint source) where
  shape : List (Shape I.m I.k)
  equations : ℕ → List GermTuple
  arguments : ℕ → List AnalyticProfile
  generators : Finset (Space I.m)
  powers : ℕ → Powers
  trial : ℕ → ℕ
  graphDerivative : ℕ → ℕ → ℕ
  regularInverse : ℕ → ℕ
  recordOrder : ℕ → List (Fin (I.n + I.k))
  exogenousOrder : ℕ → List (Fin (I.n + I.k))

/-- The two lists of limiting germs are calculated on the actual
packet history. The argument clause excludes failed computations.
Source: `05-elimination.tex:408–418,660–668`. -/
def PrefixData.agrees {X I E : Endpoint source} (D : PrefixData I) (C : Segment X I E) : Prop :=
  C.shape = D.shape ∧
  (∀ a, C.equations a = D.equations a) ∧
  (∀ a, AnalyticSite.signatures (C.sites a) (D.arguments a)) ∧
  (∀ a, ∀ site ∈ C.sites a, site.profile.isSome ∧ site.ordinaryRoom) ∧
  ∀ γ ∈ Factors.inventory I.F I.instructions C.changes, Factors.generated D.generators γ

end Hilbert16.CleanRoom
