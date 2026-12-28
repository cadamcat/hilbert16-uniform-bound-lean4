import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The ordered analytic calls of a finite formula -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- A call retains the actual function and its open domain along
with the operand syntax on the chart before the operation.
Source: `04-calculus.tex:206–209`, `05-elimination.tex:473–493`. -/
structure AnalyticCall (d n m k : ℕ) where
  arity : ℕ
  eval : ComplexSpace arity → ℂ
  room : Set (ComplexSpace arity)
  args : Fin arity → PacketFormula d n m k

/-- Read children in operand order, before their parent. Distinct
occurrences of the same function remain distinct positions. -/
def PacketFormula.calls : PacketFormula d n m k → List (AnalyticCall d n m k)
  | .base _ | .ordinary _ | .const _ | .monomial _ => []
  | .add f g | .mul f g => f.calls ++ g.calls
  | .deriv _ f | .freeDeriv _ f => f.calls
  | .analytic s G U fs =>
      (List.ofFn fun i => (fs i).calls).flatten ++ [⟨s,G,U,fs⟩]

/-- Fixed data of an analytic argument throughout an accuracy
family, including both signed limiting germs on the ordinary
chart. Source: `05-elimination.tex:408–418,475–493,660–668`. -/
structure AnalyticProfile where
  n : ℕ
  b : Space n
  arity : ℕ
  germs : Fin arity → Bool → ComplexOrdinaryGerm b

structure AnalyticSite (source : RootCertificate P A) where
  before : Endpoint source
  call : AnalyticCall (before.d + 1) before.n before.m before.k

namespace AnalyticSite

variable (s : AnalyticSite source)

def profile : Option AnalyticProfile :=
  (PacketFormula.collect (fun i => s.before.history.packet (s.call.args i))).map fun Z =>
    ⟨s.before.n, s.before.b, s.call.arity,
      fun i sign => ((Z i).core.tree.array sign).coeff 0⟩

/-- An identity wrapper can be inserted or deleted without
changing the list of required argument germs. The call itself
must still have an ordinary room whenever it occurs. -/
def identityCall : Prop :=
  s.call.arity = 1 ∧ ∃ j : Fin s.call.arity, EqOn s.call.eval (fun z => z j) s.call.room

/-- Each limiting argument tuple of this structural stage is
realized by an actual call, and every nonidentity call has one
of those tuples. The finite formula may change the operations,
repeat or reorder terms, and restrict their domains. The replay
of a particular member still compares its actual operations in
order. Source: `05-elimination.tex:408–423,452–493,660–668`. -/
def signatures (l : List (AnalyticSite source)) (required : List AnalyticProfile) : Prop :=
  (∀ a ∈ required, ∃ k : Fin l.length, (l.get k).profile = some a) ∧
  ∀ s ∈ l, s.identityCall ∨ ∃ a ∈ required, s.profile = some a

def values (x : Space (s.before.n + s.before.k)) : ComplexSpace s.call.arity :=
  fun i => (s.before.history.value (s.call.args i) x : ℂ)

/-- Membership and spare room are required on a fixed ordinary
ball at the selected free inputs, before the next solve. It is
permitted to shrink this ball when the finite formula changes.
Source: `05-elimination.tex:439–493`. -/
def ordinaryRoom : Prop :=
  ∃ r ε K : ℝ, 0 < r ∧ 0 < ε ∧ 0 < K ∧
  ∀ᶠ a in atTop, ∀ x : Space (s.before.n + s.before.k),
    dist (s.before.field.ordinaryInput x) s.before.b < r →
    s.before.field.freeInput x = s.before.field.freeInput (s.before.anchors.point a) →
    x ∈ s.before.field.core.realDomain ∧ ball (s.values x) ε ⊆ s.call.room ∧
    ∀ i, ∃ ok : (s.before.history.packet (s.call.args i)).isSome,
      let Q := (s.before.history.packet (s.call.args i)).get ok
      x ∈ Q.core.realDomain ∧ Q.value x = s.before.history.value (s.call.args i) x ∧
      |Q.value x| ≤ K

end AnalyticSite

open Classical in
/-- The position fixes both the operands and the chart in which
they are evaluated. Non-storage steps have no analytic syntax. -/
def Position.sites {N : ℕ} (p : Position source N) : List (AnalyticSite source) :=
  if h : ∃ f : PacketFormula (p.before.d + 1) p.before.n p.before.m p.before.k,
      p.instruction = .absorb f then
    h.choose.calls.map (fun op => ⟨p.before,op⟩)
  else []

#print axioms Position.sites
#print axioms AnalyticSite.profile
#print axioms AnalyticSite.ordinaryRoom

end Hilbert16.CleanRoom
