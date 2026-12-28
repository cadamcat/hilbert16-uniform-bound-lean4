import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.GeometricLetter
import Hilbert16.Blueprint.Subdivision.Templates.GeometricTemplates
import Hilbert16.Blueprint.Subdivision.Templates.GeometricWordRepresentation
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Challenge
import Hilbert16.Graphs.FiniteJetGraphs
/-! # Independent transfer domains and nearby proposed endpoints -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

def leftEndpoint (e : Space 4) : Plane := (e 0, e 1)
def rightEndpoint (e : Space 4) : Plane := (e 2, e 3)
def endpointPair (x y : Plane) : Space 4 := ![x.1, x.2, y.1, y.2]

/-- An ordinary transfer has room at every boundary of its admitted bounded
argument box. Source: 10-terminal.tex:64–80,948–1036. -/
structure OrdinaryKernelExtension {a : ℕ} (K : ScalarKernel a) where
  bounded : Bornology.IsBounded K.domain
  domain : Set (Space a)
  domain_open : IsOpen domain
  closure_inside : closure K.domain ⊆ domain
  extension : Space a → ℝ
  analytic : AnalyticOnNhd ℝ extension domain
  identity : Set.EqOn extension K.transfer K.domain

inductive TerminalKernelCertificate {a : ℕ} (K : ScalarKernel a) where
  | ordinary (extension : OrdinaryKernelExtension K)
  | primitive (model : PrimitiveCertificate K) (library : RetestablePrimitiveLibrary model)
      (stateRoom : UniformKernelStateRoom K)

/-- A true local endpoint mismatch, computed from solutions of the original
polynomial field at independently proposed endpoints.
Source: 10-terminal.tex:764–844; 11-counting.tex:447–473. -/
structure EndpointFlowGerm (V : PolynomialVectorField) (e : Space 4) where
  room : Set (Space 4)
  room_open : IsOpen room
  contains : e ∈ room
  horizontalClock : Bool
  time : Space 4 → ℝ
  time_analytic : AnalyticOnNhd ℝ time room
  time_positive : ∀ x ∈ room, 0 < time x
  flow : Space 4 → ℝ → Plane
  initial : ∀ x ∈ room, flow x 0 = leftEndpoint x
  solution : ∀ x ∈ room, ∀ t ∈ Set.Icc (0 : ℝ) (time x),
    HasDerivAt (flow x) (V.toFun (flow x t)) t
  hitting : ∀ x ∈ room,
    physicalClock horizontalClock (flow x (time x)) = physicalClock horizontalClock (rightEndpoint x)
  transverse_hit : ∀ x ∈ room,
    physicalClock horizontalClock (V.toFun (flow x (time x))) ≠ 0
  endpoint_analytic : AnalyticOnNhd ℝ (fun x => flow x (time x)) room

def EndpointFlowGerm.mismatch {V : PolynomialVectorField} {e : Space 4}
    (G : EndpointFlowGerm V e) (x : Space 4) : ℝ :=
  physicalClock (!G.horizontalClock) (rightEndpoint x) -
    physicalClock (!G.horizontalClock) (G.flow x (G.time x))

/-- One finite terminal letter retains its own field-only parameter block.
Every endpoint-dependent normalization remains on its regular argument graph.
Source: 10-terminal.tex:9–49; 11-counting.tex:315–430. -/
structure TerminalLetter where
  parameterCount : ℕ
  argumentCount : ℕ
  parameter : PolynomialVectorField → Space parameterCount
  presentation : TerminalPresentation (parameterCount + 4) argumentCount
  certificate : TerminalKernelCertificate presentation.kernel
  expressionSystem : TerminalLetterSystem presentation

/-- Equality of mismatches on a whole neighborhood of independently proposed
endpoints. The factor is nonzero; no transfer equation is assumed here.
Source: 10-terminal.tex:764–844; 11-counting.tex:447–473. -/
structure TiedEndpointIdentity (L : TerminalLetter) (V : PolynomialVectorField)
    (e : Space 4) (G : EndpointFlowGerm V e) where
  room : Set (Space 4)
  room_open : IsOpen room
  contains : e ∈ room
  flow_room : room ⊆ G.room
  argument_room : ∀ x ∈ room, Fin.append (L.parameter V) x ∈ L.presentation.arguments.base
  factor : Space 4 → ℝ
  factor_analytic : AnalyticOnNhd ℝ factor room
  factor_nonzero : ∀ x ∈ room, factor x ≠ 0
  identity : ∀ x ∈ room,
    L.presentation.physicalMismatch (Fin.append (L.parameter V) x) = factor x * G.mismatch x

/-- A terminal representation of one actual physical subarc. The flow germ
is tied to that subarc before the endpoint identity is used.
Source: 10-terminal.tex:764–844. -/
structure TerminalSubarc (L : TerminalLetter) (V : PolynomialVectorField)
    (curve : ℝ → Plane) (start finish : ℝ) where
  flow : EndpointFlowGerm V (endpointPair (curve start) (curve finish))
  duration : flow.time (endpointPair (curve start) (curve finish)) = finish - start
  follows : ∀ t ∈ Set.Icc (0 : ℝ) (finish - start),
    flow.flow (endpointPair (curve start) (curve finish)) t = curve (start + t)
  tied : TiedEndpointIdentity L V (endpointPair (curve start) (curve finish)) flow

/-- A finite terminal catalog refines the geometric labels. Its completeness
selects actual terminal subarc representations, including physical connectors.
All parameter maps depend on the field alone.
Source: 10-terminal.tex:9–49; 11-counting.tex:249–313. -/
structure TerminalCatalog {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} (T : GeometricTemplates S) where
  count : ℕ
  letter : Fin count → TerminalLetter
  geometric : Fin count → GeometricLetter S.count
  complete : ∀ V, V.DegreeLE d → ∀ C, IsPeriodicOrbit V C → C ⊆ square →
    C ∉ T.exceptions V → ∃ w ∈ T.words, ∃ R : GeometricWordRepresentation S V C w,
      ∃ chosen : Fin w.length → Fin count,
        (∀ j, geometric (chosen j) = w.get j) ∧
        ∀ j, Nonempty (TerminalSubarc (letter (chosen j)) V R.curve
          (R.time j.castSucc) (R.time j.succ))

end Hilbert16.Blueprint
