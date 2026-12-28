import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonReplay
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.TaylorReplay
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.ZeroExit
import Hilbert16.Retest.FormalArray
/-! # The two induction parameters of simultaneous elimination

The outer parameter counts ordinary inputs. The inner parameter
is the order of the first nonzero homogeneous Taylor term of the
ordinary leading germ of the distinguished slot.
Source: `05-elimination.tex:618–728,790–816,1016–1026`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

inductive Mode where
  | zeros
  | visible (δ : NumericalWidth)
  | coarse (δ : NumericalWidth)

def asks (X : Endpoint source) (i : Fin (X.d+1)) : Mode → Prop
  | .zeros => ∀ a, X.samples i a = 0
  | .visible δ => Visible δ (X.samples i)
  | .coarse δ => FloorNegligible δ (X.samples i)

def answer (X : Endpoint source) (i : Fin (X.d+1)) : Mode → Prop
  | .zeros => ExactOutput X i
  | .visible _ => VisibleOutput X i
  | .coarse δ => CoarseOutput X i δ

def leadingOrder (X : Endpoint source) (i : Fin (X.d+1)) (r : ℕ) : Prop :=
  ∃ (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (g : Space X.n → ℝ) (an : AnalyticAt ℝ g X.b),
    (∀ sign, ((X.slots i).core.tree.array sign).coeff (X.firstExponent i nz) =
      realCoefficientGerm g an) ∧
    (∀ p < r, ∀ v, iteratedFDeriv ℝ p g X.b (fun _ => v) = 0) ∧
    ∃ v, iteratedFDeriv ℝ r g X.b (fun _ => v) ≠ 0

def active (X : Endpoint source) (i : Fin (X.d+1)) (mode : Mode) (r : ℕ) : Prop :=
  asks X i mode ∧ 0 < r ∧ leadingOrder X i r ∧ ¬ X.UnitAt i ∧
    ∀ δ, mode = .coarse δ → ∀ nz, ¬ FloorNegligible δ (X.leadingSize i nz)

def atOrder (source : RootCertificate P A) (d r : ℕ) : Prop :=
  ∀ (X : Endpoint source), X.n = d → ∀ i mode, active X i mode r → answer X i mode

def available (origin : RootCertificate P A) : Prop :=
  Packages.FormulaPacketClosure origin.prepared ∧
  Retests origin.prepared ∧
  Packages.EliminationLift origin ∧ Packages.EliminationCommonDomain origin

/-- Select the first nonzero homogeneous term at a nonunit.
Source: `05-elimination.tex:687–719`. -/
def FirstTerm (source : RootCertificate P A) : Prop :=
  Packages.FormulaPacketClosure source → ∀ (X : Endpoint source) i,
    ¬ (X.slots i).core.tree.array.IsZero → ¬ X.UnitAt i → ∃ r, 0 < r ∧ leadingOrder X i r

/-- A nonzero limiting unit is bounded away from zero. In the
negligible case the original divisor is then negligible.
Source: `05-elimination.tex:691–705`. -/
def UnitFloor (source : RootCertificate P A) : Prop :=
  ∀ (X : Endpoint source) i (δ : NumericalWidth), X.UnitAt i →
    FloorNegligible δ (X.samples i) → ∀ nz, FloorNegligible δ (X.leadingSize i nz)

/-- At order one use the zero section in exact mode.
Source: `05-elimination.tex:710–728`. -/
def SimpleZero (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i,
    active X i .zeros 1 → ExactOutput X i

/-- Promote the visible derivative coordinate.
Source: `05-elimination.tex:710–728`. -/
def SimpleVisible (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i δ,
    active X i (.visible δ) 1 → VisibleOutput X i

/-- The order-one thickness exponent precedes the accuracy.
Source: `05-elimination.tex:682–685,723–728`. -/
def SimpleThickness (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i δ,
    active X i (.coarse δ) 1 → CoarseOutput X i δ

end Hilbert16.CleanRoom.InductionCases
