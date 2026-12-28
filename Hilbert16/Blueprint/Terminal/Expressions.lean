import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
/-!
# Finite expressions in independent terminal kernels

Primitive calls retain their original independent argument slots. Ambient
derivatives are formed before substituting those slots. Ordinary analytic
operations carry a fixed larger argument box.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- A fixed positive state tube remains in the analytic field domain for
all admitted independent arguments and normalized real times.
Source: 10-terminal.tex:964–1036. -/
def UniformKernelStateRoom {a : ℕ} (K : ScalarKernel a) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ p ∈ K.domain, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℝ,
    |z - K.solution p t| < r → (p, t, z) ∈ K.stateDomain

/-- Strict profile and state bounds on the chosen independent domain. The
radii precede every sequence and every derivative request. Together with the
certificate's strict parameter bounds and its larger analytic field box,
they leave a working range between the admitted closed range and that box.
Structural clock, rate and divisor margins are not closed here.
Source: 10-terminal.tex:973–1005,1011–1029. -/
def PrimitiveCertificate.WorkingRoom {a : ℕ} {K : ScalarKernel a}
    (model : PrimitiveCertificate K) : Prop :=
  match model with
  | .additiveA S C =>
      ∃ ρ r : ℝ, 0 < ρ ∧ ρ < S.profileRadius ∧ 0 < r ∧ r < S.stateRadius ∧
        ∀ x ∈ K.domain, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          let (q, Q, _, χ, _, _) := C.layout x
          let w := q + t * (C.outerEndpoint x - q)
          ‖slowProfiles S.slow q Q w χ‖ ≤ ρ ∧ |K.solution x t| ≤ r
  | .additiveB S C =>
      ∃ ρ r : ℝ, 0 < ρ ∧ ρ < S.profileRadius ∧ 0 < r ∧ r < S.stateRadius ∧
        ∀ x ∈ K.domain, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          let (q, Q, δ, χ, e, d, _, _) := C.layout x
          let w := q + t * (C.outerEndpoint x - q)
          ‖slowProfiles S.slow q Q w χ‖ ≤ ρ ∧
            ‖additiveLeftProfiles S.left S.leftPower q δ w e‖ ≤ ρ ∧
            ‖additiveRightProfiles S.right S.rightPower q Q δ w d‖ ≤ ρ ∧
            |K.solution x t - S.stateCenter| ≤ r
  | .layer S C =>
      ∃ ρ r : ℝ, 0 < ρ ∧ ρ < S.profileRadius ∧ 0 < r ∧ r < S.base.stateBound ∧
        ∀ x ∈ K.domain, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          let (q, e, d, _, _) := C.layout x
          ‖layerProfiles S.left q t e‖ ≤ ρ ∧
            ‖layerProfiles S.right q (1 - t) d‖ ≤ ρ ∧
            |K.solution x t - S.base.stateCenter| ≤ r
  | .stable S _ =>
      ∃ r : ℝ, 0 < r ∧ r < S.stateRadius ∧
        ∀ x ∈ K.domain, ∀ t ∈ Set.Icc (0 : ℝ) 1, |K.solution x t| ≤ r
  | .mixed S C =>
      ∃ ρ r : ℝ, 0 < ρ ∧ ρ < S.profileRadius ∧ 0 < r ∧ r < S.stateRadius ∧
        ∀ x ∈ K.domain, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          let (L, W, e, d, _, _) := C.layout x
          ‖mixedProfiles S.left L W t e‖ ≤ ρ ∧
            ‖mixedProfiles S.right L W (1 - t) d‖ ≤ ρ ∧
            |K.solution x t - S.stateCenter| ≤ r

/-- An admitted primitive includes its actual normal-form certificate and
the canonical packet and retest constructions for that same kernel, with
strict working room retained from the choice of its independent domain.
Source: 10-terminal.tex:9–49,846–946. -/
structure AdmittedPrimitive (a : ℕ) where
  kernel : ScalarKernel a
  model : PrimitiveCertificate kernel
  library : RetestablePrimitiveLibrary model
  state_room : UniformKernelStateRoom kernel
  /-- Room on the same kernel, certificate and admitted independent domain.
  Source: 10-terminal.tex:973–991. -/
  working_room : model.WorkingRoom

/-- The old independent kernel arguments are selected from the retained
ambient coordinates, including all clocks and exogenous field arguments. -/
structure PrimitiveCall (D : ℕ) where
  argumentCount : ℕ
  primitive : AdmittedPrimitive argumentCount
  slot : Fin argumentCount ↪ Fin D

def PrimitiveCall.arguments {D : ℕ} (P : PrimitiveCall D) (x : Space D) :
    Space P.argumentCount := fun j => x (P.slot j)

/-- Bounded analytic evaluation is restricted to a fixed smaller box, whose
closure has room in the analytic extension domain.
Source: 10-terminal.tex:64–80,846–946. -/
structure BoundedAnalyticOperation (a : ℕ) where
  center : Space a
  radius : ℝ
  radius_positive : 0 < radius
  value : Space a → ℝ
  analytic : AnalyticOnNhd ℝ value (Metric.ball center (2 * radius))

/-- A finite construction contains no unbounded analytic evaluation other
than its named primitive calls, fixed affine exponentials and rational powers.
Source: 11-counting.tex:315–430,551–608,611–666. -/
inductive TerminalExpression {D calls : ℕ} (P : Fin calls → PrimitiveCall D) where
  | constant (c : ℝ)
  | coordinate (j : Fin D)
  | primitive (j : Fin calls) (word : List (Fin (P j).argumentCount))
  | affineExponential (constant : ℝ) (coefficient : Space D)
  | rationalPower (j : Fin D) (exponent : ℚ)
  | add (f g : TerminalExpression P)
  | mul (f g : TerminalExpression P)
  | inv (f : TerminalExpression P)
  | analytic (a : ℕ) (op : BoundedAnalyticOperation a)
      (arguments : Fin a → TerminalExpression P)

namespace TerminalExpression

variable {D calls : ℕ} {P : Fin calls → PrimitiveCall D}

def eval : TerminalExpression P → Space D → ℝ
  | .constant c => fun _ => c
  | .coordinate j => fun x => x j
  | .primitive j word => fun x => independentJet word (P j).primitive.kernel.transfer
      ((P j).arguments x)
  | .affineExponential c a => fun x => Real.exp (c + ∑ j, a j * x j)
  | .rationalPower j q => fun x => Real.rpow (x j) (q : ℝ)
  | .add f g => fun x => eval f x + eval g x
  | .mul f g => fun x => eval f x * eval g x
  | .inv f => fun x => (eval f x)⁻¹
  | .analytic _ op args => fun x => op.value (fun j => eval (args j) x)

def RegularAt : TerminalExpression P → Space D → Prop
  | .constant _ => fun _ => True
  | .coordinate _ => fun _ => True
  | .primitive j _ => fun x => (P j).arguments x ∈ (P j).primitive.kernel.domain
  | .affineExponential _ _ => fun _ => True
  | .rationalPower j _ => fun x => 0 < x j
  | .add f g => fun x => RegularAt f x ∧ RegularAt g x
  | .mul f g => fun x => RegularAt f x ∧ RegularAt g x
  | .inv f => fun x => RegularAt f x ∧ eval f x ≠ 0
  | .analytic _ op args => fun x => (∀ j, RegularAt (args j) x) ∧
      (fun j => eval (args j) x) ∈ Metric.ball op.center op.radius

end TerminalExpression

/-- Actual equations and margins of one open system are fixed finite
terminal expressions. No parameter or added graph coordinate is forgotten.
Source: 11-counting.tex:315–430,551–666. -/
structure TerminalSystem {a n m : ℕ} (S : OpenSystem a n m) where
  callCount : ℕ
  call : Fin callCount → PrimitiveCall (a + n)
  equation : Fin m → TerminalExpression call
  margin : Fin S.marginCount → TerminalExpression call
  equation_identity : ∀ x ∈ S.domain, S.equation x = fun j => (equation j).eval x
  margin_identity : ∀ x ∈ S.domain, ∀ j, S.margin j x = (margin j).eval x
  equation_regular : ∀ x ∈ S.domain, ∀ j, (equation j).RegularAt x
  margin_regular : ∀ x ∈ S.domain, ∀ j, (margin j).RegularAt x

end Hilbert16.Blueprint
