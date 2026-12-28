import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealTrialInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
/-!
# Actual old packet evaluations on interpolated trial inputs

Finite lower-jet interpolation supplies ordinary input functions. The old
chart must also realize those functions with their prescribed local lifted
germs. This access condition retains actual controlled families and full
packet evaluations; it is separate from estimates on evaluations already
supplied by a finite packet request.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

def packetRealSourcePath {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (u : ℝ) : Space (n + k) :=
  Fin.append (T.ordinary.real_reference u) (fun j => (Complex.exp (T.path.freeLog u j)).re)

/-- Prescribed actual old equation germs at trial inputs. No new root
equation, Jacobian bound or equality between two candidate roots occurs in
these data. Source: 04-calculus.tex:795–855. -/
structure OldTrialGerms {R : PacketRequest m n k b} {ι : Type}
    (P : OrdinaryImplicitProblem Tag F n q b root)
    (A : ControlledPacketTests F b R ι) (points : ι → ℂ) (target : ι → ComplexSpace q) where
  sign : ι → Bool
  band : ι → Fin m
  lift : ι → Tag
  source_room : ∀ j, points j ∈ ((A.test j).geometry.room (sign j) (band j)).domain
  anchor : ∀ j, (A.test j).workingAnchor ≤ (points j).re
  ready : ∀ j, A.threshold.Ready (A.test j).path (points j).re
  representative : ∀ j i, RepresentativeAt
    ((P.equation i).raw (sign j) ⟨(band j).castSucc, 0⟩) (lift j)
    (ordinaryGraphInput ((A.test j).input (points j)) (target j))

/-- Actual planned evaluations of every old equation at the trial input
functions. Each equation retains its own finite plan and full controlled
family; all families have the same independent functions and sample lift.
Source: 04-calculus.tex:795–855. -/
structure OldTrialEvaluations {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {points : ι → ℂ} {target : ι → ComplexSpace q}
    (G : OldTrialGerms P A points target)
    (oldRequest : PacketRequest m (n + q) k (Fin.append b root))
    (unknown : ι → ℂ → ComplexSpace q) where
  family : ∀ i, ControlledPacketTests F (Fin.append b root)
    ((P.data i).plan oldRequest).working ι
  evaluation : ∀ i j, PacketEvaluation (P.equation i) ((family i).test j)
  covers : ∀ i, (family i).Covers ((P.data i).plan oldRequest).comparisons
  freeLog : ∀ i j, ((family i).test j).path.freeLog = (A.test j).path.freeLog
  input : ∀ i j z, ((family i).test j).input z =
    ordinaryGraphInput ((A.test j).input z) (unknown j z)
  target : ∀ j, unknown j (points j) = target j
  sample_room : ∀ i j,
    points j ∈ (((family i).test j).geometry.room (G.sign j) (G.band j)).domain
  sample_anchor : ∀ i j, ((family i).test j).workingAnchor ≤ (points j).re
  sample_ready : ∀ i j, (family i).threshold.Ready ((family i).test j).path (points j).re
  sample_lift : ∀ i j, (evaluation i j).lift (G.sign j) (G.band j) = G.lift j
  sample_domain : ∀ i j,
    points j ∈ (evaluation i j).domain (G.sign j) ⟨(G.band j).castSucc, 0⟩

/-- Finite old-trial preparation. The source order and working request
are fixed before the controlled family and the later trial targets.
Actual original germs and evaluations are supplied by
OldChartTrialConstruction, after its common far threshold is chosen.
Source: 04-calculus.tex:663–694,795–869. -/
structure OldChartTrialAccess (P : OrdinaryImplicitProblem Tag F n q b root)
    (R₀ : RealRegularImplicitProblem (n + k) q) (B : RealOrdinaryBranch R₀) where
  previousOrder : ℕ
  equation_order : ∀ i, (P.data i).coherenceOrder ≤ previousOrder
  prepare : (R : PacketRequest m n k b) → PacketRequest m (n + q) k (Fin.append b root) →
    OrdinaryInterpolationRequest q R₀.root → QuantitativePacketPlan R
  prepared_order : ∀ R O Q, previousOrder ≤ (prepare R O Q).working.jetOrder

/-- The prescribed old representative and the chosen evaluation have the
same actual value at exactly the original trial input.
Source: 04-calculus.tex:847–855. -/
theorem OldTrialEvaluations.sample_value {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {points : ι → ℂ} {target : ι → ComplexSpace q}
    {G : OldTrialGerms P A points target}
    {O : PacketRequest m (n + q) k (Fin.append b root)}
    {unknown : ι → ℂ → ComplexSpace q} (V : OldTrialEvaluations G O unknown) (i : Fin q) (j : ι) :
    ((V.evaluation i j).raw (G.sign j) ⟨(G.band j).castSucc, 0⟩).jet [] (points j) =
      (G.representative j i).value := by
  obtain ⟨W, r, _, hpoint, hlift, hrep⟩ :=
    ((V.evaluation i j).raw (G.sign j) ⟨(G.band j).castSucc, 0⟩).locally_represented
      (points j) (V.sample_domain i j)
  have h := hrep (points j) ⟨hpoint, V.sample_domain i j⟩
  have hinput : ((V.family i).test j).input (points j) =
      ordinaryGraphInput ((A.test j).input (points j)) (target j) := by
    rw [V.input, V.target]
  rw [hinput] at h
  have htag := hlift.trans ((V.evaluation i j).raw_lift (G.sign j) (G.band j) 0)
  calc
    _ = _ := h.2 []
    _ = _ := ((P.equation i).raw (G.sign j) ⟨(G.band j).castSucc, 0⟩).overlap _ _
      (htag.trans ((V.sample_lift i j).trans (G.representative j i).same_lift.symm))
      ⟨h.1, (G.representative j i).contains⟩

#print axioms OldTrialEvaluations.sample_value

end Hilbert16.Blueprint
