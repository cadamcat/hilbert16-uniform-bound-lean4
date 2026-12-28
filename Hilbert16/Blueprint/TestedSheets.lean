import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Regular ordinary equations and tested local sheets

A tested sheet is a germ in independent coordinates. Its local representative
solves the selected lifted equations and has a regular, locally unique graph.
Finite real-jet agreement identifies that germ; later working Taylor orders
are allowed to increase without changing the coherence order.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- The independent ambient arguments before an ordinary graph is imposed. -/
def ordinaryGraphInput {n k q : ℕ} (y : ComplexSpace (n + k)) (x : ComplexSpace q) :
    ComplexSpace ((n + q) + k) :=
  Fin.append (Fin.append (fun j => y (Fin.castAdd k j)) x)
    (fun j => y (Fin.natAdd n j))

/-- Forget the solved ordinary state while retaining all old free inputs. -/
def eraseGraphState {n k q : ℕ} (x : Space ((n + q) + k)) : Space (n + k) :=
  Fin.append (fun j => x (Fin.castAdd k (Fin.castAdd q j)))
    (fun j => x (Fin.natAdd (n + q) j))

/-- The square positive equation and its selected regular ordinary limiting
root. Source: 04-calculus.tex:210–220,675–687. -/
structure OrdinaryImplicitProblem (Tag : Type) {m k : ℕ} (F : FlagSignature m k)
    (n q : ℕ) (b : Space n) (root : Space q) where
  equation : Fin q → PacketCore Tag F (n + q) (Fin.append b root)
  data : ∀ i, PacketData (equation i)
  positive : ∀ i, (equation i).tree.array.IsPositive
  limitingEquation : Space (n + q) → Space q
  limiting_analytic : AnalyticAt ℝ limitingEquation (Fin.append b root)
  zero_coefficient : ∀ i sign,
    ComplexOrdinaryGerm.ofFun (fun y => (limitingEquation y i : ℂ))
      (((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).analyticAt _).comp
        (((ContinuousLinearMap.proj i : Space q →L[ℝ] ℝ).analyticAt _).comp limiting_analytic)) = ((equation i).tree.array sign).coeff 0
  limiting_zero : limitingEquation (Fin.append b root) = 0
  limiting_regular : Function.Bijective
    (fderiv ℝ (fun x => limitingEquation (Fin.append b x)) root)

/-- An actual local graph for one band and one selected primitive lift.
There is no global single-valuedness requirement on different path histories.
Source: 04-calculus.tex:894–925,998–1004. -/
structure TestedSheet {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k}
    {b : Space n} {root : Space q} (P : OrdinaryImplicitProblem Tag F n q b root)
    (sign : Bool) (band : Fin m) (point : ComplexSpace (n + k)) where
  lift : Tag
  domain : Set (ComplexSpace (n + k))
  domain_open : IsOpen domain
  contains : point ∈ domain
  graph : ComplexSpace (n + k) → ComplexSpace q
  /-- Smooth band sheets; holomorphicity of the first band is required separately.
  Source: 04-calculus.tex:223–228,889–925,998–1004. -/
  graph_smooth : ContDiffOn ℝ (⊤ : ℕ∞) graph domain
  root_holomorphic : band.val = 0 → AnalyticOnNhd ℂ graph domain
  equationRepresentative : ∀ i,
    ((P.equation i).raw sign ⟨band.castSucc, 0⟩).Representative
  equation_lift : ∀ i,
    ((P.equation i).raw sign ⟨band.castSucc, 0⟩).tag (equationRepresentative i) = lift
  ambient : Set (ComplexSpace (n + k) × ComplexSpace q)
  ambient_open : IsOpen ambient
  graph_room : ∀ y ∈ domain, (y, graph y) ∈ ambient
  equation_room : ∀ y x, (y, x) ∈ ambient → ∀ i,
    ordinaryGraphInput y x ∈
      ((P.equation i).raw sign ⟨band.castSucc, 0⟩).domain (equationRepresentative i)
  exact_equation : ∀ y ∈ domain, ∀ i,
    ((P.equation i).raw sign ⟨band.castSucc, 0⟩).value (equationRepresentative i)
      (ordinaryGraphInput y (graph y)) = 0
  graph_regular : ∀ y ∈ domain, Function.Bijective
    (fderiv ℝ (fun x => fun i =>
      ((P.equation i).raw sign ⟨band.castSucc, 0⟩).value (equationRepresentative i)
        (ordinaryGraphInput y x)) (graph y))
  unique : ∀ y x, y ∈ domain → (y, x) ∈ ambient →
    (∀ i, ((P.equation i).raw sign ⟨band.castSucc, 0⟩).value (equationRepresentative i)
      (ordinaryGraphInput y x) = 0) → x = graph y
  retained_independence : ∀ y z, y ∈ domain → z ∈ domain →
    (∀ i : Fin n, y (Fin.castAdd k i) = z (Fin.castAdd k i)) →
    (∀ i : Fin k, band ≤ F.freeNode i →
      y (Fin.natAdd n i) = z (Fin.natAdd n i)) → graph y = graph z

/-- Equality of the intrinsic local sheet, at one common independent input. -/
def TestedSheet.SameGerm {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k}
    {b : Space n} {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
    {sign : Bool} {band : Fin m} {x y : ComplexSpace (n + k)}
    (S : TestedSheet P sign band x) (T : TestedSheet P sign band y) : Prop :=
  x = y ∧ S.graph =ᶠ[𝓝 x] T.graph

/-- An actual real branch, before any complex trial tube is constructed. -/
structure RealImplicitBranch {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k}
    {b : Space n} {root : Space q} (P : OrdinaryImplicitProblem Tag F n q b root) where
  domain : Set (Space (n + k))
  domain_open : IsOpen domain
  value : Space (n + k) → Space q
  analytic : AnalyticOnNhd ℝ value domain
  lift : Space (n + k) → Tag
  firstBand : Fin m
  firstBand_zero : firstBand.val = 0
  selected : ∀ y ∈ domain, ∃ S : TestedSheet P true firstBand (fun j => (y j : ℂ)),
    S.lift = lift y ∧ S.graph (fun j => (y j : ℂ)) = fun i => (value y i : ℂ)

  coverage : ∀ (i : Fin q) (R : PacketRequest m (n + q) k (Fin.append b root)),
    ∃ R' : PacketRequest m (n + q) k (Fin.append b root), R.Refines R' ∧
    ∀ targets : PacketTargets (P.equation i) R',
      (∀ j a, targets.point a ∈ (P.equation j).realDomain) →
      (∀ a j, targets.point a (Fin.castAdd k (Fin.natAdd n j)) = root j) →
        ∀ᶠ a in atTop, eraseGraphState (targets.point a) ∈ domain

/-- Taylor center of the actual composite real branch on a test. -/
def branchTaylor {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (branch : Space (n + k) → Space q)
    (T : PacketTest F n b R) (N : ℕ) (z : ℂ) : ComplexSpace q :=
  fun i => realTaylor N (fun u =>
    (branch (Fin.append (T.ordinary.real_reference u)
      (fun j => (Complex.exp (T.path.freeLog u j)).re)) i : ℂ)) z.re z.im

/-- Membership in a fixed broad comparison tube is a numerical condition,
not a choice of a path-parametrized sheet. Source: 04-calculus.tex:825–939. -/
def InComparisonTube {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k}
    {b : Space n} {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
    {R : PacketRequest m n k b} (branch : Space (n + k) → Space q)
    (T : PacketTest F n b R) (sign : Bool) (band : Fin m) (z : ℂ)
    (S : TestedSheet P sign band (T.input z)) (order : ℕ) (C : ℝ) : Prop :=
  ‖S.graph (T.input z) - branchTaylor branch T (order - 1) z‖ ≤ C * |z.im| ^ order

/-- One fixed finite chart stack has a coherence order chosen before later
working Taylor accuracies and derivative budgets. Primitive lifts are retained
explicitly, and equality is of germs in independent coordinates.
Source: 04-calculus.tex:223–241,663–694,927–939. -/
structure SheetCoherence {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k}
    {b : Space n} {root : Space q} (P : OrdinaryImplicitProblem Tag F n q b root)
    (branch : Space (n + k) → Space q) where
  previousOrder : ℕ
  order : ℕ
  tubeOrder : ℕ
  tubeOrder_positive : 0 < tubeOrder
  interpolation_room : previousOrder + 2 < tubeOrder
  order_covers_tube : tubeOrder ≤ order
  plan : ∀ R : PacketRequest m n k b, QuantitativePacketPlan R
  coherence : ∀ (R R' : PacketRequest m n k b) (ι ι' : Type)
    (A : ControlledPacketTests F b (plan R).working ι)
    (A' : ControlledPacketTests F b (plan R').working ι'),
    A.Covers (plan R).comparisons → A'.Covers (plan R').comparisons →
    ∃ (H H' : RateThreshold m) (C : ℝ), 0 < C ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ e ∈ H'.comparisons, ∃ t ∈ A'.threshold.comparisons, e.1 = t.1) ∧
      ∀ i i' sign band z
        (S : TestedSheet P sign band ((A.test i).input z))
        (S' : TestedSheet P sign band ((A'.test i').input z)),
      order ≤ (plan R).working.jetOrder → order ≤ (plan R').working.jetOrder →
      TestsJetEquivalent order (A.test i) (A'.test i') z → S.lift = S'.lift →
      z ∈ ((A.test i).geometry.room sign band).domain →
      z ∈ ((A'.test i').geometry.room sign band).domain →
      H.Ready (A.test i).path z.re → H'.Ready (A'.test i').path z.re →
      InComparisonTube branch (A.test i) sign band z S tubeOrder C →
      InComparisonTube branch (A'.test i') sign band z S' tubeOrder C → S.SameGerm S'

end Hilbert16.Blueprint
