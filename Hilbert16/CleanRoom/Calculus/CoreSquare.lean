import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RealIndependentJets
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.WideCore
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.Retest.FormalArray
import Hilbert16.TerminalModels.RealFactorCharts
/-! # A real square of packets without their packet data

The real estimates of a square of old equations read the packets, their common frame and the reality of
their central functions. They do not read the planned requests and the path supplies. A square with these
data alone has the same real equation, the same common domain and the same jets, on any common real room of
its packets.
Source: `04-calculus.tex:46–77,197–241,675–687,839–855,943–967`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.ImplicitRoots Hilbert16.TerminalModels
open scoped ContDiff Topology

/-- A packet with a real central function. -/
structure RealCore (Tag : Type) {m k : ℕ} (F : FlagSignature m k) (n : ℕ) (b : Space n) where
  core : PacketCore Tag F n b
  value : Space (n + k) → ℝ
  analytic : AnalyticOnNhd ℝ value core.realDomain
  actual : ∀ x (hx : x ∈ core.realDomain), (core.realCentral x hx).value = (value x : ℂ)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}

/-- The packets of a real square with one frame and one free room.
Source: `04-calculus.tex:210–220,675–687`. -/
structure CoreSquare (P : OrdinaryImplicitProblem Tag F n q b u) where
  context : PacketCore Tag F (n + q) (Fin.append b u)
  core : Fin q → PacketCore Tag F (n + q) (Fin.append b u)
  background : ∀ i, (core i).background = context.background
  logarithm : ∀ i, (core i).logarithm = context.logarithm
  lift : ∀ i, (core i).realLift = context.realLift
  free_domain : ∀ i, (core i).freeDomain = context.freeDomain
  atlas : ∀ i, (core i).toPacketAtlas = (P.equation i).toPacketAtlas
  real_values : ∀ i x, x ∈ (core i).realDomain → ((core i).realFunction x).im = 0

namespace CoreSquare

theorem coefficient_eq (S : CoreSquare P) (c : Fin q) :
    ((S.core c).coefficient true 0).value = ((P.equation c).coefficient true 0).value := by
  have move : ∀ {A B : PacketAtlas Tag F (n + q) (Fin.append b u)}, A = B →
      (A.coefficient true 0).value = (B.coefficient true 0).value := by
    rintro A _ rfl
    rfl
  exact move (S.atlas c)

/-- The real packet of one equation. -/
def field (S : CoreSquare P) (i : Fin q) : RealCore Tag F (n + q) (Fin.append b u) where
  core := S.core i
  value := fun x => ((S.core i).realFunction x).re
  analytic := fun x hx => (Complex.reCLM.analyticAt _).comp ((S.core i).realFunction_analytic x hx)
  actual := by
    intro x hx
    rw [(S.core i).realFunction_identity x hx]
    apply Complex.ext
    · rfl
    · simpa using S.real_values i x hx

/-- The real equation, in source-then-unknown coordinates. Source: `04-calculus.tex:675–687`. -/
def equation (S : CoreSquare P) (z : Space ((n + k) + q)) : Space q := fun i =>
  (S.field i).value (realOrdinaryGraphInput (fun j => z (Fin.castAdd q j)) (fun j => z (Fin.natAdd (n + k) j)))

theorem equation_append (S : CoreSquare P) (y : Space (n + k)) (x : Space q) (i : Fin q) :
    S.equation (Fin.append y x) i = (S.field i).value (realOrdinaryGraphInput y x) := by
  simp only [equation, Fin.append_left, Fin.append_right]

/-- The packets of an actual square. -/
def ofSystem (S : RealSquarePacketSystem P) : CoreSquare P where
  context := S.context
  core := S.tuple.core
  background := S.tuple.background
  logarithm := S.tuple.logarithm
  lift := S.tuple.lift
  free_domain := S.tuple.free_domain
  atlas i := congrArg PacketCore.toPacketAtlas (S.equations i)
  real_values := S.real_values

end CoreSquare

/-- A regular real problem for the equation of a square, over inputs of its context.
Source: `04-calculus.tex:675–687`. -/
structure CoreRoom (S : CoreSquare P) where
  problem : RealRegularImplicitProblem (n + k) q
  root_eq : problem.root = u
  actual_equation : problem.equation = S.equation
  context_room : ∀ y ∈ problem.sourceDomain, ∀ x ∈ Metric.closedBall u problem.radius,
    realOrdinaryGraphInput y x ∈ S.context.realDomain

/-- The selected real root lies in the unknown ball. -/
theorem CoreRoom.root_room {S : CoreSquare P} (R : CoreRoom S) (B : RealOrdinaryBranch R.problem) {y : Space (n + k)}
    (hy : y ∈ R.problem.sourceDomain) : B.value y ∈ Metric.closedBall u R.problem.radius := by
  have h : B.value y ∈ Metric.closedBall R.problem.root R.problem.radius :=
    Metric.closedBall_subset_closedBall (by linarith [R.problem.radius_positive]) (B.inside y hy)
  simpa only [R.root_eq] using h

namespace CoreSquare

/-- Every equation and the context must be defined on the same real
trial point on the fixed unknown ball. -/
def squareRealDomain (S : CoreSquare P) : Set (Space ((n + k) + q)) :=
  squareRealProjection n k q ⁻¹' (S.context.realDomain ∩ ⋂ i, (S.core i).realDomain)

theorem squareRealDomain_open (S : CoreSquare P) : IsOpen (squareRealDomain S) :=
  (S.context.realDomain_open.inter
    (isOpen_iInter_of_finite fun i => (S.core i).realDomain_open)).preimage
      (squareRealProjection n k q).continuous

/-- The fixed comparison equation is analytic on the full common room
of the actual real central readings. -/
theorem squareRealEquation_analytic (S : CoreSquare P) :
    AnalyticOnNhd ℝ S.equation (squareRealDomain S) := by
  intro z hz
  have room : ∀ i, squareRealProjection n k q z ∈ (S.core i).realDomain :=
    mem_iInter.mp hz.2
  apply analyticAt_pi_iff.mpr
  intro i
  have read := (Complex.reCLM.analyticAt _).comp
    ((S.core i).realFunction_analytic _ (room i))
  have projected := read.comp ((squareRealProjection n k q).analyticAt z)
  have coordinates (v : Space ((n + k) + q)) : squareRealProjection n k q v =
      realOrdinaryGraphInput (fun j => v (Fin.castAdd q j)) (fun j => v (Fin.natAdd (n + k) j)) := by
    funext j
    refine Fin.addCases (Fin.addCases (fun l => ?_) (fun l => ?_)) (fun l => ?_) j
    all_goals simp only [squareRealProjection, coordinateSelector_apply, Fin.addCases_left,
      Fin.addCases_right, realOrdinaryGraphInput, packetOrdinaryInput, packetFreeInput,
      Fin.append_left, Fin.append_right]
  convert projected using 1
  funext v
  change ((S.core i).realFunction
    (realOrdinaryGraphInput (fun j => v (Fin.castAdd q j)) (fun j => v (Fin.natAdd (n + k) j)))).re =
      ((S.core i).realFunction (squareRealProjection n k q v)).re
  rw [← coordinates]

/-- At the actual real mark, the old central representative reads every real
frame derivative of the old field. Source: `04-calculus.tex:90–109,356–402,943–967`. -/
theorem realCentralIndependentJets {n : ℕ} {b : Space n} (X : RealCore Tag F n b) {x : Space (n + k)}
    (inside : x ∈ X.core.realDomain)
    (r : RepresentativeAt X.core.central (X.core.realLift x) (complexifyLinear (n + k) x))
    {a : ℕ} (word : Fin a → Fin (n + k)) :
    complexIndependentJet (List.ofFn (fun j => (word j, false))) (X.core.central.value r.representative)
      (complexifyLinear (n + k) x) =
      (iteratedFDeriv ℝ a X.value x (fun j => (realFrame (n + k)).vec (word j)) : ℂ) := by
  obtain ⟨U, openU, hit, read⟩ := X.core.realLift_locally_fixed x inside
  have nearCentral := (complexifyLinear (n + k)).continuous.continuousAt.eventually
    ((X.core.central.domain_open r.representative).mem_nhds r.contains)
  have aligned : (X.core.central.value r.representative) ∘ complexifyLinear (n + k) =ᶠ[𝓝 x]
      Complex.ofReal ∘ X.value := by
    filter_upwards [openU.mem_nhds hit, nearCentral] with y hyU central
    obtain ⟨hy, lift⟩ := read y hyU
    let s := X.core.realCentral y hy
    have same := X.core.central.overlap r.representative s.representative
      (r.same_lift.trans (lift.symm.trans s.same_lift.symm)) ⟨central, s.contains⟩
    exact same.trans (X.actual y hy)
  exact realIndependentJets_of_germ (X.core.central.domain_open r.representative) r.contains
    ((X.core.central.smooth r.representative).of_le (by simp)) (X.analytic _ inside).contDiffAt aligned word

/-- The real square's independent jets are exactly the actual old central jets with
their variables in the old chart order. Source: `04-calculus.tex:675–687,839–855,943–967`. -/
theorem squareRealEquation_frameJet (S : CoreSquare P)
    {z : Space ((n + k) + q)} (inside : z ∈ squareRealDomain S) (i : Fin q)
    (r : RepresentativeAt (S.field i).core.central
      ((S.field i).core.realLift (squareRealProjection n k q z))
      (complexifyLinear ((n + q) + k) (squareRealProjection n k q z)))
    {a : ℕ} (word : Fin a → Fin ((n + k) + q)) :
    (iteratedFDeriv ℝ a S.equation z (fun j => (realFrame ((n + k) + q)).vec (word j)) i : ℂ) =
      complexIndependentJet (List.ofFn (fun j => (squareOldIndex n k q (word j), false)))
        ((S.field i).core.central.value r.representative)
        (complexifyLinear ((n + q) + k) (squareRealProjection n k q z)) := by
  let L := squareRealProjection n k q
  let slot := (ContinuousLinearMap.proj i : Space q →L[ℝ] ℝ)
  have room : L z ∈ (S.field i).core.realDomain := mem_iInter.mp inside.2 i
  have read : slot ∘ S.equation = (S.field i).value ∘ L := by
    funext w
    let y : Space (n + k) := fun j => w (Fin.castAdd q j)
    let x : Space q := fun j => w (Fin.natAdd (n + k) j)
    have split : Fin.append y x = w := by
      funext j
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;> simp [y, x]
    rw [← split]
    change S.equation (Fin.append y x) i = (S.field i).value (squareRealProjection n k q (Fin.append y x))
    rw [squareRealProjection_append]
    exact S.equation_append y x i
  have vecJet := slot.iteratedFDeriv_comp_left (squareRealEquation_analytic S z inside).contDiffAt
    (i := a) le_rfl
  have scalarSmooth : ContDiffOn ℝ a (S.field i).value (S.field i).core.realDomain :=
    fun _ hx => ((S.field i).analytic _ hx).contDiffAt.contDiffWithinAt
  have scalarJet := iteratedFDeriv_compLinear_on_open L (S.field i).core.realDomain_open room scalarSmooth
  rw [read, scalarJet] at vecJet
  have evaluate := congrArg (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin a => Space ((n + k) + q)) ℝ =>
    D (fun j => (realFrame ((n + k) + q)).vec (word j))) vecJet
  rw [realCentralIndependentJets (S.field i) room r (fun j => squareOldIndex n k q (word j))]
  exact congrArg Complex.ofReal (by
    simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, ContinuousLinearMap.proj_apply,
      L, slot, squareRealProjection_frame] using evaluate.symm)

#print axioms squareRealEquation_analytic
#print axioms squareRealEquation_frameJet

end CoreSquare

end Hilbert16.CleanRoom
