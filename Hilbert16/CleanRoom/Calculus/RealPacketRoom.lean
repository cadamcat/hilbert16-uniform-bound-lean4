import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RealComparisonRoom
import Hilbert16.CleanRoom.Square
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.EliminationCharts.PacketRestrictionComposition
/-! # The real contraction room on the old square chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- Put the independent unknown coordinates back between the ordinary
source coordinates and the original free coordinates. -/
def squareRealProjection (n k q : ℕ) : Space ((n + k) + q) →L[ℝ] Space ((n + q) + k) :=
  coordinateSelector (Fin.addCases
    (Fin.addCases (fun i : Fin n => Fin.castAdd q (Fin.castAdd k i)) (Fin.natAdd (n + k)))
    (fun i : Fin k => Fin.castAdd q (Fin.natAdd n i)))

@[simp] theorem squareRealProjection_append (y : Space (n + k)) (x : Space q) :
    squareRealProjection n k q (Fin.append y x) = realOrdinaryGraphInput y x := by
  funext i
  refine Fin.addCases (Fin.addCases (fun j => ?_) (fun j => ?_)) (fun j => ?_) i
  all_goals simp only [squareRealProjection, coordinateSelector_apply, Fin.addCases_left,
    Fin.addCases_right, realOrdinaryGraphInput, packetOrdinaryInput, packetFreeInput,
    Fin.append_left, Fin.append_right]

/-- Every equation and the context must be defined on the same real
trial point on the fixed unknown ball. -/
def squareRealDomain (S : RealSquarePacketSystem P) : Set (Space ((n + k) + q)) :=
  squareRealProjection n k q ⁻¹' (S.context.realDomain ∩ ⋂ i, (S.tuple.core i).realDomain)

theorem squareRealDomain_open (S : RealSquarePacketSystem P) : IsOpen (squareRealDomain S) :=
  (S.context.realDomain_open.inter
    (isOpen_iInter_of_finite fun i => (S.tuple.core i).realDomain_open)).preimage
      (squareRealProjection n k q).continuous

/-- The fixed comparison equation is analytic on the full common room
of the actual real central readings. -/
theorem squareRealEquation_analytic (S : RealSquarePacketSystem P) :
    AnalyticOnNhd ℝ S.equation (squareRealDomain S) := by
  intro z hz
  have room : ∀ i, squareRealProjection n k q z ∈ (S.tuple.core i).realDomain :=
    mem_iInter.mp hz.2
  apply analyticAt_pi_iff.mpr
  intro i
  have read := (Complex.reCLM.analyticAt _).comp
    ((S.tuple.core i).realFunction_analytic _ (room i))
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
  change ((S.tuple.core i).realFunction
    (realOrdinaryGraphInput (fun j => v (Fin.castAdd q j)) (fun j => v (Fin.natAdd (n + k) j)))).re =
      ((S.tuple.core i).realFunction (squareRealProjection n k q v)).re
  rw [← coordinates]

/-- Use the regular limiting derivative of the same selected square. -/
def squareRealLinearization (P : OrdinaryImplicitProblem Tag F n q b root) : Space q ≃L[ℝ] Space q :=
  (LinearEquiv.ofBijective
    (fderiv ℝ (fun x => P.limitingEquation (Fin.append b x)) root).toLinearMap
    P.limiting_regular).toContinuousLinearEquiv

/-- Cofinality of the actual strict comparisons gives the analytic real
branch room for the original square and an anchor on its chosen regime. The
room contains every real input that satisfies the strict comparisons.
Source: `04-calculus.tex:675–687`. -/
theorem realPacketRoom_admits (S : RealSquarePacketSystem P)
    (request : PacketRequest m (n + q) k (Fin.append b root))
    {r : ℝ} (positive : 0 < r)
    (cofinal : ∀ R : PacketRequest m (n + q) k (Fin.append b root),
      ∃ R' : PacketRequest m (n + q) k (Fin.append b root), R.Refines R' ∧
        ∀ T : PacketTargets S.context R', ∀ᶠ a in atTop,
          StrictRealComparison S.equation (squareRealDomain S) (squareRealLinearization P)
            root r (eraseGraphState (T.point a))) :
    ∃ R : PacketRealImplicitRoom S, ∀ y, StrictRealComparison S.equation (squareRealDomain S)
      (squareRealLinearization P) root r y → y ∈ R.problem.sourceDomain := by
  classical
  obtain ⟨O, _, paid⟩ := cofinal request
  obtain ⟨N, T, points⟩ := Hilbert16.EliminationCharts.packetRegime_targets_tail S.contextData.regime O
  obtain ⟨a, ha⟩ := (paid T).exists
  have hit : StrictRealComparison S.equation (squareRealDomain S) (squareRealLinearization P)
      root r (eraseGraphState (S.contextData.regime.point (a + N))) := by simpa only [points] using ha
  obtain ⟨C, equation, rootEq, _, linearization, ambient, actualAnchor, paidRoom⟩ :=
    real_room_from_strict_comparisons S.equation (squareRealDomain_open S)
      (squareRealEquation_analytic S) (squareRealLinearization P) root positive hit
  refine ⟨{
    problem := C
    root_eq := rootEq
    actual_equation := equation
    limiting_linearization := ?_
    context_room := ?_
    equation_room := ?_
    cofinal := ?_
    anchorIndex := a + N
    anchor := actualAnchor
  }, paidRoom⟩
  · rw [linearization]
    rfl
  · intro y hy x hx
    have old := C.full_room y hy x (by simpa only [rootEq] using hx)
    rw [ambient] at old
    have parts : squareRealProjection n k q (Fin.append y x) ∈
        S.context.realDomain ∩ ⋂ i, (S.tuple.core i).realDomain := old
    simpa only [squareRealProjection_append] using parts.1
  · intro y hy x hx i
    have old := C.full_room y hy x (by simpa only [rootEq] using hx)
    rw [ambient] at old
    have parts : squareRealProjection n k q (Fin.append y x) ∈
        S.context.realDomain ∩ ⋂ i, (S.tuple.core i).realDomain := old
    simpa only [squareRealProjection_append] using mem_iInter.mp parts.2 i
  · intro R
    obtain ⟨R', refines, paid⟩ := cofinal R
    exact ⟨R', refines, fun T => (paid T).mono fun _ ha => paidRoom _ ha⟩

/-- The analytic real branch room alone. Source: `04-calculus.tex:675–687`. -/
theorem realPacketRoom_of_strict (S : RealSquarePacketSystem P)
    (request : PacketRequest m (n + q) k (Fin.append b root))
    {r : ℝ} (positive : 0 < r)
    (cofinal : ∀ R : PacketRequest m (n + q) k (Fin.append b root),
      ∃ R' : PacketRequest m (n + q) k (Fin.append b root), R.Refines R' ∧
        ∀ T : PacketTargets S.context R', ∀ᶠ a in atTop,
          StrictRealComparison S.equation (squareRealDomain S) (squareRealLinearization P)
            root r (eraseGraphState (T.point a))) :
    Nonempty (PacketRealImplicitRoom S) :=
  (realPacketRoom_admits S request positive cofinal).elim fun R _ => ⟨R⟩

#print axioms squareRealDomain_open
#print axioms squareRealEquation_analytic
#print axioms realPacketRoom_admits
#print axioms realPacketRoom_of_strict

end Hilbert16.CleanRoom
