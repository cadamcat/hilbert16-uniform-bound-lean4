import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.CleanRoom.Calculus.RealComparisonRoom
import Hilbert16.CleanRoom.Square
/-! # The real contraction room on the old square chart -/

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

end Hilbert16.CleanRoom
