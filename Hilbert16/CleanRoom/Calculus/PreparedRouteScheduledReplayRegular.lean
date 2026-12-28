import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlot
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Regularity of the actual replayed square -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledReplayPair

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T TU TW : Type} {m k n MU KU NU MW KW NW dU dW q : ℕ}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW u)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}
  {freeU : Fin k ↪o Fin KU} {freeW : Fin k ↪o Fin KW}
  {HU : ScheduledPreparedChain source freeU YU BU} {HW : ScheduledPreparedChain source freeW YW BW}

variable {R : ScheduledReplayPair HU.endpoint HW.endpoint} {used : Set (Space MU)}
  (names : R.Names used) {B : ℕ → ℕ} {budget : ℕ}

/-- The Jacobian of the replayed equations in the retained block
is exactly the old limiting Jacobian. Both signed zero coefficients
were determined by ordinary estimates before solving.
Source: `05-elimination.tex:319–332,474–489`. -/
theorem Names.regular (formation : ScheduledPreparedFormationOn source)
    (ops : R.Operands B budget used) (enough : 2 ≤ budget)
    (idx : Fin q → Fin (dU + 1)) (regular : Stage.Regular YU idx)
    (sigma : Fin NU → Fin NW)
    (select : ∀ t : Space NW, ∀ x : Space q,
      coordinateSelector (𝕜 := ℝ) R.ordinary (Fin.append t x) = Fin.append (t ∘ sigma) x) :
    Stage.Regular YW (names.slot ∘ idx) := by
  obtain ⟨L, analytic, coeff, zero, jac⟩ := regular
  let π := coordinateSelector (𝕜 := ℝ) R.ordinary
  have base : π (Fin.append bW u) = Fin.append bU u := funext R.base
  let next := L ∘ π
  have an := analytic.comp_of_eq (π.analyticAt (Fin.append bW u)) base
  have retainedBase : bW ∘ sigma = bU := by
    have read := (select bW u).symm.trans base
    funext j
    simpa only [Fin.append_left] using congrFun read (Fin.castAdd q j)
  refine ⟨next, an, ?_, by change L (π (Fin.append bW u)) = 0; rwa [base], ?_⟩
  · intro j sign
    have pair := names.coefficients formation ops enough (idx j) sign
    change ((YW (names.slot (idx j))).core.tree.array sign).coeff 0 =
      ComplexOrdinaryGerm.pullback π (π.analyticAt _) base (((YU (idx j)).core.tree.array sign).coeff 0) at pair
    rw [← coeff j sign] at pair
    refine Eq.trans ?_ pair.symm
    exact (ComplexOrdinaryGerm.pullback_ofFun (π : Space (NW + q) → Space (NU + q))
      (π.analyticAt _) base (fun y => (L y j : ℂ))
      (((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).analyticAt _).comp
        (((ContinuousLinearMap.proj j : Space q →L[ℝ] ℝ).analyticAt _).comp analytic))).symm
  · have eq : (fun x : Space q => next (Fin.append bW x)) = fun x => L (Fin.append bU x) := by
      funext x
      change L (π (Fin.append bW x)) = _
      rw [select, retainedBase]
    rwa [eq]

/-- The selected solve is available directly on the reached list.
Source: `04-calculus.tex:675–687,927–939`, `05-elimination.tex:319–332`. -/
theorem Names.solve (laws : ScheduledPreparedRouteLaws source)
    (ops : R.Operands B budget used) (enough : 2 ≤ budget)
    (idx : Fin q → Fin (dU + 1)) (regular : Stage.Regular YU idx)
    (sigma : Fin NU → Fin NW)
    (select : ∀ t : Space NW, ∀ x : Space q,
      coordinateSelector (𝕜 := ℝ) R.ordinary (Fin.append t x) = Fin.append (t ∘ sigma) x) :
    ∃ reg : Stage.Regular YW (names.slot ∘ idx), Nonempty (ScheduledPreparedRegularStep
      (Stage.system YW (names.slot ∘ idx) HW.solverReady reg) YW BW) := by
  have reg := names.regular laws.formation ops enough idx regular sigma select
  obtain ⟨step⟩ := laws.solves HW (names.slot ∘ idx) reg
  exact ⟨reg, ⟨step⟩⟩

#print axioms Names.regular
#print axioms Names.solve

end Hilbert16.CleanRoom.Route.ScheduledReplayPair
