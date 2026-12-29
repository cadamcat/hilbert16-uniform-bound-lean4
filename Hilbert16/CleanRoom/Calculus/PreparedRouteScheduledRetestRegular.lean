import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
/-! # The retained regular square on the refined chart -/

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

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

/-- The retained equation uses the same regular unknown block on the
refined chart. Its two signed zero coefficients are the pulled germs.
Source: `04-calculus.tex:197–220,1090–1101,1121–1133`; `05-elimination.tex:254–269`. -/
theorem regular_of_retained_zero_coefficients (p : ScheduledPreparedRetention HU.endpoint HW.endpoint)
    (idx : Fin q → Fin (dU + 1)) (regular : Stage.Regular YU idx)
    (keep : ∀ (i : Fin q) (sign : Bool), ((YW (p.slot (idx i))).core.tree.array sign).coeff 0 =
      p.coefficientPullback (((YU (idx i)).core.tree.array sign).coeff 0))
    (sigma : Fin NU → Fin NW)
    (select : ∀ t : Space NW, ∀ x : Space q,
      coordinateSelector (𝕜 := ℝ) p.ordinary (Fin.append t x) = Fin.append (t ∘ sigma) x) :
    Stage.Regular YW (p.slot ∘ idx) := by
  obtain ⟨L, analytic, coeff, zero, jac⟩ := regular
  let π := coordinateSelector (𝕜 := ℝ) p.ordinary
  have base : π (Fin.append bW u) = Fin.append bU u := funext p.base
  let next := L ∘ π
  have an := analytic.comp_of_eq (π.analyticAt (Fin.append bW u)) base
  have retainedBase : bW ∘ sigma = bU := by
    have read := (select bW u).symm.trans base
    funext j
    simpa only [Fin.append_left] using congrFun read (Fin.castAdd q j)
  refine ⟨next, an, ?_, by change L (π (Fin.append bW u)) = 0; rwa [base], ?_⟩
  · intro j sign
    have pair := keep j sign
    change ((YW (p.slot (idx j))).core.tree.array sign).coeff 0 =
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

end Hilbert16.CleanRoom.ScheduledPreparedRetention
