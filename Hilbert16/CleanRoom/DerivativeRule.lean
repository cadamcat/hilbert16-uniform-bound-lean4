import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.Calculus.RealCentralDerivative
import Hilbert16.CleanRoom.OrdinaryLimit
/-! # The real calculation for an independent differentiated operand -/

noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.LocalElimination
open scoped Topology

variable {T : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {X : Fin (d + 1) → PacketCore T F n b} {A : PacketRegimeWitness (X 0)}
  {v : Space (n + k) → ℝ} {Q : RealPacketField T F n b}

/-- On the selected smaller room the real derivative agrees with the derivative of the formula. -/
theorem derivative_real_identity (law : ComplexDatumLaw Q.core) (j : Fin (n + k))
    (value : EqOn Q.value v Q.core.realDomain) :
    ∀ x ∈ (derivative Q.core law j).realDomain,
      (derivative Q.core law j).realFunction x = (fderiv ℝ v x (Pi.single j 1) : ℂ) := by
  let J := selectedDerivative Q.core law j
  intro x hx
  have inside := J.restriction.real_subset hx
  have same : Q.value =ᶠ[𝓝 x] v := by
    filter_upwards [Q.core.realDomain_open.mem_nhds inside] with y hy
    exact value hy
  change J.core.realFunction x = _
  rw [derivativePacket_realValue Q J hx, same.fderiv_eq (𝕜 := ℝ)]

end Hilbert16.CleanRoom.Calculation
