import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RealCentralDerivative
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.Room
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.LocalElimination.TestLaws
/-! # The real calculation for an independent differentiated operand -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.LocalElimination
open scoped Topology

variable {T : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {X : Fin (d + 1) → PacketCore T F n b} {A : PacketRegimeWitness (X 0)}
  {v : Space (n + k) → ℝ} {Q : RealPacketField T F n b}

/-- The selected differentiated core must keep the record of the current list on its returned product.
Source: `04-calculus.tex:95–109,185–241,356–402`. -/
def DerivativeReceipt (X : Fin (d + 1) → PacketCore T F n b) (Q : RealPacketField T F n b)
    (law : ComplexDatumLaw Q.core) (j : Fin (n + k)) : Prop :=
  let D := derivative Q.core law j
  ∃ h : ∀ i, Inside (X i) D.ordinaryDomain D.freeDomain, JointGrowth.RecordedAppend X D h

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

/-- One successful differentiation is equivalent to the joint receipt for its canonical core. -/
theorem derivative_criterion_joint (cut : PacketRestriction (X 0) Q.core)
    (law : ComplexDatumLaw Q.core) (value : EqOn Q.value v Q.core.realDomain) (j : Fin (n + k)) :
    (run X A (fun x => fderiv ℝ v x (Pi.single j 1)) (derivativeStep Q.core j)).isSome ↔
      DerivativeReceipt X Q law j := by
  constructor
  · intro ok
    have result := (run_spec _ _ _ _ (Option.some_get ok).symm).1
    obtain ⟨selected, eq⟩ := result.2.2.2.2
    have listed := result.2.1
    rw [eq] at listed
    exact listed
  · intro receipt
    obtain ⟨inside, listed⟩ := receipt
    let J := selectedDerivative Q.core law j
    have success : ∃ K, Done X A (fun x => fderiv ℝ v x (Pi.single j 1))
        (derivativeStep Q.core j) K :=
      ⟨J.core, done_of_core X A _ _ (packetRestriction_comp cut J.restriction)
        inside listed (derivative_real_identity law j value) ⟨law, rfl⟩⟩
    unfold run
    rw [dite_eq_left success]
    rfl

#print axioms derivative_real_identity
#print axioms derivative_criterion_joint

end Hilbert16.CleanRoom.Calculation
