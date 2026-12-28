import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteFittedSuccessor
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The retained monomial normalization of the fitted quotient -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

/-- The selected center width is the literal monomial obtained by dividing
its exponent by the fixed even power.
Source: `05-elimination.tex:750–759`. -/
theorem prepared_centerRoot_as_monomial {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (Q : RealPacketField Tag F n b) (ν : FlagExponent m) (l : ℕ)
    (x : Space (n+k)) :
    preparedCenterRoot Q ν l x =
      Q.monomial (exponentOfCoordinates m ((1 / (2 * (l : ℝ))) • exponentCoordinates m ν)) x := by
  unfold preparedCenterRoot RealPacketField.monomial
  rw [exponentCoordinates_ofCoordinates, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {later : LaterWordsFamily}

/-- The retained leading scale and the fixed width power combine into
one literal exponent on the corrected chart. The normalized packet
formula evaluates to the physical quotient on the whole real room.
Source: `04-calculus.tex:223–241,315–354`; `05-elimination.tex:761–790,1018–1027`. -/
theorem prepared_fitted_quotient_identity (J : PreparedEndpoint later source)
    (G width : Space (J.n+J.k) → ℝ) (lead σ : Space J.m) (p : ℕ)
    (normalized : ∀ x ∈ (J.slots 0).core.realDomain,
      G x = (J.slots 0).value x * Real.exp (∑ j, lead j * (J.slots 0).scale x j))
    (monomial : ∀ x ∈ (J.slots 0).core.realDomain,
      width x = Real.exp (-(∑ j, σ j * (J.slots 0).scale x j))) :
    let η := lead + (p : ℝ) • σ
    ∀ x ∈ (J.slots 0).core.realDomain,
      value J.slots (.mul (.base 0) (.monomial (-η))) x = G x / width x ^ p := by
  intro η x hx
  rw [normalized x hx, monomial x hx, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg, mul_assoc,
    ← Real.exp_add]
  simp only [value, PacketFormula.eval, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg]
  congr 2
  simp only [η, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  ring

#print axioms prepared_centerRoot_as_monomial
#print axioms prepared_fitted_quotient_identity

end Hilbert16.CleanRoom.Route
