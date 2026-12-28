import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteBoundedExit
import Hilbert16.CleanRoom.Calculus.PreparedRouteBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteExactRank
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistoryExact
import Hilbert16.CleanRoom.Calculus.PreparedRoutePhysicalTaylor
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
/-! # Exact rank descent at the fitted physical chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Polynomial Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {later : LaterWordsFamily}

/-- The selected fitted chart either already has zero scalar array or
its bounded physical quotient supplies a strictly smaller first order.
The same retained history gives the exact hits in both cases.
Source: `05-elimination.tex:623–626,750–816,1098–1125`. -/
theorem prepared_exact_successor_of_physical_limits (E J : PreparedEndpoint later source)
    (dimension : E.n ≤ n) (count : J.n = E.n) (hit : J.chain.Through)
    (rootZero : ∀ a, P.value (A.point a) = 0)
    (formation : PreparedFormationOn later source)
    (η : Space J.m) (bounded : BoundedNear J.anchors.point J.b
      (value J.slots (.mul (.base 0) (.monomial (-η)))))
    (p : ℕ) (high : 1 < p) (z : Fin J.n) (top : ℝ) (nonzero : top ≠ 0)
    (γ : ℕ → ℝ) (survives : ∃ q < p-1, γ q ≠ 0) (u : ℝ)
    (G width : Space (J.n + J.k) → ℝ)
    (identity : ∀ x ∈ (J.slots 0).core.realDomain,
      value J.slots (.mul (.base 0) (.monomial (-η))) x = G x / width x ^ p)
    (limits : ∀ q < p, Tendsto (fun a => iteratedDeriv q (fun t : ℝ =>
      let x := J.anchors.point a + t • Pi.single (Fin.castAdd J.k z) 1
      G x / width x ^ p) 0) atTop
      (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u))) :
    PreparedExactSuccessor E p := by
  by_cases zero : (J.slots 0).core.tree.array.IsZero
  · exact Or.inl ⟨J.chain.exactChart hit (count.le.trans dimension) zero⟩
  · obtain ⟨reading⟩ := PreparedBoundedTaylorReading.of_formed_physical_curve_limits J formation zero η bounded
      p high z top nonzero γ survives u G width identity limits
    exact Or.inr (Or.inr ⟨J, hit, count, reading.smaller_order high hit rootZero⟩)

#print axioms prepared_exact_successor_of_physical_limits

end Hilbert16.CleanRoom.Route
