import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteBoundedExit
import Hilbert16.CleanRoom.Calculus.PreparedRouteBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRoutePrescribedFromFormation
import Hilbert16.CleanRoom.Calculus.PreparedRoutePrescribedTaylor
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.PhysicalCurveDirections
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.Retest.PrefixSupport
/-! # The prescribed quotient on the physical directional curves -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Polynomial Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {later : LaterWordsFamily}

private theorem normalized_analytic_on (E : PreparedEndpoint later source) (η : Space E.m) :
    AnalyticOnNhd ℝ (value E.slots (.mul (.base 0) (.monomial (-η)))) (E.slots 0).core.realDomain := by
  intro x hx
  let scale := (E.slots 0).core.realScaleFunction
  have sm : AnalyticAt ℝ (fun y => -(∑ j, (-η) j * scale y j)) x := by
    refine AnalyticAt.neg (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul ?_)
    exact ((ContinuousLinearMap.proj j : Space E.m →L[ℝ] ℝ).analyticAt _).comp
      ((E.slots 0).core.realScale_analytic x hx)
  have f : AnalyticAt ℝ (fun y => (E.slots 0).value y * Real.exp (-(∑ j, (-η) j * scale y j))) x :=
    ((E.slots 0).analytic x hx).mul (analyticAt_rexp.comp sm)
  apply f.congr
  filter_upwards [(E.slots 0).core.realDomain_open.mem_nhds hx] with y hy
  simp only [scale, value, PacketFormula.eval]
  rw [← RealPacketField.scale_eq_real _ _ hy]

private theorem prepared_normalized_physical_jet (E : PreparedEndpoint later source)
    (η : Space E.m) (p : ℕ) (z : Fin E.n) (G width : Space (E.n + E.k) → ℝ)
    (identity : ∀ x ∈ (E.slots 0).core.realDomain,
      value E.slots (.mul (.base 0) (.monomial (-η))) x = G x / width x ^ p)
    (a q : ℕ) :
    ambientJet (List.replicate q (Fin.castAdd E.k z))
      (value E.slots (.mul (.base 0) (.monomial (-η)))) (E.anchors.point a) =
      iteratedDeriv q (fun t : ℝ =>
        let x := E.anchors.point a + t • Pi.single (Fin.castAdd E.k z) 1
        G x / width x ^ p) 0 := by
  let f := value E.slots (.mul (.base 0) (.monomial (-η)))
  let dir : Space (E.n + E.k) := Pi.single (Fin.castAdd E.k z) 1
  let x := E.anchors.point a
  let line (t : ℝ) := x + t • dir
  let L : ℝ →L[ℝ] Space (E.n + E.k) := (ContinuousLinearMap.id ℝ ℝ).smulRight dir
  have lineAn : AnalyticAt ℝ line 0 :=
    analyticAt_const.add (L.analyticAt 0)
  have an := normalized_analytic_on E η _ (E.anchors.admissible a)
  have equal : f ∘ line =ᶠ[𝓝 0] fun t => G (line t) / width (line t) ^ p := by
    have inside : ∀ᶠ t in 𝓝 (0 : ℝ), line t ∈ (E.slots 0).core.realDomain := by
      apply lineAn.continuousAt.tendsto.eventually
      apply (E.slots 0).core.realDomain_open.mem_nhds
      simpa [line, x] using E.anchors.admissible a
    exact inside.mono fun t ht => identity (line t) ht
  rw [ambientJet_replicate an, ← iteratedDeriv_directional f x dir q an.contDiffAt]
  exact equal.iteratedDeriv_eq q

/-- A physical identity on the actual corrected chart gives the
normalized ambient jets by restricting to small lines in the new
independent coordinate. The real bounds and numerical jet limits
are read on the same calibrated chart.
Source: `05-elimination.tex:761–802`. -/
theorem PreparedBoundedTaylorReading.of_physical_curve_limits (E : PreparedEndpoint later source)
    (formation : PreparedFormulaFormation (@later E.m E.n E.k E.b) E.slots E.anchors)
    (nonzero : ¬ (E.slots 0).core.tree.array.IsZero) (η : Space E.m)
    (bounded : BoundedNear E.anchors.point E.b (value E.slots (.mul (.base 0) (.monomial (-η)))))
    (p : ℕ) (high : 1 < p) (z : Fin E.n) (top : ℝ) (top_nonzero : top ≠ 0)
    (γ : ℕ → ℝ) (survives : ∃ q < p-1, γ q ≠ 0) (u : ℝ)
    (G width : Space (E.n + E.k) → ℝ)
    (identity : ∀ x ∈ (E.slots 0).core.realDomain,
      value E.slots (.mul (.base 0) (.monomial (-η))) x = G x / width x ^ p)
    (limits : ∀ q < p, Tendsto (fun a =>
      iteratedDeriv q (fun t : ℝ =>
        let x := E.anchors.point a + t • Pi.single (Fin.castAdd E.k z) 1
        G x / width x ^ p) 0) atTop
      (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u))) :
    Nonempty (PreparedBoundedTaylorReading E p) := by
  exact (PreparedBoundedTaylorReading.of_prescribed_jet_limits E formation nonzero η bounded
    p high z top top_nonzero γ survives u (fun q hq => (limits q hq).congr fun a =>
      (prepared_normalized_physical_jet E η p z G width identity a q).symm)).2

/-- The literal quotient on the physical curves gives the smaller
Taylor read from bare prepared formation.
Source: `05-elimination.tex:761–802`. -/
theorem PreparedBoundedTaylorReading.of_formed_physical_curve_limits (E : PreparedEndpoint later source)
    (formation : PreparedFormationOn later source)
    (nonzero : ¬ (E.slots 0).core.tree.array.IsZero) (η : Space E.m)
    (bounded : BoundedNear E.anchors.point E.b (value E.slots (.mul (.base 0) (.monomial (-η)))))
    (p : ℕ) (high : 1 < p) (z : Fin E.n) (top : ℝ) (top_nonzero : top ≠ 0)
    (γ : ℕ → ℝ) (survives : ∃ q < p-1, γ q ≠ 0) (u : ℝ)
    (G width : Space (E.n + E.k) → ℝ)
    (identity : ∀ x ∈ (E.slots 0).core.realDomain,
      value E.slots (.mul (.base 0) (.monomial (-η))) x = G x / width x ^ p)
    (limits : ∀ q < p, Tendsto (fun a =>
      iteratedDeriv q (fun t : ℝ =>
        let x := E.anchors.point a + t • Pi.single (Fin.castAdd E.k z) 1
        G x / width x ^ p) 0) atTop
      (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u))) :
    Nonempty (PreparedBoundedTaylorReading E p) := by
  have normalizedBound : BoundedNear E.anchors.point E.b
      (value E.slots (.mul (.base 0) (.monomial (-exponentCoordinates E.m (exponentOfCoordinates E.m η))))) := by
    simpa only [exponentCoordinates_ofCoordinates] using bounded
  exact (PreparedBoundedTaylorReading.of_formed_jet_limits E formation nonzero
    (exponentOfCoordinates E.m η) normalizedBound p high z top top_nonzero γ survives u
    (fun q hq => by
      simpa only [exponentCoordinates_ofCoordinates] using
        ((limits q hq).congr fun a => (prepared_normalized_physical_jet E η p z G width identity a q).symm))).2

#print axioms PreparedBoundedTaylorReading.of_physical_curve_limits
#print axioms PreparedBoundedTaylorReading.of_formed_physical_curve_limits

end Hilbert16.CleanRoom.Route
