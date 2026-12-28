import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.TerminalModels.ConstantStateIdentities
import Hilbert16.TerminalModels.EndpointFlows
/-! # Conservation and transverse regularity of constant scalar states -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- A first integral is conserved along every compact solution interval
remaining in its analytic domain. -/
theorem first_integral_conserved (V : PolynomialVectorField) (f : Plane → ℝ)
    (region : Set Plane) (hf : AnalyticOnNhd ℝ f region)
    (hfirst : ∀ z ∈ region, fderiv ℝ f z (V.toFun z) = 0)
    (curve : ℝ → Plane) (start finish : ℝ)
    (hcurve : ∀ t ∈ Icc start finish, HasDerivAt curve (V.toFun (curve t)) t)
    (hroom : ∀ t ∈ Icc start finish, curve t ∈ region) :
    ∀ t ∈ Icc start finish, f (curve t) = f (curve start) := by
  have hd : ∀ t ∈ Icc start finish, HasDerivAt (fun t => f (curve t)) 0 t := by
    intro t ht
    have h := (hf (curve t) (hroom t ht)).differentiableAt.hasFDerivAt.comp_hasDerivAt
      t (hcurve t ht)
    simpa only [Function.comp_def, hfirst (curve t) (hroom t ht)] using! h
  apply constant_of_has_deriv_right_zero
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (mem_Icc_of_Ico ht)).hasDerivWithinAt

/-- The constant transformed state is conserved by the original physical
flow; every moving center in its chart is retained.
Source: 09-subdivision.tex:749–757; 10-terminal.tex:138–140. -/
theorem constant_scalar_conserved {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A)
    (hzero : ∀ x ∈ P.region,
      P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) = 0)
    (p : Space a) (curve : ℝ → Plane) (start finish : ℝ)
    (hcurve : ∀ t ∈ Icc start finish,
      HasDerivAt curve ((A.field p).toFun (curve t)) t)
    (hroom : ∀ t ∈ Icc start finish,
      Fin.append p (planeCoordinates (curve t)) ∈ P.region) :
    ∀ t ∈ Icc start finish,
      (P.coordinate (Fin.append p (planeCoordinates (curve t)))).2 =
        (P.coordinate (Fin.append p (planeCoordinates (curve start)))).2 := by
  exact first_integral_conserved (A.field p)
    (fun z => (P.coordinate (Fin.append p (planeCoordinates z))).2)
    {z | Fin.append p (planeCoordinates z) ∈ P.region}
    (fun z hz => analyticAt_snd.comp (P.coordinate_analytic p z hz))
    (fun z hz => constant_scalar_first_integral P hzero p z hz)
    curve start finish hcurve hroom

def physicalStateDirection (horizontal : Bool) : Plane :=
  if horizontal then (0, 1) else (1, 0)

theorem planar_linear_second (L : Plane →L[ℝ] Plane) (z : Plane) :
    (L z).2 = z.1 * (L (1, 0)).2 + z.2 * (L (0, 1)).2 := by
  have hz : z = z.1 • ((1, 0) : Plane) + z.2 • ((0, 1) : Plane) := by
    ext <;> simp
  conv_lhs => rw [hz, map_add, map_smul, map_smul]
  rfl

/-- A regular planar chart whose state annihilates the physical velocity
has a nonzero derivative transverse to every nonzero physical clock. -/
theorem first_integral_transverse_linear (L : Plane →L[ℝ] Plane)
    (hL : Function.Surjective L) (v : Plane) (horizontal : Bool)
    (hclock : physicalClock horizontal v ≠ 0) (hfirst : (L v).2 = 0) :
    (L (physicalStateDirection horizontal)).2 ≠ 0 := by
  intro hzero
  obtain ⟨z, hz⟩ := hL (0, 1)
  have hv := planar_linear_second L v
  have hrow := planar_linear_second L z
  cases horizontal
  · change v.2 ≠ 0 at hclock
    change (L (1, 0)).2 = 0 at hzero
    rw [hzero, mul_zero, zero_add, hfirst] at hv
    have hother : (L (0, 1)).2 = 0 :=
      (mul_eq_zero.mp hv.symm).resolve_left hclock
    rw [hz, hzero, hother] at hrow
    norm_num at hrow
  · change v.1 ≠ 0 at hclock
    change (L (0, 1)).2 = 0 at hzero
    rw [hzero, mul_zero, add_zero, hfirst] at hv
    have hother : (L (1, 0)).2 = 0 :=
      (mul_eq_zero.mp hv.symm).resolve_left hclock
    rw [hz, hzero, hother] at hrow
    norm_num at hrow

/-- At an actual constant-state point, either transverse physical coordinate
with nonzero clock velocity gives a regular first-integral coordinate. -/
theorem constant_scalar_transverse_derivative {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A)
    (hzero : ∀ x ∈ P.region,
      P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) = 0)
    (p : Space a) (z : Plane) (hz : Fin.append p (planeCoordinates z) ∈ P.region)
    (horizontal : Bool) (hclock : physicalClock horizontal ((A.field p).toFun z) ≠ 0) :
    fderiv ℝ (fun w : Plane => (P.coordinate (Fin.append p (planeCoordinates w))).2) z
      (physicalStateDirection horizontal) ≠ 0 := by
  let H : Plane → Plane := fun w => P.coordinate (Fin.append p (planeCoordinates w))
  have hH : AnalyticAt ℝ H z := P.coordinate_analytic p z hz
  have hs : fderiv ℝ (fun w => (H w).2) z =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ H z) :=
    hH.differentiableAt.hasFDerivAt.snd.fderiv
  rw [hs]
  apply first_integral_transverse_linear _ (P.chart_regular p z hz).2
    ((A.field p).toFun z) horizontal hclock
  have h := constant_scalar_first_integral P hzero p z hz
  change fderiv ℝ (fun w => (H w).2) z ((A.field p).toFun z) = 0 at h
  rw [hs] at h
  exact h

#print axioms constant_scalar_conserved
#print axioms constant_scalar_transverse_derivative

end Hilbert16.TerminalModels
