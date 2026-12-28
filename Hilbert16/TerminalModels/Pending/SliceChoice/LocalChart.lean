import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
noncomputable section

namespace Hilbert16.TerminalModels.SliceChoice

open Set Filter Hilbert16.Blueprint
open scoped Topology

private theorem append_plane {a : ℕ} (x : Space (a + 2)) :
    Fin.append (fun i => x (Fin.castAdd 2 i))
      (planeCoordinates (x (Fin.natAdd a 0), x (Fin.natAdd a 1))) = x := by
  have ht : planeCoordinates (x (Fin.natAdd a 0), x (Fin.natAdd a 1)) =
      (fun j : Fin 2 => x (Fin.natAdd a j)) := by
    funext j
    fin_cases j <;> rfl
  rw [ht]
  exact Fin.append_castAdd_natAdd

theorem same_clock {d a : ℕ} {A : PolynomialFieldFamily d a}
    (Q : ScalarIdentityPiece A) {x : Space (a + 2)} (hx : x ∈ Q.region) :
    ∃ x' ∈ Q.region, (fun i => x' (Fin.castAdd 2 i)) =
        (fun i => x (Fin.castAdd 2 i)) ∧
      (Q.coordinate x').1 = (Q.coordinate x).1 ∧
      (Q.coordinate x').2 ≠ (Q.coordinate x).2 := by
  let p : Space a := fun i => x (Fin.castAdd 2 i)
  let z : Plane := (x (Fin.natAdd a 0), x (Fin.natAdd a 1))
  let U : Set Plane := {w | Fin.append p (planeCoordinates w) ∈ Q.region}
  let f : Plane → Plane := fun w => Q.coordinate (Fin.append p (planeCoordinates w))
  have hxz : Fin.append p (planeCoordinates z) = x := append_plane x
  have hz : z ∈ U := by
    change Fin.append p (planeCoordinates z) ∈ Q.region
    rwa [hxz]
  let e : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofBijective (fderiv ℝ f z).toLinearMap
      (Q.chart_regular p z hz)).toContinuousLinearEquiv
  have he : (e : Plane →L[ℝ] Plane) = fderiv ℝ f z := by
    apply ContinuousLinearMap.ext
    intro w
    rfl
  have hd : HasStrictFDerivAt f (e : Plane →L[ℝ] Plane) z := by
    rw [he]
    exact (Q.coordinate_analytic p z hz).hasStrictFDerivAt
  have himage : f '' U ∈ 𝓝 (f z) := by
    rw [← hd.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map ((Q.region_fiber_open p).mem_nhds hz)
  let g : ℝ → Plane := fun t => ((f z).1, t)
  have hg : Continuous g := continuous_const.prodMk continuous_id
  have hpre : g ⁻¹' (f '' U) ∈ 𝓝 (f z).2 := hg.continuousAt.preimage_mem_nhds himage
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hpre
  let t := (f z).2 + r / 2
  have hgt : (f z).2 < t := by dsimp [t]; linarith
  have ht : t ∈ g ⁻¹' (f '' U) := by
    apply hsub
    change dist t (f z).2 < r
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
    dsimp [t]
    linarith
  obtain ⟨w, hw, hfw⟩ := ht
  refine ⟨Fin.append p (planeCoordinates w), hw, ?_, ?_, ?_⟩
  · funext i
    exact Fin.append_left p (planeCoordinates w) i
  · have h := congrArg Prod.fst hfw
    simpa only [g, f, hxz] using h
  · have h := congrArg Prod.snd hfw
    change (f w).2 ≠ (Q.coordinate x).2
    rw [h]
    simpa only [f, hxz] using hgt.ne'

end Hilbert16.TerminalModels.SliceChoice
