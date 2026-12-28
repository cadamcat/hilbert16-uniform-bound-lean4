import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.FiniteInteriorCover
import Hilbert16.ScalarSubdivision.RegularStateCuts
/-! # Density after omitting finitely many regular clock levels -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open scoped Topology

theorem regularClock_avoid_finite_dense {ι : Type*} [Finite ι]
    {U : Set Plane} (hU : IsOpen U) {f : Plane → ℝ} (hf : ContinuousOn f U)
    (hregular : ∀ x ∈ U, fderiv ℝ f x ≠ 0) (c : ι → ℝ) :
    U ⊆ closure {x | x ∈ U ∧ ∀ i, f x ≠ c i} := by
  classical
  let H (i : ι) : Set Plane := (U ∩ f ⁻¹' ({c i}ᶜ))ᶜ
  have hH (i : ι) : IsClosed (H i) :=
    (hf.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl).isClosed_compl
  have hno (i : ι) (x : Plane) (hx : x ∈ U) (hi : x ∈ interior (H i)) : False := by
    have heq : f =ᶠ[nhds x] (fun _ => c i) := by
      filter_upwards [hU.mem_nhds hx, mem_interior_iff_mem_nhds.mp hi] with y hy hyH
      by_contra hne
      exact hyH ⟨hy, hne⟩
    exact hregular x hx (by rw [heq.fderiv_eq]; exact fderiv_const_apply (𝕜 := ℝ) (c i))
  have hd : Dense (⋂ i, (frontier (H i))ᶜ) := by
    rw [← sInter_range]
    apply (finite_range (fun i => (frontier (H i))ᶜ)).dense_sInter
    · rintro _ ⟨i, rfl⟩
      exact isClosed_frontier.isOpen_compl
    · rintro _ ⟨i, rfl⟩
      exact interior_eq_empty_iff_dense_compl.mp (interior_frontier (hH i))
  have hsub : U ∩ (⋂ i, (frontier (H i))ᶜ) ⊆ {x | x ∈ U ∧ ∀ i, f x ≠ c i} := by
    rintro x ⟨hx, hxD⟩
    refine ⟨hx, fun i heq => ?_⟩
    have hxH : x ∈ H i := by
      intro h
      exact h.2 heq
    have hnot := mem_iInter.mp hxD i
    rw [(hH i).frontier_eq] at hnot
    exact hno i x hx (by by_contra hn; exact hnot ⟨hxH, hn⟩)
  exact (hd.open_subset_closure_inter hU).trans (closure_mono hsub)

theorem scalarPiece_clock_fderiv_ne_zero {d a : ℕ}
    {A : PolynomialFieldFamily d a} (P : ScalarIdentityPiece A)
    (p : Space a) (z : Plane) (hz : Fin.append p (planeCoordinates z) ∈ P.region) :
    fderiv ℝ (fun w : Plane => (P.coordinate (Fin.append p (planeCoordinates w))).1) z ≠ 0 := by
  have hφ := (P.coordinate_analytic p z hz).differentiableAt.hasFDerivAt
  rw [hφ.fst.fderiv]
  intro hzero
  obtain ⟨v, hv⟩ := (P.chart_regular p z hz).surjective ((1 : ℝ), 0)
  have hval := DFunLike.congr_fun hzero v
  have hfst := congrArg Prod.fst hv
  change (fderiv ℝ (fun w : Plane => P.coordinate (Fin.append p (planeCoordinates w))) z v).1 = 0 at hval
  linarith

theorem scalarPiece_avoid_clock_levels_dense {d a : ℕ}
    {A : PolynomialFieldFamily d a} (P : ScalarIdentityPiece A)
    {ι : Type*} [Finite ι] (c : ι → Space a → ℝ) (p : Space a) :
    {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} ⊆
      closure {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region ∧
        ∀ i, (P.coordinate (Fin.append p (planeCoordinates z))).1 ≠ c i p} :=
  regularClock_avoid_finite_dense (P.region_fiber_open p)
    (fun z hz => (P.coordinate_analytic p z hz).continuousAt.fst.continuousWithinAt)
    (scalarPiece_clock_fderiv_ne_zero P p) (fun i => c i p)

#print axioms regularClock_avoid_finite_dense
#print axioms scalarPiece_avoid_clock_levels_dense

end Hilbert16.ScalarSubdivision
