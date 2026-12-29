import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Analytic.Polynomial
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
/-!
# Planar polynomial flows

This file records the local existence and uniqueness properties of planar polynomial vector
fields, together with the compactness and isolation properties of their periodic orbits.
-/

noncomputable section

namespace Hilbert16.Flows

open Filter Metric Set
open scoped ContDiff Topology

/-- The real coordinate plane for a planar polynomial system. -/
abbrev Plane := _root_.Hilbert16.Plane
abbrev PolynomialVectorField := _root_.Hilbert16.PolynomialVectorField
abbrev IsSolution := _root_.Hilbert16.IsSolution
abbrev IsPeriodicOrbit := _root_.Hilbert16.IsPeriodicOrbit

/-- Convert a pair of real coordinates to the finite coordinate family used by multivariate
polynomial evaluation. -/
def planeCoordinates (x : Plane) : Fin 2 → ℝ :=
  fun i => if i = 0 then x.1 else x.2

/-- Every polynomial vector field is real-analytic as a map on the plane. -/
theorem PolynomialVectorField.analyticAt (V : PolynomialVectorField) (x : Plane) :
    AnalyticAt ℝ V.toFun x := by
  have hcoords : AnalyticAt ℝ planeCoordinates x := by
    apply AnalyticAt.pi
    intro i
    by_cases hi : i = 0
    · simp [planeCoordinates, hi]
      exact analyticAt_fst
    · simp [planeCoordinates, hi]
      exact analyticAt_snd
  have hP : AnalyticAt ℝ
      (fun z : Fin 2 → ℝ => MvPolynomial.eval z V.P) (planeCoordinates x) :=
    (AnalyticOnNhd.eval_mvPolynomial (p := V.P)) _ (Set.mem_univ _)
  have hQ : AnalyticAt ℝ
      (fun z : Fin 2 → ℝ => MvPolynomial.eval z V.Q) (planeCoordinates x) :=
    (AnalyticOnNhd.eval_mvPolynomial (p := V.Q)) _ (Set.mem_univ _)
  have hP' : AnalyticAt ℝ (fun z : Plane => MvPolynomial.eval (planeCoordinates z) V.P) x :=
    AnalyticAt.comp (g := fun y : Fin 2 → ℝ => MvPolynomial.eval y V.P)
      (f := planeCoordinates) (x := x) hP hcoords
  have hQ' : AnalyticAt ℝ (fun z : Plane => MvPolynomial.eval (planeCoordinates z) V.Q) x :=
    AnalyticAt.comp (g := fun y : Fin 2 → ℝ => MvPolynomial.eval y V.Q)
      (f := planeCoordinates) (x := x) hQ hcoords
  have hpair : AnalyticAt ℝ
      (fun z : Plane => (MvPolynomial.eval (planeCoordinates z) V.P,
        MvPolynomial.eval (planeCoordinates z) V.Q)) x :=
    hP'.prod hQ'
  change AnalyticAt ℝ
    (fun z : Plane => (MvPolynomial.eval (planeCoordinates z) V.P,
      MvPolynomial.eval (planeCoordinates z) V.Q)) x
  exact hpair

theorem PolynomialVectorField.contDiff (V : PolynomialVectorField) :
    ContDiff ℝ ω V.toFun := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (V.analyticAt x).contDiffAt

namespace IsSolution

theorem continuous {V : PolynomialVectorField} {γ : ℝ → Plane} (hγ : IsSolution V γ) :
    Continuous γ :=
  continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt

private theorem eq_of_eq_near_time {V : PolynomialVectorField} {γ δ : ℝ → Plane} {t₀ : ℝ}
    (hV : ContDiffAt ℝ 1 V.toFun (γ t₀))
    (hγ : IsSolution V γ) (hδ : IsSolution V δ)
    (hδ₀ : δ t₀ = γ t₀) : γ =ᶠ[𝓝 t₀] δ := by
  obtain ⟨K, s, hs, hLip⟩ := hV.exists_lipschitzOnWith
  have hγs : ∀ᶠ t in 𝓝 t₀, γ t ∈ s :=
    (hγ t₀).continuousAt.eventually_mem hs
  have hδs : ∀ᶠ t in 𝓝 t₀, δ t ∈ s :=
    (hδ t₀).continuousAt.eventually_mem (by rw [hδ₀]; exact hs)
  have hγ' : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (V.toFun (γ t)) t ∧ γ t ∈ s := by
    filter_upwards [hγs] with t ht
    exact ⟨hγ t, ht⟩
  have hδ' : ∀ᶠ t in 𝓝 t₀, HasDerivAt δ (V.toFun (δ t)) t ∧ δ t ∈ s := by
    filter_upwards [hδs] with t ht
    exact ⟨hδ t, ht⟩
  exact ODE_solution_unique_of_eventually
    (v := fun _ : ℝ => V.toFun) (s := fun _ : ℝ => s) (K := K)
    (Filter.Eventually.of_forall fun _ => hLip) hγ' hδ' hδ₀.symm

/-- Two solutions of a continuously differentiable autonomous vector field that agree once agree
at every time. -/
theorem eq_of_eq {V : PolynomialVectorField} (hV : ContDiff ℝ 1 V.toFun)
    {γ δ : ℝ → Plane} (hγ : IsSolution V γ) (hδ : IsSolution V δ)
    {t₀ : ℝ} (h₀ : γ t₀ = δ t₀) : γ = δ := by
  let S : Set ℝ := {t | γ t = δ t}
  have hclosed : IsClosed S := by
    exact isClosed_eq hγ.continuous hδ.continuous
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hlocal := eq_of_eq_near_time
      (t₀ := t) (hV.contDiffAt.of_le (by norm_num)) hγ hδ ht.symm
    change {s | γ s = δ s} ∈ 𝓝 t
    exact hlocal
  have hS : S = Set.univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨t₀, by simpa [S] using h₀⟩
  funext t
  have ht : t ∈ S := by rw [hS]; exact Set.mem_univ t
  exact ht

/-- A global solution that returns to the same point after a time `T` is periodic with period
`T`, by uniqueness for the autonomous equation. -/
theorem periodic_of_return {V : PolynomialVectorField} (hV : ContDiff ℝ 1 V.toFun)
    {γ : ℝ → Plane} (hγ : IsSolution V γ) {s T : ℝ}
    (hreturn : γ (s + T) = γ s) : Function.Periodic γ T := by
  have hshift : IsSolution V (fun t => γ (t + T)) := by
    intro t
    simpa [Function.comp_def] using
      (hγ (t + T)).scomp t ((hasDerivAt_id t).add_const T)
  have hEq := eq_of_eq hV hγ hshift (t₀ := s) hreturn.symm
  intro t
  exact (congrFun hEq t).symm

end IsSolution

theorem IsPeriodicOrbit.isCompact {V : PolynomialVectorField} {C : Set Plane}
    (hC : IsPeriodicOrbit V C) : IsCompact C := by
  obtain ⟨γ, T, hγ, hT, hper, -, rfl⟩ := hC
  rw [← hper.image_Icc hT 0]
  exact isCompact_Icc.image (Hilbert16.Flows.IsSolution.continuous hγ)

/-- A positive-period solution has compact image because its image on one closed period interval is
the full orbit. -/
theorem periodicOrbit_isCompact {V : PolynomialVectorField} {γ : ℝ → Plane} {T : ℝ}
    (hγ : IsSolution V γ) (hT : 0 < T) (hper : Function.Periodic γ T) :
    IsCompact (Set.range γ) := by
  rw [← hper.image_Icc hT 0]
  exact isCompact_Icc.image (Hilbert16.Flows.IsSolution.continuous hγ)

end Hilbert16.Flows
