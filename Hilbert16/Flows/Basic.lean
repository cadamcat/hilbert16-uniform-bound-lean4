import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.Connected.Clopen
import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.Compactness.Compact
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Challenge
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
abbrev IsLimitCycle := _root_.Hilbert16.IsLimitCycle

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

/-- A nonconstant global solution that returns to its starting point after a positive time defines
a periodic orbit. -/
theorem IsSolution.periodicOrbit_of_return {V : PolynomialVectorField}
    (hV : ContDiff ℝ 1 V.toFun)
    {γ : ℝ → Plane} (hγ : IsSolution V γ) {s T : ℝ}
    (hT : 0 < T) (hreturn : γ (s + T) = γ s)
    (hnonconstant : ∃ u v : ℝ, γ u ≠ γ v) :
    IsPeriodicOrbit V (Set.range γ) := by
  exact ⟨γ, T, hγ, hT, hγ.periodic_of_return hV hreturn, hnonconstant, rfl⟩

theorem IsPeriodicOrbit.isCompact {V : PolynomialVectorField} {C : Set Plane}
    (hC : IsPeriodicOrbit V C) : IsCompact C := by
  obtain ⟨γ, T, hγ, hT, hper, -, rfl⟩ := hC
  rw [← hper.image_Icc hT 0]
  exact isCompact_Icc.image (Hilbert16.Flows.IsSolution.continuous hγ)

theorem IsLimitCycle.isolated {V : PolynomialVectorField} {C : Set Plane}
    (hC : IsLimitCycle V C) :
    ∃ U : Set Plane, IsOpen U ∧ C ⊆ U ∧
      ∀ C' : Set Plane, IsPeriodicOrbit V C' → C' ⊆ U → C' = C :=
  hC.2

/-- A positive-period solution has compact image because its image on one closed period interval is
the full orbit. -/
theorem periodicOrbit_isCompact {V : PolynomialVectorField} {γ : ℝ → Plane} {T : ℝ}
    (hγ : IsSolution V γ) (hT : 0 < T) (hper : Function.Periodic γ T) :
    IsCompact (Set.range γ) := by
  rw [← hper.image_Icc hT 0]
  exact isCompact_Icc.image (Hilbert16.Flows.IsSolution.continuous hγ)

/-- Every polynomial vector field admits a local family of solutions through nearby initial
points. The family is continuous jointly in the initial point and time on a neighborhood. -/
theorem PolynomialVectorField.exists_local_flow (V : PolynomialVectorField) (x₀ : Plane) :
    ∃ (ε r : ℝ), 0 < ε ∧ 0 < r ∧
      ∃ (Φ : Plane × ℝ → Plane),
      (∀ x ∈ closedBall x₀ r, Φ (x, 0) = x) ∧
      (∀ x ∈ closedBall x₀ r, ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt (fun s => Φ (x, s)) (V.toFun (Φ (x, t))) t) ∧
      ContinuousOn Φ (closedBall x₀ r ×ˢ Icc (-ε) ε) := by
  have hV : ContDiffAt ℝ 1 V.toFun x₀ :=
    V.contDiff.contDiffAt.of_le (by norm_num)
  obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hV
  let t₀ : Icc (-ε) ε := ⟨0, by constructor <;> linarith⟩
  have hpl₀ := hpl (0 : ℝ)
  obtain ⟨Φ, hΦ, hΦc⟩ :=
    hpl₀.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hΦc' : ContinuousOn Φ (closedBall x₀ (r : ℝ) ×ˢ Icc (-ε) ε) := by
    simpa using hΦc
  refine ⟨ε, (r : ℝ), hε, NNReal.coe_pos.mpr hr, Φ, ?_, ?_, hΦc'⟩
  · intro x hx
    simpa [t₀] using (hΦ x hx).1
  · intro x hx t ht
    have hderiv := (hΦ x hx).2 t (by simpa using Ioo_subset_Icc_self ht)
    have hmem : Icc (0 - ε) (0 + ε) ∈ 𝓝 t := by
      simpa using (Icc_mem_nhds ht.1 ht.2)
    simpa using hderiv.hasDerivAt hmem

/-- The local solution family satisfies the flow law whenever both short trajectory segments stay
inside its domain. -/
theorem PolynomialVectorField.local_flow_add (V : PolynomialVectorField)
    {x₀ : Plane} {ε r : ℝ} (hε : 0 < ε)
    (Φ : Plane × ℝ → Plane)
    (hinit : ∀ x ∈ closedBall x₀ r, Φ (x, 0) = x)
    (hderiv : ∀ x ∈ closedBall x₀ r, ∀ u ∈ Ioo (-ε) ε,
      HasDerivAt (fun v => Φ (x, v)) (V.toFun (Φ (x, u))) u)
    {x : Plane} (hx : x ∈ closedBall x₀ r) {s t : ℝ}
    (hs : s ∈ Ioo (-ε) ε) (ht : t ∈ Ioo (-ε) ε)
    (hst : s + t ∈ Ioo (-ε) ε)
    (hmid : Φ (x, s) ∈ closedBall x₀ r) :
    Φ (x, s + t) = Φ (Φ (x, s), t) := by
  by_cases ht0 : t = 0
  · subst t
    simpa using (hinit (Φ (x, s)) hmid).symm
  let a : ℝ := min 0 t
  let b : ℝ := max 0 t
  let J : Set ℝ := Icc a b
  let γ : ℝ → Plane := fun u => Φ (x, s + u)
  let δ : ℝ → Plane := fun u => Φ (Φ (x, s), u)
  have hzeroJ : (0 : ℝ) ∈ J := by
    dsimp [J, a, b]
    exact ⟨min_le_left _ _, le_max_left _ _⟩
  have htJ : t ∈ J := by
    dsimp [J, a, b]
    exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hzeroOpen : (0 : ℝ) ∈ Ioo (-ε) ε := by
    constructor <;> linarith
  have huOpen (u : ℝ) (hu : u ∈ J) : u ∈ Ioo (-ε) ε := by
    by_cases hnonneg : 0 ≤ t
    · have hu' : u ∈ Icc 0 t := by
        simpa [J, a, b, min_eq_left hnonneg, max_eq_right hnonneg] using hu
      exact ⟨lt_of_lt_of_le hzeroOpen.1 hu'.1, hu'.2.trans_lt ht.2⟩
    · have hnonpos : t ≤ 0 := le_of_not_ge hnonneg
      have hu' : u ∈ Icc t 0 := by
        simpa [J, a, b, min_eq_right hnonpos, max_eq_left hnonpos] using hu
      exact ⟨ht.1.trans_le hu'.1, lt_of_le_of_lt hu'.2 hzeroOpen.2⟩
  have hsuOpen (u : ℝ) (hu : u ∈ J) : s + u ∈ Ioo (-ε) ε := by
    by_cases hnonneg : 0 ≤ t
    · have hu' : u ∈ Icc 0 t := by
        simpa [J, a, b, min_eq_left hnonneg, max_eq_right hnonneg] using hu
      constructor
      · exact hs.1.trans_le (by linarith [hu'.1])
      · exact (show s + u ≤ s + t by linarith [hu'.2]).trans_lt hst.2
    · have hnonpos : t ≤ 0 := le_of_not_ge hnonneg
      have hu' : u ∈ Icc t 0 := by
        simpa [J, a, b, min_eq_right hnonpos, max_eq_left hnonpos] using hu
      constructor
      · exact hst.1.trans_le (by linarith [hu'.1])
      · exact (show s + u ≤ s by linarith [hu'.2]).trans_lt hs.2
  have hγderiv (u : ℝ) (hu : u ∈ J) :
      HasDerivAt γ (V.toFun (γ u)) u := by
    have h := hderiv x hx (s + u) (hsuOpen u hu)
    simpa [γ, Function.comp_def] using
      h.scomp u ((hasDerivAt_id u).const_add s)
  have hδderiv (u : ℝ) (hu : u ∈ J) :
      HasDerivAt δ (V.toFun (δ u)) u := by
    simpa [δ] using hderiv (Φ (x, s)) hmid u (huOpen u hu)
  have hγcontinuous : ContinuousOn γ J :=
    HasDerivAt.continuousOn fun u hu => hγderiv u hu
  have hδcontinuous : ContinuousOn δ J :=
    HasDerivAt.continuousOn fun u hu => hδderiv u hu
  have hγcompact : IsCompact (γ '' J) := by
    simpa [J] using isCompact_Icc.image_of_continuousOn hγcontinuous
  have hδcompact : IsCompact (δ '' J) := by
    simpa [J] using isCompact_Icc.image_of_continuousOn hδcontinuous
  obtain ⟨R, hR⟩ := hγcompact.union hδcompact |>.isBounded.subset_closedBall (0 : Plane)
  let B : Set Plane := closedBall (0 : Plane) R
  have hBconvex : Convex ℝ B := by
    exact convex_closedBall _ _
  have hBcompact : IsCompact B := by
    simpa [B] using (isCompact_closedBall (0 : Plane) R)
  have hV : ContDiff ℝ 1 V.toFun := V.contDiff.of_le (by norm_num)
  obtain ⟨K, hLip⟩ :=
    hV.contDiffOn.exists_lipschitzOnWith (by norm_num) hBconvex hBcompact
  have hγmem (u : ℝ) (hu : u ∈ J) : γ u ∈ B :=
    hR (Or.inl ⟨u, hu, rfl⟩)
  have hδmem (u : ℝ) (hu : u ∈ J) : δ u ∈ B :=
    hR (Or.inr ⟨u, hu, rfl⟩)
  have hstart : γ 0 = δ 0 := by
    simp [γ, δ, hinit (Φ (x, s)) hmid]
  by_cases hpos : 0 < t
  · have hJ : J = Icc 0 t := by
      simp [J, a, b, min_eq_left (le_of_lt hpos), max_eq_right (le_of_lt hpos)]
    have hγcontinuous' : ContinuousOn γ (Icc 0 t) := by
      simpa [J, a, b, min_eq_left (le_of_lt hpos), max_eq_right (le_of_lt hpos)] using
        hγcontinuous
    have hδcontinuous' : ContinuousOn δ (Icc 0 t) := by
      simpa [J, a, b, min_eq_left (le_of_lt hpos), max_eq_right (le_of_lt hpos)] using
        hδcontinuous
    have huniq : EqOn γ δ (Icc 0 t) := by
      apply ODE_solution_unique_of_mem_Icc_right
        (v := fun _ : ℝ => V.toFun) (s := fun _ : ℝ => B) (K := K)
        (fun _ _ => hLip)
        hγcontinuous'
        (fun u hu => (hγderiv u (by rw [hJ]; exact Ico_subset_Icc_self hu)).hasDerivWithinAt)
        (fun u hu => hγmem u (by rw [hJ]; exact Ico_subset_Icc_self hu))
        hδcontinuous'
        (fun u hu => (hδderiv u (by rw [hJ]; exact Ico_subset_Icc_self hu)).hasDerivWithinAt)
        (fun u hu => hδmem u (by rw [hJ]; exact Ico_subset_Icc_self hu)) hstart
    have ht' : t ∈ Icc 0 t := ⟨le_of_lt hpos, le_rfl⟩
    have := huniq ht'
    simpa [γ, δ] using this
  · have hneg : t < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ht0
    have hJ : J = Icc t 0 := by
      simp [J, a, b, min_eq_right (le_of_lt hneg), max_eq_left (le_of_lt hneg)]
    have hγcontinuous' : ContinuousOn γ (Icc t 0) := by
      simpa [J, a, b, min_eq_right (le_of_lt hneg), max_eq_left (le_of_lt hneg)] using
        hγcontinuous
    have hδcontinuous' : ContinuousOn δ (Icc t 0) := by
      simpa [J, a, b, min_eq_right (le_of_lt hneg), max_eq_left (le_of_lt hneg)] using
        hδcontinuous
    have huniq : EqOn γ δ (Icc t 0) := by
      apply ODE_solution_unique_of_mem_Icc_left
        (v := fun _ : ℝ => V.toFun) (s := fun _ : ℝ => B) (K := K)
        (fun _ _ => hLip)
        hγcontinuous'
        (fun u hu => (hγderiv u (by rw [hJ]; exact Ioc_subset_Icc_self hu)).hasDerivWithinAt)
        (fun u hu => hγmem u (by rw [hJ]; exact Ioc_subset_Icc_self hu))
        hδcontinuous'
        (fun u hu => (hδderiv u (by rw [hJ]; exact Ioc_subset_Icc_self hu)).hasDerivWithinAt)
        (fun u hu => hδmem u (by rw [hJ]; exact Ioc_subset_Icc_self hu)) hstart
    have ht' : t ∈ Icc t 0 := ⟨le_rfl, le_of_lt hneg⟩
    have := huniq ht'
    simpa [γ, δ] using this

end Hilbert16.Flows
