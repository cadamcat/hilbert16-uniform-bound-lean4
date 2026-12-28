import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
/-! # Minimal periods for planar polynomial flows -/

noncomputable section

namespace Hilbert16.Flows

open Filter Metric Set
open scoped Topology

/-- A nonconstant periodic solution of a polynomial vector field has a least positive period.
The corresponding period parameterization is injective before its endpoint, and the trajectory
never passes through an equilibrium. -/
theorem IsSolution.exists_minimal_period
    {V : PolynomialVectorField} {γ : ℝ → Plane} {T : ℝ}
    (hγ : IsSolution V γ) (hT : 0 < T) (hperiodic : Function.Periodic γ T)
    (hnonconstant : ∃ s t : ℝ, γ s ≠ γ t) :
    ∃ τ : ℝ, 0 < τ ∧ Function.Periodic γ τ ∧ Set.InjOn γ (Ico 0 τ) ∧
      ∀ t : ℝ, V.toFun (γ t) ≠ 0 := by
  have hnonzero (s : ℝ) : V.toFun (γ s) ≠ 0 := by
    intro hs
    let c : ℝ → Plane := fun _ => γ s
    have hc : IsSolution V c := by
      intro t
      simpa [c, hs] using (hasDerivAt_const t (γ s))
    have heq := IsSolution.eq_of_eq (V.contDiff.of_le (by norm_num)) hγ hc
      (t₀ := s) (by simp [c])
    rcases hnonconstant with ⟨u, v, huv⟩
    apply huv
    have hu : γ u = γ s := by simpa [c] using congrFun heq u
    have hv : γ v = γ s := by simpa [c] using congrFun heq v
    exact hu.trans hv.symm
  let v₀ := V.toFun (γ 0)
  have hv₀ : v₀ ≠ 0 := hnonzero 0
  let L : Plane →L[ℝ] ℝ :=
    if hfst : v₀.1 ≠ 0 then ContinuousLinearMap.fst ℝ ℝ ℝ
    else ContinuousLinearMap.snd ℝ ℝ ℝ
  have hLv₀ : L v₀ ≠ 0 := by
    by_cases hfst : v₀.1 ≠ 0
    · simp [L, hfst]
    · have hsnd : v₀.2 ≠ 0 := by
        intro hsnd
        apply hv₀
        exact Prod.ext (not_ne_iff.mp hfst) hsnd
      simpa [L, hfst] using hsnd
  have hderiv : HasDerivAt (fun s => L (γ s)) (L (V.toFun (γ 0))) 0 := by
    simpa [Function.comp_def] using
      (L.hasFDerivAt (x := γ 0)).comp_hasDerivAt 0 (hγ 0)
  have hnear : {s : ℝ | L (γ s) ≠ L (γ 0)} ∈ 𝓝[({0}ᶜ : Set ℝ)] 0 :=
    hderiv.eventually_ne hLv₀
  obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  let ε := min δ T / 2
  have hεpos : 0 < ε := half_pos (lt_min hδpos hT)
  have hεδ : ε < δ := by
    dsimp [ε]
    exact (half_lt_self (lt_min hδpos hT)).trans_le (min_le_left _ _)
  have hεT : ε < T := by
    dsimp [ε]
    exact (half_lt_self (lt_min hδpos hT)).trans_le (min_le_right _ _)
  have hnoSmallReturn {r : ℝ} (hr : 0 < r) (hrε : r < ε) : γ r ≠ γ 0 := by
    intro hreturn
    have hball : r ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr]
      exact hrε.trans hεδ
    have hrne : r ∈ ({0}ᶜ : Set ℝ) := by simp [hr.ne']
    have hcoord := hδball ⟨hball, hrne⟩
    exact hcoord (congrArg L hreturn)
  let returns : Set ℝ := Icc ε T ∩ {r | γ r = γ 0}
  have hreturnsCompact : IsCompact returns := by
    dsimp [returns]
    exact isCompact_Icc.inter_right (isClosed_singleton.preimage hγ.continuous)
  have hreturnT : γ T = γ 0 := by simpa using hperiodic 0
  have hreturnsNonempty : returns.Nonempty := by
    refine ⟨T, ?_⟩
    change T ∈ Icc ε T ∩ {r | γ r = γ 0}
    exact ⟨⟨le_of_lt hεT, le_rfl⟩, hreturnT⟩
  obtain ⟨τ, hτreturns, hτmin⟩ :=
    hreturnsCompact.exists_isMinOn hreturnsNonempty continuousOn_id
  have hτε : ε ≤ τ := hτreturns.1.1
  have hτT : τ ≤ T := hτreturns.1.2
  have hτreturn : γ τ = γ 0 := hτreturns.2
  have hτpos : 0 < τ := hεpos.trans_le hτε
  have hnoReturn {r : ℝ} (hr : 0 < r) (hrτ : r < τ) : γ r ≠ γ 0 := by
    intro hreturn
    by_cases hrε : r < ε
    · exact hnoSmallReturn hr hrε hreturn
    · have hrmem : r ∈ returns := by
        change r ∈ Icc ε T ∩ {r | γ r = γ 0}
        exact ⟨⟨le_of_not_gt hrε, (le_of_lt hrτ).trans hτT⟩, hreturn⟩
      exact (not_le_of_gt hrτ) (hτmin hrmem)
  have hτperiod : Function.Periodic γ τ := by
    exact IsSolution.periodic_of_return (V.contDiff.of_le (by norm_num)) hγ
      (s := 0) (T := τ) (by simpa using hτreturn)
  have hinjective : Set.InjOn γ (Ico 0 τ) := by
    intro s hs t ht heq
    by_contra hst
    rcases lt_or_gt_of_ne hst with hst | hts
    · rcases hs with ⟨hs0, hsτ⟩
      rcases ht with ⟨ht0, htτ⟩
      let r := t - s
      have hrpos : 0 < r := by dsimp [r]; linarith
      have hrτ : r < τ := by dsimp [r]; linarith
      have hper : Function.Periodic γ r := by
        apply IsSolution.periodic_of_return (V.contDiff.of_le (by norm_num)) hγ
          (s := s) (T := r)
        have hsum : s + r = t := by dsimp [r]; ring
        rw [hsum]
        exact heq.symm
      have hreturn : γ r = γ 0 := by simpa using hper 0
      exact (hnoReturn hrpos hrτ) hreturn
    · rcases hs with ⟨hs0, hsτ⟩
      rcases ht with ⟨ht0, htτ⟩
      let r := s - t
      have hrpos : 0 < r := by dsimp [r]; linarith
      have hrτ : r < τ := by dsimp [r]; linarith
      have hper : Function.Periodic γ r := by
        apply IsSolution.periodic_of_return (V.contDiff.of_le (by norm_num)) hγ
          (s := t) (T := r)
        have hsum : t + r = s := by dsimp [r]; ring
        rw [hsum]
        exact heq
      have hreturn : γ r = γ 0 := by simpa using hper 0
      exact (hnoReturn hrpos hrτ) hreturn
  exact ⟨τ, hτpos, hτperiod, hinjective, hnonzero⟩

end Hilbert16.Flows
