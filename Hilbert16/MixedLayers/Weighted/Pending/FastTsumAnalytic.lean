import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
/-!
# Holomorphy of normally convergent series on finite-dimensional spaces
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter

/- Proof sketch. Enumerate `ι` (countable; if finite the sum is a finite sum of analytic functions, `tsum_fintype`-type
reduction, or embed into `ℕ` with `Encodable`/`tsum_extend_zero`). The partial sums over finite sets are analytic
(`Finset.analyticOnNhd_sum`); by the Weierstrass M-test (`tendstoUniformlyOn_tsum` with `hu`, `hb`) they converge uniformly on
`U` to the sum. Conclude with the uniform-limit theorem of `OneRateLayers/Pending/UniformLimitAnalytic.lean`
(transport to `Fin (finrank) → ℂ` by `(Module.finBasis ℂ E).equivFunL` if that theorem is stated on coordinate spaces). -/
/-- A series of holomorphic functions on an open subset of a finite-dimensional complex space with a summable uniform
bound has a holomorphic sum. -/
theorem analyticOnNhd_tsum_of_summable_bound {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Countable ι] {U : Set E} (hU : IsOpen U) {f : ι → E → ℂ}
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) {u : ι → ℝ} (hu : Summable u)
    (hb : ∀ i, ∀ x ∈ U, ‖f i x‖ ≤ u i) : AnalyticOnNhd ℂ (fun x => ∑' i, f i x) U := by
  classical
  by_cases hne : Nonempty ι
  · letI : Nonempty ι := hne
    let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    letI : Encodable ι := Encodable.ofCountable ι
    let s : ℕ → Finset ι := fun N =>
      (Finset.range N).image (fun n =>
        (Encodable.decode n).getD (Classical.choice ‹Nonempty ι›))
    have hs : Tendsto s atTop atTop := by
      apply tendsto_atTop.2
      intro t
      obtain ⟨N, hN⟩ := (t.image Encodable.encode).exists_nat_subset_range
      apply Filter.eventually_atTop.2
      refine ⟨N, ?_⟩
      intro N' hNN'
      intro i hi
      rw [Finset.mem_image]
      refine ⟨Encodable.encode i, Finset.mem_range.mpr ?_, ?_⟩
      · exact Nat.lt_of_lt_of_le
          (Finset.mem_range.mp (hN (Finset.mem_image.mpr ⟨i, hi, rfl⟩))) hNN'
      · simp
    have hU' : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
    have hf' : ∀ i, AnalyticOnNhd ℂ (fun y => f i (e.symm y)) (e.symm ⁻¹' U) := by
      intro i
      exact (hf i).compContinuousLinearMap
        (u := (e.symm : (Fin (Module.finrank ℂ E) → ℂ) →L[ℂ] E))
    have hpartial : ∀ N : ℕ,
        AnalyticOnNhd ℂ (fun y => ∑ i ∈ s N, f i (e.symm y)) (e.symm ⁻¹' U) := by
      intro N
      exact Finset.analyticOnNhd_fun_sum (s N) (fun i _ => hf' i)
    have hnet : TendstoUniformlyOn
        (fun t : Finset ι => fun y => ∑ i ∈ t, f i (e.symm y))
        (fun y => ∑' i, f i (e.symm y)) atTop (e.symm ⁻¹' U) := by
      apply tendstoUniformlyOn_tsum hu
      intro i y hy
      exact hb i (e.symm y) hy
    have hconv : TendstoUniformlyOn
        (fun N y => ∑ i ∈ s N, f i (e.symm y))
        (fun y => ∑' i, f i (e.symm y)) atTop (e.symm ⁻¹' U) := by
      simpa only [Function.comp_apply] using hnet.seq_tendstoUniformlyOn s hs
    have hG : AnalyticOnNhd ℂ (fun y => ∑' i, f i (e.symm y)) (e.symm ⁻¹' U) :=
      Hilbert16.OneRateLayers.analyticOnNhd_of_tendstoUniformlyOn hU' hpartial hconv
    intro x hx
    have hxe : e x ∈ e.symm ⁻¹' U := by simpa using hx
    have h := (hG (e x) hxe).compContinuousLinearMap
      (u := (e : E →L[ℂ] (Fin (Module.finrank ℂ E) → ℂ))) (x := x)
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using h
  · have hEmpty : IsEmpty ι := not_nonempty_iff.mp hne
    letI : IsEmpty ι := hEmpty
    have hsum : (fun x : E => ∑' i : ι, f i x) = fun _ => (0 : ℂ) := by
      funext x
      simp
    rw [hsum]
    exact analyticOnNhd_const

end Hilbert16.MixedLayers
