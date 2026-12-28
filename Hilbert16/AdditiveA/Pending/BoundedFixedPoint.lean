import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
/-! # Fixed points of contractions on bounded analytic functions -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter

/- Proof sketch. Iterates `u 0 = 0`, `u (j+1) = T (u j)`: each analytic on `U` with
`‖u j‖ ≤ r` (`hmaps`, induction). By `hcontr` and induction,
`∀ x ∈ U, ‖u (j+1) x - u j x‖ ≤ r / 2 ^ j` (start: `‖u 1 - u 0‖ ≤ r`). Hence the sequence
is uniformly Cauchy on `U` (geometric tail `2 r / 2 ^ j`); let `v x := lim u j x`
(`cauchySeq_tendsto_of_complete`, or `TendstoUniformlyOn` via
`UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto`), with `‖v x - u j x‖ ≤ 2 r / 2 ^ j`
and `‖v x‖ ≤ r` (closedness). Analyticity of `v`: transport `P` to `Fin n → ℂ` by
`(Module.finBasis ℂ P).equivFunL` and apply
`Hilbert16.OneRateLayers.analyticOnNhd_of_tendstoUniformlyOn`. Fixed point: for each `j`,
`‖T v x - v x‖ ≤ ‖T v x - T (u j) x‖ + ‖u (j+1) x - v x‖ ≤ r / 2 ^ j + 2 r / 2 ^ (j+1)`
(`hcontr` with `δ = 2 r / 2 ^ j`), so it is zero. -/
/-- A self-map of the bounded analytic functions on an open set of a
finite-dimensional complex space that halves uniform distances has an analytic
fixed point. -/
theorem exists_bounded_analytic_fixedPoint {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℂ P] [FiniteDimensional ℂ P] {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hr : 0 ≤ r) (T : (P → ℂ) → P → ℂ)
    (hmaps : ∀ v : P → ℂ, AnalyticOnNhd ℂ v U → (∀ x ∈ U, ‖v x‖ ≤ r) →
      AnalyticOnNhd ℂ (T v) U ∧ ∀ x ∈ U, ‖T v x‖ ≤ r)
    (hcontr : ∀ v₁ v₂ : P → ℂ, AnalyticOnNhd ℂ v₁ U → (∀ x ∈ U, ‖v₁ x‖ ≤ r) →
      AnalyticOnNhd ℂ v₂ U → (∀ x ∈ U, ‖v₂ x‖ ≤ r) → ∀ δ : ℝ,
      (∀ x ∈ U, ‖v₁ x - v₂ x‖ ≤ δ) → ∀ x ∈ U, ‖T v₁ x - T v₂ x‖ ≤ δ / 2) :
    ∃ v : P → ℂ, AnalyticOnNhd ℂ v U ∧ (∀ x ∈ U, ‖v x‖ ≤ r) ∧ ∀ x ∈ U, T v x = v x := by
  classical
  let u : ℕ → P → ℂ := Nat.rec (fun _ => (0 : ℂ)) (fun _ f => T f)
  have hu_zero : u 0 = fun _ => 0 := rfl
  have hu_succ (j : ℕ) : u (j + 1) = T (u j) := rfl
  have hprops : ∀ j, AnalyticOnNhd ℂ (u j) U ∧ ∀ x ∈ U, ‖u j x‖ ≤ r := by
    intro j
    induction j with
    | zero =>
        constructor
        · simpa [u] using (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : P => (0 : ℂ)) U)
        · intro x hx
          simp [u, hr]
    | succ j ih =>
        simpa only [hu_succ] using hmaps (u j) ih.1 ih.2
  have hshift : ∀ k j x, x ∈ U → ‖u (k + j) x - u j x‖ ≤ r / (2 : ℝ) ^ j := by
    intro k j
    induction j with
    | zero =>
        intro x hx
        calc
          ‖u (k + 0) x - u 0 x‖ ≤ ‖u k x‖ := by simp [hu_zero]
          _ ≤ r := hprops k |>.2 x hx
          _ = r / (2 : ℝ) ^ 0 := by simp
    | succ j ih =>
        intro x hx
        have hδ : ∀ y ∈ U, ‖u (k + j) y - u j y‖ ≤ r / (2 : ℝ) ^ j :=
          fun y hy => ih y hy
        have hnext := hcontr (u (k + j)) (u j) (hprops (k + j)).1 (hprops (k + j)).2
          (hprops j).1 (hprops j).2 (r / (2 : ℝ) ^ j) hδ x hx
        have hpow : (r / (2 : ℝ) ^ j) / 2 = r / (2 : ℝ) ^ (j + 1) := by
          rw [pow_succ]
          field_simp
        simpa only [Nat.add_succ, hu_succ, hpow] using hnext
  have hdecay : Tendsto (fun N : ℕ => r / (2 : ℝ) ^ N) atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hmul : Tendsto (fun N : ℕ => r * (1 / 2 : ℝ) ^ N) atTop (nhds (r * 0)) :=
      tendsto_const_nhds.mul hpow
    simpa [div_eq_mul_inv, inv_pow] using hmul
  have hCauchy : UniformCauchySeqOn u atTop U := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (hdecay.eventually (gt_mem_nhds hε)).exists
    refine ⟨N, ?_⟩
    intro m hm n hn x hx
    rcases le_total m n with hmn | hnm
    · have hpowNat : 2 ^ N ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
      have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ m := by exact_mod_cast hpowNat
      have hinv : 1 / (2 : ℝ) ^ m ≤ 1 / (2 : ℝ) ^ N :=
        one_div_le_one_div_of_le (by positivity) hpow
      have hbound : r / (2 : ℝ) ^ m ≤ r / (2 : ℝ) ^ N := by
        calc
          r / (2 : ℝ) ^ m = r * (1 / (2 : ℝ) ^ m) := by ring
          _ ≤ r * (1 / (2 : ℝ) ^ N) := mul_le_mul_of_nonneg_left hinv hr
          _ = r / (2 : ℝ) ^ N := by ring
      have hdist := hshift (n - m) m x hx
      have hsum : (n - m) + m = n := Nat.sub_add_cancel hmn
      have hdist' : ‖u n x - u m x‖ ≤ r / (2 : ℝ) ^ m := by
        simpa only [hsum] using hdist
      rw [dist_comm, dist_eq_norm]
      exact (hdist'.trans hbound).trans_lt (hN)
    · have hpowNat : 2 ^ N ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ n := by exact_mod_cast hpowNat
      have hinv : 1 / (2 : ℝ) ^ n ≤ 1 / (2 : ℝ) ^ N :=
        one_div_le_one_div_of_le (by positivity) hpow
      have hbound : r / (2 : ℝ) ^ n ≤ r / (2 : ℝ) ^ N := by
        calc
          r / (2 : ℝ) ^ n = r * (1 / (2 : ℝ) ^ n) := by ring
          _ ≤ r * (1 / (2 : ℝ) ^ N) := mul_le_mul_of_nonneg_left hinv hr
          _ = r / (2 : ℝ) ^ N := by ring
      have hdist := hshift (m - n) n x hx
      have hsum : (m - n) + n = m := Nat.sub_add_cancel hnm
      have hdist' : ‖u m x - u n x‖ ≤ r / (2 : ℝ) ^ n := by
        simpa only [hsum] using hdist
      simpa only [dist_eq_norm] using (hdist'.trans hbound).trans_lt hN
  choose lim hlim using fun x (hx : x ∈ U) =>
    cauchySeq_tendsto_of_complete (hCauchy.cauchySeq hx)
  let v : P → ℂ := fun x => if hx : x ∈ U then lim x hx else 0
  have hvlim (x : P) (hx : x ∈ U) : Tendsto (fun j => u j x) atTop (nhds (v x)) := by
    simpa [v, hx] using hlim x hx
  have hvbound (x : P) (hx : x ∈ U) : ‖v x‖ ≤ r := by
    have hclosed : v x ∈ Metric.closedBall (0 : ℂ) r :=
      Metric.isClosed_closedBall.mem_of_tendsto (hvlim x hx) <| Filter.Eventually.of_forall fun j => by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
        exact hprops j |>.2 x hx
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hclosed
  have hU' : IsOpen ((Module.finBasis ℂ P).equivFunL.symm ⁻¹' U) :=
    hU.preimage (Module.finBasis ℂ P).equivFunL.symm.continuous
  let e : P ≃L[ℂ] (Fin (Module.finrank ℂ P) → ℂ) := (Module.finBasis ℂ P).equivFunL
  let U' : Set (Fin (Module.finrank ℂ P) → ℂ) := e.symm ⁻¹' U
  let v' : (Fin (Module.finrank ℂ P) → ℂ) → ℂ := fun z => v (e.symm z)
  have hv'analytic : AnalyticOnNhd ℂ v' U' := by
    apply Hilbert16.OneRateLayers.analyticOnNhd_of_tendstoUniformlyOn hU'
    · intro j
      have ha := (hprops j).1.compContinuousLinearMap (u := e.symm.toContinuousLinearMap)
      simpa [v', U', Function.comp_def, e] using ha
    · have hunif := hCauchy.tendstoUniformlyOn_of_tendsto hvlim
      simpa [v', U', Function.comp_def, e] using hunif.comp e.symm
  have hvanalytic : AnalyticOnNhd ℂ v U := by
    have ha := hv'analytic.compContinuousLinearMap (u := e.toContinuousLinearMap)
    have hset : e ⁻¹' U' = U := by
      ext x
      simp [U', e]
    simpa [v', Function.comp_def, hset] using ha
  have hfixed (x : P) (hx : x ∈ U) : T v x = v x := by
    have hTlim : Tendsto (fun j => T (u j) x) atTop (nhds (T v x)) := by
      apply Metric.tendsto_nhds.2
      intro ε hε
      have hclose := (Metric.tendstoUniformlyOn_iff.mp
        (hCauchy.tendstoUniformlyOn_of_tendsto hvlim)) ε hε
      filter_upwards [hclose] with j hj
      have hδ : ∀ y ∈ U, ‖v y - u j y‖ ≤ ε := by
        intro y hy
        have := (hj y hy).le
        simpa only [dist_eq_norm] using this
      have hc := hcontr v (u j) hvanalytic hvbound (hprops j).1 (hprops j).2 ε hδ x hx
      have hc' : ‖T v x - T (u j) x‖ < ε := by
        calc
          ‖T v x - T (u j) x‖ ≤ ε / 2 := hc
          _ < ε := by linarith
      simpa only [dist_eq_norm, norm_sub_rev] using hc'
    have huplus : Tendsto (fun j => u (j + 1) x) atTop (nhds (v x)) := by
      simpa only [Function.comp_def] using
        (hvlim x hx).comp (tendsto_add_atTop_nat 1)
    have hTlim' : Tendsto (fun j => T (u j) x) atTop (nhds (v x)) :=
      huplus.congr' (Filter.Eventually.of_forall fun j => by rw [hu_succ])
    exact tendsto_nhds_unique hTlim hTlim'
  refine ⟨v, hvanalytic, hvbound, hfixed⟩

end Hilbert16.AdditiveA
