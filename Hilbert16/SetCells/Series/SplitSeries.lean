import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Hilbert16.SetCells.Series.SplitWords
import Hilbert16.TerminalModels.MultilinearCoordinates
import Hilbert16.TerminalModels.SeriesMultipliers
/-!
# Convergent split series

For a power series `p` at the origin, the monomials of the words with
`count t + s ≤ count r` are regrouped into a power series in the variables
where slot `t` holds `x_r x_t`. The regrouped series converges near the origin,
and its sum at `x ↦ (… , x_r x_t, …)` times `x_r ^ s` is the sum of the retained
part of `p`.
-/

noncomputable section

namespace Hilbert16.SetCells.Series

open Hilbert16.TerminalModels Filter
open scoped BigOperators NNReal ENNReal Topology

universe u

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {N : ℕ}

theorem list_map_prod_eq_prod_get {α : Type*} (l : List α) (f : α → 𝕜) :
    (l.map f).prod = ∏ i : Fin l.length, f (l.get i) := by
  simpa only [← List.map_ofFn, List.ofFn_get, Function.comp_apply] using
    (List.prod_ofFn (f := f ∘ l.get))

/-- One retained word contributes to one homogeneous degree of the split series. -/
def splitTerm (r t : Fin N) (s : ℕ) (p : FormalMultilinearSeries 𝕜 (Fin N → 𝕜) 𝕜)
    (k m : ℕ) (w : Fin m → Fin N) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin k => Fin N → 𝕜) 𝕜 :=
  if h : (splitWord r t s (List.ofFn w)).length = k ∧
      (List.ofFn w).count t + s ≤ (List.ofFn w).count r then
    coordinateCoefficient (p m) w •
      coordinateWord (fun i => (splitWord r t s (List.ofFn w)).get (Fin.cast h.1.symm i))
  else 0

/-- The split series. -/
def splitSeries (r t : Fin N) (s : ℕ) (p : FormalMultilinearSeries 𝕜 (Fin N → 𝕜) 𝕜) :
    FormalMultilinearSeries 𝕜 (Fin N → 𝕜) 𝕜 :=
  fun k => ∑ m ∈ Finset.range (2 * k + s + 1), ∑ w : Fin m → Fin N, splitTerm r t s p k m w

theorem splitTerm_norm_le (r t : Fin N) (s : ℕ)
    (p : FormalMultilinearSeries 𝕜 (Fin N → 𝕜) 𝕜) (k m : ℕ) (w : Fin m → Fin N) :
    ‖splitTerm r t s p k m w‖ ≤ ‖p m‖ := by
  classical
  unfold splitTerm
  split_ifs
  · rw [norm_smul]
    calc
      _ ≤ ‖p m‖ * 1 := mul_le_mul (coordinateCoefficient_norm_le (p m) w)
        (coordinateWord_norm_le _) (norm_nonneg _) (norm_nonneg _)
      _ = ‖p m‖ := mul_one _
  · simp

theorem splitSeries_norm_le (r t : Fin N) (s : ℕ)
    (p : FormalMultilinearSeries 𝕜 (Fin N → 𝕜) 𝕜) (k : ℕ) :
    ‖splitSeries r t s p k‖ ≤
      ∑ m ∈ Finset.range (2 * k + s + 1), (N : ℝ) ^ m * ‖p m‖ := by
  classical
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro m hm
  calc
    ‖∑ w : Fin m → Fin N, splitTerm r t s p k m w‖ ≤ ∑ _w : Fin m → Fin N, ‖p m‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => splitTerm_norm_le r t s p k m w)
    _ = (N : ℝ) ^ m * ‖p m‖ := by
      simp [Fintype.card_fun]

theorem splitSeries_geometric_bound (r t : Fin N) (s : ℕ)
    (p : FormalMultilinearSeries 𝕜 (Fin N → 𝕜) 𝕜) (hp : 0 < p.radius) :
    ∃ B A : ℝ, 0 < B ∧ 0 < A ∧ ∀ k, ‖splitSeries r t s p k‖ ≤ B * A ^ k := by
  obtain ⟨B, A, hB, hA, hbound⟩ := p.le_mul_pow_of_radius_pos hp
  let T : ℝ := ((N : ℝ) + 1) * max 1 A
  have hN : (1 : ℝ) ≤ (N : ℝ) + 1 := by have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N); linarith
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le hN (le_max_left _ _)
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  refine ⟨B * (2 * T) ^ s, (2 * T) ^ 2, by positivity,
    pow_pos (mul_pos (by norm_num) hTpos) 2, ?_⟩
  intro k
  have hterm (m : ℕ) (hm : m ∈ Finset.range (2 * k + s + 1)) :
      (N : ℝ) ^ m * ‖p m‖ ≤ B * T ^ (2 * k + s) := by
    have hmle : m ≤ 2 * k + s := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    calc
      _ ≤ (N : ℝ) ^ m * (B * A ^ m) :=
        mul_le_mul_of_nonneg_left (hbound m) (pow_nonneg (Nat.cast_nonneg _) m)
      _ ≤ ((N : ℝ) + 1) ^ m * (B * (max 1 A) ^ m) := by
        gcongr
        · linarith
        · exact le_max_right _ _
      _ = B * T ^ m := by simp only [T, mul_pow]; ring
      _ ≤ B * T ^ (2 * k + s) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hmle) hB.le
  have hcount : ((2 * k + s + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * k + s) := by
    exact_mod_cast (2 * k + s).lt_two_pow_self
  clear_value T
  calc
    ‖splitSeries r t s p k‖ ≤
        ∑ m ∈ Finset.range (2 * k + s + 1), (N : ℝ) ^ m * ‖p m‖ :=
      splitSeries_norm_le r t s p k
    _ ≤ ∑ _m ∈ Finset.range (2 * k + s + 1), B * T ^ (2 * k + s) :=
      Finset.sum_le_sum hterm
    _ = ((2 * k + s + 1 : ℕ) : ℝ) * (B * T ^ (2 * k + s)) := by simp
    _ ≤ (2 : ℝ) ^ (2 * k + s) * (B * T ^ (2 * k + s)) :=
      mul_le_mul_of_nonneg_right hcount (mul_nonneg hB.le (pow_nonneg hTpos.le _))
    _ = B * (2 * T) ^ (2 * k + s) := by rw [mul_pow]; ring
    _ = B * (2 * T) ^ s * ((2 * T) ^ 2) ^ k := by
      rw [← pow_mul, mul_assoc, ← pow_add, add_comm s]

theorem splitSeries_radius_pos (r t : Fin N) (s : ℕ)
    (p : FormalMultilinearSeries 𝕜 (Fin N → 𝕜) 𝕜) (hp : 0 < p.radius) :
    0 < (splitSeries r t s p).radius := by
  obtain ⟨B, A, hB, hA, hbound⟩ := splitSeries_geometric_bound r t s p hp
  let R : ℝ≥0 := ⟨A⁻¹, (inv_pos.mpr hA).le⟩
  have hR : (0 : ℝ≥0∞) < R := by exact_mod_cast inv_pos.mpr hA
  apply hR.trans_le
  apply (splitSeries r t s p).le_radius_of_bound B
  intro k
  calc
    ‖splitSeries r t s p k‖ * (R : ℝ) ^ k ≤ (B * A ^ k) * (A⁻¹) ^ k :=
      mul_le_mul_of_nonneg_right (hbound k) (pow_nonneg R.coe_nonneg k)
    _ = B := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hA.ne', one_pow, mul_one]

/-! ### The retained part of the series -/

/-- The multiplier selecting the retained words. -/
def keepMultiplier (r t : Fin N) (s : ℕ) (m : ℕ) (w : Fin m → Fin N) : 𝕜 :=
  if (List.ofFn w).count t + s ≤ (List.ofFn w).count r then 1 else 0

/-- The retained part of the series. -/
def keepSeries (r t : Fin N) (s : ℕ) (p : FormalMultilinearSeries 𝕜 (Fin N → 𝕜) 𝕜) :
    FormalMultilinearSeries 𝕜 (Fin N → 𝕜) 𝕜 :=
  coordinateSeries p (keepMultiplier r t s)

theorem keepMultiplier_norm_le (r t : Fin N) (s : ℕ) (m : ℕ) (w : Fin m → Fin N) :
    ‖keepMultiplier (𝕜 := 𝕜) r t s m w‖ ≤ 1 := by
  classical
  unfold keepMultiplier
  split_ifs <;> simp

theorem keepSeries_radius_pos (r t : Fin N) (s : ℕ)
    (p : FormalMultilinearSeries 𝕜 (Fin N → 𝕜) 𝕜) (hp : 0 < p.radius) :
    0 < (keepSeries r t s p).radius :=
  coordinateSeries_radius_pos p hp _ 1 zero_le_one (keepMultiplier_norm_le r t s)

/-- The value of one retained word. -/
def keptWordValue (r t : Fin N) (s : ℕ) (p : FormalMultilinearSeries 𝕜 (Fin N → 𝕜) 𝕜)
    (x : Fin N → 𝕜) (σ : Σ m : ℕ, Fin m → Fin N) : 𝕜 :=
  if (List.ofFn σ.2).count t + s ≤ (List.ofFn σ.2).count r then
    coordinateCoefficient (p σ.1) σ.2 * ∏ i, x (σ.2 i)
  else 0

theorem keptWordValue_norm_le (r t : Fin N) (s : ℕ)
    (p : FormalMultilinearSeries 𝕜 (Fin N → 𝕜) 𝕜) (x : Fin N → 𝕜) (m : ℕ)
    (w : Fin m → Fin N) :
    ‖keptWordValue r t s p x ⟨m, w⟩‖ ≤ ‖p m‖ * ‖x‖ ^ m := by
  classical
  unfold keptWordValue
  split_ifs
  · rw [norm_mul, norm_prod]
    have hprod : (∏ i, ‖x (w i)‖) ≤ ‖x‖ ^ m := by
      calc
        _ ≤ ∏ _i : Fin m, ‖x‖ :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_le_pi_norm x (w i))
        _ = ‖x‖ ^ m := by simp
    exact mul_le_mul (coordinateCoefficient_norm_le (p m) w) hprod
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (norm_nonneg _)
  · simp only [norm_zero]
    positivity

theorem keptWordValue_eventually_summable_norm (r t : Fin N) (s : ℕ)
    (p : FormalMultilinearSeries 𝕜 (Fin N → 𝕜) 𝕜) (hp : 0 < p.radius) :
    ∀ᶠ x in 𝓝 (0 : Fin N → 𝕜), Summable (fun σ => ‖keptWordValue r t s p x σ‖) := by
  classical
  obtain ⟨B, A, hB, hA, hbound⟩ := p.le_mul_pow_of_radius_pos hp
  have hnear : ∀ᶠ x in 𝓝 (0 : Fin N → 𝕜), (N : ℝ) * A * ‖x‖ < 1 := by
    have hc : Continuous (fun x : Fin N → 𝕜 => (N : ℝ) * A * ‖x‖) :=
      continuous_const.mul continuous_norm
    exact (isOpen_lt hc continuous_const).mem_nhds (by simp)
  filter_upwards [hnear] with x hx
  apply (summable_sigma_of_nonneg (fun σ => norm_nonneg (keptWordValue r t s p x σ))).mpr
  refine ⟨fun m => (hasSum_fintype (fun w : Fin m → Fin N =>
    ‖keptWordValue r t s p x ⟨m, w⟩‖)).summable, ?_⟩
  have hgeom := (summable_geometric_of_lt_one
    (mul_nonneg (mul_nonneg (by positivity) hA.le) (norm_nonneg x)) hx).mul_left B
  apply Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _)) ?_ hgeom
  intro m
  rw [tsum_fintype]
  calc
    (∑ w : Fin m → Fin N, ‖keptWordValue r t s p x ⟨m, w⟩‖) ≤
        ∑ _w : Fin m → Fin N, (B * A ^ m) * ‖x‖ ^ m := by
      apply Finset.sum_le_sum
      intro w hw
      exact (keptWordValue_norm_le r t s p x m w).trans
        (mul_le_mul_of_nonneg_right (hbound m) (pow_nonneg (norm_nonneg x) m))
    _ = B * ((N : ℝ) * A * ‖x‖) ^ m := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, mul_pow]
      ring

theorem keepSeries_apply_eq_sum_words (r t : Fin N) (s : ℕ)
    (p : FormalMultilinearSeries 𝕜 (Fin N → 𝕜) 𝕜) (m : ℕ) (x : Fin N → 𝕜) :
    keepSeries r t s p m (fun _ => x) =
      ∑ w : Fin m → Fin N, keptWordValue r t s p x ⟨m, w⟩ := by
  classical
  simp only [keepSeries, coordinateSeries, coordinateExpansion_apply]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases h : (List.ofFn w).count t + s ≤ (List.ofFn w).count r <;>
    simp [keepMultiplier, keptWordValue, h]

/-! ### Values after the substitution -/

theorem splitTerm_blowupMap {r t : Fin N} (hrt : r ≠ t) (s : ℕ)
    (p : FormalMultilinearSeries 𝕜 (Fin N → 𝕜) 𝕜) (k m : ℕ) (w : Fin m → Fin N)
    (x : Fin N → 𝕜) :
    x r ^ s * splitTerm r t s p k m w (fun _ => blowupMap r t x) =
      if (splitWord r t s (List.ofFn w)).length = k then
        keptWordValue r t s p x ⟨m, w⟩ else 0 := by
  classical
  by_cases hk : (splitWord r t s (List.ofFn w)).length = k
  · subst k
    by_cases hc : (List.ofFn w).count t + s ≤ (List.ofFn w).count r
    · have hprod := split_word_product hrt s (List.ofFn w) x hc
      rw [list_map_prod_eq_prod_get, List.map_ofFn, List.prod_ofFn] at hprod
      simp only [Function.comp_apply] at hprod
      simp only [splitTerm, hc, and_self, dite_true, Fin.cast_refl,
        ContinuousMultilinearMap.smul_apply, smul_eq_mul, coordinateWord_apply,
        ite_true, keptWordValue, id_eq]
      rw [← hprod]
      ring
    · simp [splitTerm, keptWordValue, hc]
  · simp [splitTerm, hk]

theorem keptWordValue_eq_zero_of_old_degree_large {r t : Fin N} (hrt : r ≠ t) (s : ℕ)
    (p : FormalMultilinearSeries 𝕜 (Fin N → 𝕜) 𝕜) (k m : ℕ) (w : Fin m → Fin N)
    (x : Fin N → 𝕜) (hk : (splitWord r t s (List.ofFn w)).length = k)
    (hm : 2 * k + s < m) :
    keptWordValue r t s p x ⟨m, w⟩ = 0 := by
  classical
  unfold keptWordValue
  split_ifs with hc
  · have hbound := old_degree_le hrt s (List.ofFn w) hc
    rw [List.length_ofFn, hk] at hbound
    exact False.elim (Nat.not_lt_of_ge hbound hm)
  · rfl

/-! ### The pullback identity -/

variable [CompleteSpace 𝕜]

/-- The degree of the split word. -/
def splitDegree (r t : Fin N) (s : ℕ) (σ : Σ m : ℕ, Fin m → Fin N) : ℕ :=
  (splitWord r t s (List.ofFn σ.2)).length

theorem splitSeries_apply_eq_fiber_tsum {r t : Fin N} (hrt : r ≠ t) (s : ℕ)
    (p : FormalMultilinearSeries 𝕜 (Fin N → 𝕜) 𝕜)
    (k : ℕ) (x : Fin N → 𝕜) (hs : Summable (keptWordValue r t s p x)) :
    x r ^ s * splitSeries r t s p k (fun _ => blowupMap r t x) =
      ∑' σ : (splitDegree r t s) ⁻¹' {k}, keptWordValue r t s p x σ.1 := by
  classical
  symm
  rw [tsum_subtype, (hs.indicator ((splitDegree r t s) ⁻¹' {k})).tsum_sigma]
  simp only [tsum_fintype]
  rw [tsum_eq_sum (s := Finset.range (2 * k + s + 1))]
  · simp only [splitSeries, ContinuousMultilinearMap.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro w hw
    simpa only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
      splitDegree] using (splitTerm_blowupMap hrt s p k m w x).symm
  · intro m hm
    apply Finset.sum_eq_zero
    intro w hw
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, splitDegree]
    split_ifs with hk
    · exact keptWordValue_eq_zero_of_old_degree_large hrt s p k m w x hk
        (Nat.lt_of_succ_le (Nat.le_of_not_lt (by simpa only [Finset.mem_range] using hm)))
    · rfl

theorem continuous_blowupMap (r t : Fin N) :
    Continuous (blowupMap (𝕜 := 𝕜) r t) := by
  apply continuous_pi
  intro j
  dsimp only [blowupMap]
  split_ifs
  · exact (continuous_apply _).mul (continuous_apply j)
  · exact continuous_apply j

/-- The sum of the split series at the substituted point, times `x_r ^ s`, is the sum
of the retained part of the original series, on one neighborhood of the origin. -/
theorem split_series_pullback {r t : Fin N} (hrt : r ≠ t) (s : ℕ)
    (p : FormalMultilinearSeries 𝕜 (Fin N → 𝕜) 𝕜) (hp : 0 < p.radius) :
    ∀ᶠ x in 𝓝 (0 : Fin N → 𝕜),
      x r ^ s * (splitSeries r t s p).sum (blowupMap r t x) = (keepSeries r t s p).sum x := by
  have hkeep : ∀ᶠ x in 𝓝 (0 : Fin N → 𝕜),
      HasSum (fun m => keepSeries r t s p m (fun _ => x)) ((keepSeries r t s p).sum x) := by
    simpa only [zero_add] using
      ((keepSeries r t s p).hasFPowerSeriesOnBall
        (keepSeries_radius_pos r t s p hp)).eventually_hasSum
  have hsplit : ∀ᶠ y in 𝓝 (0 : Fin N → 𝕜),
      HasSum (fun k => splitSeries r t s p k (fun _ => y)) ((splitSeries r t s p).sum y) := by
    simpa only [zero_add] using
      ((splitSeries r t s p).hasFPowerSeriesOnBall
        (splitSeries_radius_pos r t s p hp)).eventually_hasSum
  have hzero : blowupMap r t (0 : Fin N → 𝕜) = 0 := by
    ext j
    simp [blowupMap]
  have ht : Tendsto (blowupMap (𝕜 := 𝕜) r t) (𝓝 (0 : Fin N → 𝕜)) (𝓝 (0 : Fin N → 𝕜)) := by
    simpa only [hzero] using (continuous_blowupMap (𝕜 := 𝕜) r t).tendsto (0 : Fin N → 𝕜)
  filter_upwards [keptWordValue_eventually_summable_norm r t s p hp,
    hkeep, ht.eventually hsplit] with x hnorm hk hdesc
  have hs : Summable (keptWordValue r t s p x) := hnorm.of_norm
  have hflat : HasSum (fun m => keepSeries r t s p m (fun _ => x))
      (∑' σ, keptWordValue r t s p x σ) := by
    apply hs.hasSum.sigma
    intro m
    rw [keepSeries_apply_eq_sum_words]
    exact hasSum_fintype _
  have hgroup := hs.hasSum.tsum_fiberwise (splitDegree r t s)
  have hregroup : HasSum (fun k => x r ^ s * splitSeries r t s p k (fun _ => blowupMap r t x))
      (∑' σ, keptWordValue r t s p x σ) :=
    hgroup.congr_fun (fun k => splitSeries_apply_eq_fiber_tsum hrt s p k x hs)
  exact ((hdesc.mul_left (x r ^ s)).unique hregroup).trans (hflat.unique hk)

end Hilbert16.SetCells.Series
