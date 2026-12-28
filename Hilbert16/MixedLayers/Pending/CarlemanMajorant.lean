import Mathlib.Analysis.Calculus.Deriv.Pow
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.MixedLayers.CarlemanBasic
/-!
# Majorant of summed forest values
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set

/- Proof sketch. Put `Z t = ‖V.start‖ + ∫ s in 0..t, ℓ s`. From `hq`, `0 ≤ ℓ s` on `[0,1]`
(a tsum of nonnegative terms is `≤ ℓ s`), so `Z` is monotone on `[0,1]`, `Z t ≤ ρ`, and
`Z` has derivative `ℓ` on `(0,1)` (FTC, `ℓ` continuous). Prove by induction on `n`:
for all `k`, every `t ∈ [0,1]` and every finset `A : Finset (X k)` with `D.events F ≤ n`
on `A`, `∑ F ∈ A, ‖V.value k F t‖ ≤ Z t ^ k`.
* `k = 0`: `X 0 ≃ Unit` (`D.zero`), `value_zero` gives `1 = Z t ^ 0`.
* `k + 1`: transport `A` along `D.split k`. The leaf part (at most one element) has norm
  `exp (-(ω t))^(k+1) ‖start‖^(k+1) ≤ ‖start‖^(k+1)` (`damping_nonneg`). An event element
  `⟨slot, e, F⟩` has `events F ≤ n - 1` (`events_event`; at `n = 0` only the leaf exists,
  `events_leaf`). By `value_event` and `intervalIntegral.norm_integral_le_of_norm_le`
  (the propagator has norm `≤ 1` for `s ≤ t`), its norm is `≤ ∫ s in 0..t, ‖rate e s‖ * ‖value F s‖`.
  Sum the finitely many integrals (`intervalIntegral.integral_finset_sum`; integrands
  continuous), group by `(slot, e)` and use the induction hypothesis on each fibre:
  `≤ ∫ s in 0..t, ∑ slot, ∑ e ∈ E, ‖rate e s‖ * Z s ^ (k + arity e)
     ≤ ∫ s in 0..t, (k + 1) * Z s ^ k * ℓ s`
  (`Z s ≤ ρ`, `hq`, `sum_le_tsum`). By FTC this equals `Z t ^ (k+1) - ‖start‖ ^ (k+1)`
  (`Z 0 = ‖start‖`). Add the leaf bound.
Every finset has a maximal event count, so all partial sums are `≤ Z t ^ k`; conclude with
`summable_of_sum_le` and `tsum_le_of_sum_le`. -/
/-- With an integrated rate bound at radius `ρ` and small total size, the forest values
with `k` slots are absolutely summable, with sum at most the `k`-th power of the scalar
majorant `‖start‖ + ∫ ℓ`. -/
theorem LatestEventValues.norm_sum_le {ι : Type} {arity : ι → ℕ} {inputs : Bool}
    {X : ℕ → Type} {D : LatestEventSplit ι arity inputs X} (V : LatestEventValues D)
    {ℓ : ℝ → ℝ} (hℓ : ContinuousOn ℓ (Icc 0 1)) {ρ : ℝ} (hρ : 0 < ρ)
    (hq : RateBound arity V.rate ℓ ρ) (hsmall : ‖V.start‖ + ∫ s in (0 : ℝ)..1, ℓ s ≤ ρ) :
    ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, Summable (fun F : X k => ‖V.value k F t‖) ∧
      ∑' F : X k, ‖V.value k F t‖ ≤ (‖V.start‖ + ∫ s in (0 : ℝ)..t, ℓ s) ^ k := by
  classical
  have hℓ0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ s := by
    intro s hs
    exact (tsum_nonneg fun e => mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le _)).trans
      (hq s hs).2
  let Z : ℝ → ℝ := fun t => ‖V.start‖ + ∫ s in (0 : ℝ)..t, ℓ s
  have hℓint : IntervalIntegrable ℓ MeasureTheory.volume 0 1 :=
    (hℓ.mono (Icc_subset_Icc le_rfl le_rfl)).intervalIntegrable_of_Icc zero_le_one
  have hZnonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Z t := by
    intro t ht
    have hint : 0 ≤ ∫ s in (0 : ℝ)..t, ℓ s :=
      intervalIntegral.integral_nonneg ht.1 (fun s hs => hℓ0 s ⟨hs.1, hs.2.trans ht.2⟩)
    dsimp [Z]
    positivity
  have hZmono : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → Z s ≤ Z t := by
    intro s hs t ht hst
    dsimp [Z]
    have hℓintt : IntervalIntegrable ℓ MeasureTheory.volume 0 t :=
      (hℓ.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    gcongr
    apply intervalIntegral.integral_mono_interval le_rfl hs.1 hst
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
      exact hℓ0 u ⟨hu.1.le, hu.2.trans ht.2⟩
    · exact hℓintt
  have hZrho : ∀ t ∈ Icc (0 : ℝ) 1, Z t ≤ ρ := by
    intro t ht
    exact (hZmono t ht 1 ⟨zero_le_one, le_rfl⟩ ht.2).trans (by simpa [Z] using hsmall)
  have hZ0 : Z 0 = ‖V.start‖ := by simp [Z]
  have hZcont : ContinuousOn Z (Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hℓint
      (show (0 : ℝ) ∈ uIcc 0 1 by simp)
    rw [uIcc_of_le zero_le_one] at h
    exact continuousOn_const.add h
  have hZderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt Z (ℓ x) x := by
    intro x hx
    have hint : IntervalIntegrable ℓ MeasureTheory.volume 0 x :=
      (hℓ.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le
    have hmeas : StronglyMeasurableAtFilter ℓ (nhds x) :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hℓ.mono Ioo_subset_Icc_self) x hx
    have hcont : ContinuousAt ℓ x := hℓ.continuousAt (Icc_mem_nhds hx.1 hx.2)
    exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).const_add _
  have hpow : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      ∫ s in (0 : ℝ)..t, ((k + 1 : ℕ) : ℝ) * Z s ^ k * ℓ s =
        Z t ^ (k + 1) - ‖V.start‖ ^ (k + 1) := by
    intro k t ht
    have hcontF : ContinuousOn (fun s => ((k + 1 : ℕ) : ℝ) * Z s ^ k * ℓ s) (Icc 0 t) :=
      ((continuousOn_const.mul ((hZcont.mono (Icc_subset_Icc le_rfl ht.2)).pow k)).mul
        (hℓ.mono (Icc_subset_Icc le_rfl ht.2)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => Z s ^ (k + 1)) ht.1
      ((hZcont.mono (Icc_subset_Icc le_rfl ht.2)).pow (k + 1))
      (fun x hx => by
        have h := HasDerivAt.pow (hZderiv x ⟨hx.1, hx.2.trans_le ht.2⟩) (k + 1)
        simp only [Nat.add_sub_cancel] at h
        convert h using 1 <;> first | rfl | (push_cast; ring) | (funext s; rfl))
      (hcontF.intervalIntegrable_of_Icc ht.1), hZ0]
  have hev : ∀ k (slot : Fin (k + 1)) (e : ι) (F : X (k + arity e)), ∀ t ∈ Icc (0 : ℝ) 1,
      ‖V.value (k + 1) ((D.split k).symm (Sum.inr ⟨slot, e, F⟩)) t‖ ≤
        ∫ s in (0 : ℝ)..t, ‖V.rate e s‖ * ‖V.value (k + arity e) F s‖ := by
    intro k slot e F t ht
    rw [V.value_event k slot e F t ht.1]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    have hr := V.rate_continuous e
    have hv := V.value_continuous (k + arity e) F
    apply intervalIntegral.integral_mono_on ht.1
    · exact (by fun_prop : Continuous fun s : ℝ => ‖(Real.exp (-(((k : ℝ) + 1) * V.damping *
        (t - s))) : ℂ) * (V.rate e s * V.value (k + arity e) F s)‖).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun s : ℝ =>
        ‖V.rate e s‖ * ‖V.value (k + arity e) F s‖).intervalIntegrable _ _
    · intro s hs
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-(((k : ℝ) + 1) * V.damping * (t - s))) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have h1 : 0 ≤ ((k : ℝ) + 1) * V.damping := by
          have := V.damping_nonneg
          positivity
        nlinarith [hs.2]
      have h0 : 0 ≤ ‖V.rate e s‖ * ‖V.value (k + arity e) F s‖ := by positivity
      nlinarith
  have hzero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ A : Finset (X 0),
      ∑ F ∈ A, ‖V.value 0 F t‖ ≤ Z t ^ 0 := by
    intro t ht A
    have hcard : A.card ≤ 1 := by
      calc
        A.card = (A.map D.zero.toEmbedding).card := by simp
        _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = 1 := by simp
    have hsum : (∑ F ∈ A, ‖V.value 0 F t‖) = (A.card : ℝ) := by
      calc
        _ = ∑ _F ∈ A, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro F hF
          simp [V.value_zero]
        _ = (A.card : ℝ) := by simp
    rw [hsum]
    simpa using (show (A.card : ℝ) ≤ 1 by exact_mod_cast hcard)
  have hfinite : ∀ n : ℕ, ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ A : Finset (X k),
      (∀ F ∈ A, D.events F ≤ n) → ∑ F ∈ A, ‖V.value k F t‖ ≤ Z t ^ k := by
    intro n
    induction n with
    | zero =>
      intro k t ht A hA
      cases k with
      | zero =>
        simpa using hzero t ht A
      | succ k =>
        let E := D.split k
        let B := A.map E.toEmbedding
        let L := B.toLeft
        let R := B.toRight
        have hB : ∀ z ∈ B, D.events (E.symm z) ≤ 0 := by
          intro z hz
          rcases Finset.mem_map.mp hz with ⟨F, hF, rfl⟩
          simpa using hA F hF
        have hRempty : R = ∅ := by
          ext y
          constructor
          · intro hy
            have hy' : D.events (E.symm (Sum.inr y)) ≤ 0 :=
              hB _ (by simpa [R] using hy)
            rw [D.events_event] at hy'
            omega
          · simp
        have hsumdecomp :
            (∑ F ∈ A, ‖V.value (k + 1) F t‖) =
              (∑ u ∈ L, ‖V.value (k + 1) (E.symm (Sum.inl u)) t‖) +
                ∑ y ∈ R, ‖V.value (k + 1) (E.symm (Sum.inr y)) t‖ := by
          calc
            _ = ∑ z ∈ B, ‖V.value (k + 1) (E.symm z) t‖ := by
              symm
              rw [Finset.sum_map]
              simp [E]
            _ = _ := by
              rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
        have hstart : ‖V.start‖ ≤ Z t := by
          dsimp [Z]
          have hi : 0 ≤ ∫ s in (0 : ℝ)..t, ℓ s :=
            intervalIntegral.integral_nonneg ht.1 (fun s hs => hℓ0 s ⟨hs.1, hs.2.trans ht.2⟩)
          linarith
        have hleaf :
            (∑ u ∈ L, ‖V.value (k + 1) (E.symm (Sum.inl u)) t‖) ≤ ‖V.start‖ ^ (k + 1) := by
          have hcard : L.card ≤ 1 := Finset.card_le_one_of_subsingleton L
          have hterm : ∀ u ∈ L,
              ‖V.value (k + 1) (E.symm (Sum.inl u)) t‖ ≤ ‖V.start‖ ^ (k + 1) := by
            intro u hu
            rw [V.value_leaf]
            have hexp : Real.exp (-(V.damping * t)) ≤ 1 := by
              apply Real.exp_le_one_iff.mpr
              nlinarith [V.damping_nonneg, ht.1]
            rw [norm_pow, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
            rw [mul_pow]
            calc
              Real.exp (-(V.damping * t)) ^ (k + 1) * ‖V.start‖ ^ (k + 1) ≤
                  1 * ‖V.start‖ ^ (k + 1) := by
                    gcongr
                    exact pow_le_one₀ (Real.exp_pos _).le hexp
              _ = ‖V.start‖ ^ (k + 1) := by ring
          calc
            _ ≤ ∑ _u ∈ L, ‖V.start‖ ^ (k + 1) := Finset.sum_le_sum hterm
            _ = (L.card : ℝ) * ‖V.start‖ ^ (k + 1) := by simp
            _ ≤ ‖V.start‖ ^ (k + 1) := by
              have hp : 0 ≤ ‖V.start‖ ^ (k + 1) := by positivity
              exact mul_le_of_le_one_left hp (by exact_mod_cast hcard)
        have hleafZ : ‖V.start‖ ^ (k + 1) ≤ Z t ^ (k + 1) :=
          pow_le_pow_left₀ (norm_nonneg _) hstart _
        rw [hsumdecomp, hRempty]
        simp only [Finset.sum_empty, add_zero]
        exact hleaf.trans hleafZ
    | succ n ih =>
      intro k t ht A hA
      cases k with
      | zero =>
        simpa using hzero t ht A
      | succ k =>
        let E := D.split k
        let B := A.map E.toEmbedding
        let L := B.toLeft
        let R := B.toRight
        have hR : ∀ y ∈ R, D.events y.2.2 ≤ n := by
          intro y hy
          have hyB : Sum.inr y ∈ B := by simpa [R] using hy
          rcases Finset.mem_map.mp hyB with ⟨F, hF, hFy⟩
          have h1 := hA F hF
          have h2 : F = E.symm (Sum.inr y) := by
            rw [← hFy]
            simp [E]
          rw [h2] at h1
          have h3 := D.events_event k y.1 y.2.1 y.2.2
          change D.events ((D.split k).symm (Sum.inr y)) ≤ n + 1 at h1
          rw [show y = ⟨y.1, y.2.1, y.2.2⟩ from rfl, h3] at h1
          omega
        have hsumdecomp :
            (∑ F ∈ A, ‖V.value (k + 1) F t‖) =
              (∑ u ∈ L, ‖V.value (k + 1) (E.symm (Sum.inl u)) t‖) +
                ∑ y ∈ R, ‖V.value (k + 1) (E.symm (Sum.inr y)) t‖ := by
          calc
            _ = ∑ z ∈ B, ‖V.value (k + 1) (E.symm z) t‖ := by
              symm
              rw [Finset.sum_map]
              simp [E]
            _ = _ := by
              rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
        have hleaf :
            (∑ u ∈ L, ‖V.value (k + 1) (E.symm (Sum.inl u)) t‖) ≤ ‖V.start‖ ^ (k + 1) := by
          have hcard : L.card ≤ 1 := Finset.card_le_one_of_subsingleton L
          have hterm : ∀ u ∈ L,
              ‖V.value (k + 1) (E.symm (Sum.inl u)) t‖ ≤ ‖V.start‖ ^ (k + 1) := by
            intro u hu
            rw [V.value_leaf]
            have hexp : Real.exp (-(V.damping * t)) ≤ 1 := by
              apply Real.exp_le_one_iff.mpr
              nlinarith [V.damping_nonneg, ht.1]
            rw [norm_pow, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
            rw [mul_pow]
            calc
              Real.exp (-(V.damping * t)) ^ (k + 1) * ‖V.start‖ ^ (k + 1) ≤
                  1 * ‖V.start‖ ^ (k + 1) := by
                    gcongr
                    exact pow_le_one₀ (Real.exp_pos _).le hexp
              _ = ‖V.start‖ ^ (k + 1) := by ring
          calc
            _ ≤ ∑ _u ∈ L, ‖V.start‖ ^ (k + 1) := Finset.sum_le_sum hterm
            _ = (L.card : ℝ) * ‖V.start‖ ^ (k + 1) := by simp
            _ ≤ ‖V.start‖ ^ (k + 1) := by
              have hp : 0 ≤ ‖V.start‖ ^ (k + 1) := by positivity
              exact mul_le_of_le_one_left hp (by exact_mod_cast hcard)
        -- pointwise bound on the grouped event sum
        have hinner : ∀ s ∈ Icc (0 : ℝ) 1, ∀ W : Finset ((e : ι) × X (k + arity e)),
            (∀ w ∈ W, D.events w.2 ≤ n) →
            ∑ w ∈ W, ‖V.rate w.1 s‖ * ‖V.value (k + arity w.1) w.2 s‖ ≤ Z s ^ k * ℓ s := by
          intro s hs W hW
          rw [← Finset.sigma_image_fst_preimage_mk W, Finset.sum_sigma]
          have hZs := hZnonneg s hs
          calc
            _ ≤ ∑ e ∈ W.image Sigma.fst, ‖V.rate e s‖ * ρ ^ arity e * Z s ^ k := by
              apply Finset.sum_le_sum
              intro e he
              dsimp only
              rw [← Finset.mul_sum]
              have hfib := ih (k + arity e) s hs
                (W.preimage (Sigma.mk (β := fun e => X (k + arity e)) e) sigma_mk_injective.injOn)
                (fun F hF => hW ⟨e, F⟩ (Finset.mem_preimage.mp hF))
              calc
                _ ≤ ‖V.rate e s‖ * Z s ^ (k + arity e) :=
                  mul_le_mul_of_nonneg_left hfib (norm_nonneg _)
                _ ≤ ‖V.rate e s‖ * (ρ ^ arity e * Z s ^ k) := by
                  rw [pow_add, mul_comm (Z s ^ k)]
                  gcongr
                  exact hZrho s hs
                _ = _ := by ring
            _ = (∑ e ∈ W.image Sigma.fst, ‖V.rate e s‖ * ρ ^ arity e) * Z s ^ k := by
              rw [Finset.sum_mul]
            _ ≤ ℓ s * Z s ^ k := by
              gcongr
              exact ((hq s hs).1.sum_le_tsum _ (fun e _ => by positivity)).trans (hq s hs).2
            _ = Z s ^ k * ℓ s := mul_comm _ _
        have houter : ∀ s ∈ Icc (0 : ℝ) 1,
            ∑ y ∈ R, ‖V.rate y.2.1 s‖ * ‖V.value (k + arity y.2.1) y.2.2 s‖ ≤
              ((k + 1 : ℕ) : ℝ) * Z s ^ k * ℓ s := by
          intro s hs
          rw [← Finset.sigma_image_fst_preimage_mk R, Finset.sum_sigma]
          have hnn : 0 ≤ Z s ^ k * ℓ s := mul_nonneg (pow_nonneg (hZnonneg s hs) _) (hℓ0 s hs)
          calc
            _ ≤ ∑ _slot ∈ R.image Sigma.fst, Z s ^ k * ℓ s := by
              apply Finset.sum_le_sum
              intro slot _
              exact hinner s hs _ (fun w hw => hR ⟨slot, w⟩ (by simpa using hw))
            _ = ((R.image Sigma.fst).card : ℝ) * (Z s ^ k * ℓ s) := by simp
            _ ≤ ((k + 1 : ℕ) : ℝ) * (Z s ^ k * ℓ s) := by
              gcongr
              exact_mod_cast (Finset.card_le_univ _).trans (by simp)
            _ = _ := by ring
        have hcontg : ∀ y : (_ : Fin (k + 1)) × (e : ι) × X (k + arity e),
            Continuous fun s => ‖V.rate y.2.1 s‖ * ‖V.value (k + arity y.2.1) y.2.2 s‖ := by
          intro y
          have hr := V.rate_continuous y.2.1
          have hv := V.value_continuous (k + arity y.2.1) y.2.2
          fun_prop
        have hevents :
            ∑ y ∈ R, ‖V.value (k + 1) (E.symm (Sum.inr y)) t‖ ≤
              Z t ^ (k + 1) - ‖V.start‖ ^ (k + 1) := by
          calc
            _ ≤ ∑ y ∈ R, ∫ s in (0 : ℝ)..t,
                ‖V.rate y.2.1 s‖ * ‖V.value (k + arity y.2.1) y.2.2 s‖ := by
              apply Finset.sum_le_sum
              intro y _
              exact hev k y.1 y.2.1 y.2.2 t ht
            _ = ∫ s in (0 : ℝ)..t, ∑ y ∈ R,
                ‖V.rate y.2.1 s‖ * ‖V.value (k + arity y.2.1) y.2.2 s‖ := by
              rw [intervalIntegral.integral_finsetSum]
              intro y _
              exact (hcontg y).intervalIntegrable _ _
            _ ≤ ∫ s in (0 : ℝ)..t, ((k + 1 : ℕ) : ℝ) * Z s ^ k * ℓ s := by
              apply intervalIntegral.integral_mono_on ht.1
              · exact (continuous_finsetSum _ fun y _ => hcontg y).intervalIntegrable _ _
              · exact ((continuousOn_const.mul
                  ((hZcont.mono (Icc_subset_Icc le_rfl ht.2)).pow k)).mul
                  (hℓ.mono (Icc_subset_Icc le_rfl ht.2))).intervalIntegrable_of_Icc ht.1
              · intro s hs
                exact houter s ⟨hs.1, hs.2.trans ht.2⟩
            _ = _ := hpow k t ht
        rw [hsumdecomp]
        linarith
  intro k t ht
  have hparts : ∀ A : Finset (X k), ∑ F ∈ A, ‖V.value k F t‖ ≤ Z t ^ k := by
    intro A
    apply hfinite (A.sup fun F => D.events F) k t ht A
    intro F hF
    exact Finset.le_sup (f := D.events) hF
  refine ⟨summable_of_sum_le (fun F => norm_nonneg _) hparts, ?_⟩
  exact Real.tsum_le_of_sum_le (fun F => norm_nonneg _) hparts


end Hilbert16.MixedLayers
