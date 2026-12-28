import Hilbert16.MixedLayers.CarlemanBasic
import Hilbert16.MixedLayers.Pending.CarlemanMajorant
/-!
# The summed forest values solve the Carleman system
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set MeasureTheory ENNReal

private lemma leaf_sum_eq {ι : Type} {arity : ι → ℕ} {inputs : Bool}
    {X : ℕ → Type} {D : LatestEventSplit ι arity inputs X} (V : LatestEventValues D)
    (k : ℕ) (t : ℝ) :
    (∑' u : {_u : Unit // inputs = true},
      V.value (k + 1) ((D.split k).symm (Sum.inl u)) t) =
    ((Real.exp (-(V.damping * t)) : ℂ) * V.start) ^ (k + 1) := by
  by_cases h : inputs = true
  · have : Unique {_u : Unit // inputs = true} :=
      ⟨⟨⟨(), h⟩⟩, fun ⟨(), _⟩ => rfl⟩
    rw [(hasSum_unique _).tsum_eq, V.value_leaf]
  · have : IsEmpty {_u : Unit // inputs = true} :=
      ⟨fun ⟨_, hu⟩ => h hu⟩
    rw [tsum_empty]
    have hstart : V.start = 0 := V.start_inputs (Bool.eq_false_iff.2 h)
    rw [hstart, mul_zero, zero_pow (Nat.succ_ne_zero k)]

private lemma norm_sum_le_rho {ι : Type} {arity : ι → ℕ} {inputs : Bool}
    {X : ℕ → Type} {D : LatestEventSplit ι arity inputs X} (V : LatestEventValues D)
    {ℓ : ℝ → ℝ} (hℓ : ContinuousOn ℓ (Icc 0 1)) {ρ : ℝ} (hρ : 0 < ρ)
    (hq : RateBound arity V.rate ℓ ρ) (hsmall : ‖V.start‖ + ∫ s in (0 : ℝ)..1, ℓ s ≤ ρ)
    (m : ℕ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    ‖V.sum m s‖ ≤ ρ ^ m := by
  obtain ⟨hsum, hle⟩ := V.norm_sum_le hℓ hρ hq hsmall m s hs
  have hℓ0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ u := fun u hu =>
    (tsum_nonneg fun e => by positivity).trans (hq u hu).2
  have hZ0 : 0 ≤ ‖V.start‖ + ∫ u in (0 : ℝ)..s, ℓ u := by
    have : 0 ≤ ∫ u in (0 : ℝ)..s, ℓ u := intervalIntegral.integral_nonneg hs.1
      (fun u hu => hℓ0 u ⟨hu.1, hu.2.trans hs.2⟩)
    positivity
  have hZle : ‖V.start‖ + ∫ u in (0 : ℝ)..s, ℓ u ≤ ρ := by
    refine le_trans ?_ hsmall
    gcongr
    apply intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
      exact hℓ0 u ⟨hu.1.le, hu.2⟩
    · exact (hℓ.mono (Icc_subset_Icc le_rfl le_rfl)).intervalIntegrable_of_Icc zero_le_one
  calc ‖V.sum m s‖ ≤ ∑' F : X m, ‖V.value m F s‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ _ := hle
    _ ≤ ρ ^ m := pow_le_pow_left₀ hZ0 hZle m

private lemma summable_rate_sum {ι : Type} {arity : ι → ℕ} {inputs : Bool}
    {X : ℕ → Type} {D : LatestEventSplit ι arity inputs X} (V : LatestEventValues D)
    {ℓ : ℝ → ℝ} (hℓ : ContinuousOn ℓ (Icc 0 1)) {ρ : ℝ} (hρ : 0 < ρ)
    (hq : RateBound arity V.rate ℓ ρ) (hsmall : ‖V.start‖ + ∫ s in (0 : ℝ)..1, ℓ s ≤ ρ)
    (k : ℕ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    Summable (fun e : ι => V.rate e s * V.sum (k + arity e) s) := by
  obtain ⟨hsum, -⟩ := hq s hs
  refine Summable.of_norm_bounded (hsum.mul_left (ρ ^ k)) (fun e => ?_)
  rw [norm_mul]
  calc ‖V.rate e s‖ * ‖V.sum (k + arity e) s‖
      ≤ ‖V.rate e s‖ * (ρ ^ k * ρ ^ arity e) := by
        rw [← pow_add]; exact mul_le_mul_of_nonneg_left (norm_sum_le_rho V hℓ hρ hq hsmall (k + arity e) hs) (norm_nonneg _)
    _ = ρ ^ k * (‖V.rate e s‖ * ρ ^ arity e) := by ring

private lemma summable_norm_event {ι : Type} {arity : ι → ℕ} {inputs : Bool}
    {X : ℕ → Type} {D : LatestEventSplit ι arity inputs X} (V : LatestEventValues D)
    {ℓ : ℝ → ℝ} (hℓ : ContinuousOn ℓ (Icc 0 1)) {ρ : ℝ} (hρ : 0 < ρ)
    (hq : RateBound arity V.rate ℓ ρ) (hsmall : ‖V.start‖ + ∫ s in (0 : ℝ)..1, ℓ s ≤ ρ)
    (k : ℕ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    Summable (fun (eF : (e : ι) × X (k + arity e)) =>
      ‖V.rate eF.1 s‖ * ‖V.value (k + arity eF.1) eF.2 s‖) := by
  rw [summable_sigma_of_nonneg (fun _ => by positivity)]
  refine ⟨fun e => ((V.norm_sum_le hℓ hρ hq hsmall (k + arity e) s hs).1).mul_left ‖V.rate e s‖, ?_⟩
  have hle : (fun e => ∑' F : X (k + arity e), ‖V.rate e s‖ * ‖V.value (k + arity e) F s‖)
      ≤ fun e => ρ ^ k * (‖V.rate e s‖ * ρ ^ arity e) := by
    intro e
    dsimp
    rw [tsum_mul_left]
    have h_sum_le := (V.norm_sum_le hℓ hρ hq hsmall (k + arity e) s hs).2
    have hℓ0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ u := fun u hu =>
      (tsum_nonneg fun e => by positivity).trans (hq u hu).2
    have hZ0 : 0 ≤ ‖V.start‖ + ∫ u in (0 : ℝ)..s, ℓ u := by
      have : 0 ≤ ∫ u in (0 : ℝ)..s, ℓ u := intervalIntegral.integral_nonneg hs.1
        (fun u hu => hℓ0 u ⟨hu.1, hu.2.trans hs.2⟩)
      positivity
    have hZle : ‖V.start‖ + ∫ u in (0 : ℝ)..s, ℓ u ≤ ρ := by
      refine le_trans ?_ hsmall
      gcongr
      apply intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
        exact hℓ0 u ⟨hu.1.le, hu.2⟩
      · exact (hℓ.mono (Icc_subset_Icc le_rfl le_rfl)).intervalIntegrable_of_Icc zero_le_one
    calc ‖V.rate e s‖ * (∑' F, ‖V.value (k + arity e) F s‖)
        ≤ ‖V.rate e s‖ * ρ ^ (k + arity e) :=
          mul_le_mul_of_nonneg_left (h_sum_le.trans (pow_le_pow_left₀ hZ0 hZle _)) (norm_nonneg _)
      _ = ρ ^ k * (‖V.rate e s‖ * ρ ^ arity e) := by rw [pow_add]; ring
  refine Summable.of_nonneg_of_le (fun e => tsum_nonneg fun F => by positivity) hle ?_
  obtain ⟨hsum, -⟩ := hq s hs
  exact hsum.mul_left (ρ ^ k)

private lemma event_sum_regroup {ι : Type} {arity : ι → ℕ} {inputs : Bool}
    {X : ℕ → Type} {D : LatestEventSplit ι arity inputs X} (V : LatestEventValues D)
    {ℓ : ℝ → ℝ} (hℓ : ContinuousOn ℓ (Icc 0 1)) {ρ : ℝ} (hρ : 0 < ρ)
    (hq : RateBound arity V.rate ℓ ρ) (hsmall : ‖V.start‖ + ∫ s in (0 : ℝ)..1, ℓ s ≤ ρ)
    (k : ℕ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    (∑' (p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e))),
      V.rate p.2.1 s * V.value (k + arity p.2.1) p.2.2 s) =
    ((k : ℂ) + 1) * ∑' e : ι, V.rate e s * V.sum (k + arity e) s := by
  have h_norm := summable_norm_event V hℓ hρ hq hsmall k hs
  have h_eF : Summable (fun (eF : (e : ι) × X (k + arity e)) =>
      V.rate eF.1 s * V.value (k + arity eF.1) eF.2 s) := by
    refine Summable.of_norm_bounded h_norm (fun eF => ?_)
    rw [norm_mul]
  have h_p : Summable (fun (p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e))) =>
      V.rate p.2.1 s * V.value (k + arity p.2.1) p.2.2 s) := by
    have h_p_norm : Summable (fun (p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e))) =>
        ‖V.rate p.2.1 s * V.value (k + arity p.2.1) p.2.2 s‖) := by
      rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
      refine ⟨fun _ => ?_, (hasSum_fintype _).summable⟩
      refine Summable.of_norm_bounded h_norm (fun eF => ?_)
      rw [norm_norm, norm_mul]
    exact h_p_norm.of_norm
  have h_sig := Summable.tsum_sigma (γ := fun (_ : Fin (k + 1)) => (e : ι) × X (k + arity e))
    (f := fun p => V.rate p.2.1 s * V.value (k + arity p.2.1) p.2.2 s) h_p
  rw [h_sig]
  have h_const : ∀ slot : Fin (k + 1),
      (∑' (eF : (e : ι) × X (k + arity e)), (fun p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e)) =>
        V.rate p.2.1 s * V.value (k + arity p.2.1) p.2.2 s) ⟨slot, eF⟩) =
      ∑' e : ι, V.rate e s * V.sum (k + arity e) s := by
    intro slot
    dsimp only
    have h_sig_eF := Summable.tsum_sigma (γ := fun (e : ι) => X (k + arity e))
      (f := fun eF => V.rate eF.1 s * V.value (k + arity eF.1) eF.2 s) h_eF
    rw [h_sig_eF]
    congr 1; ext e
    dsimp only
    rw [LatestEventValues.sum, tsum_mul_left]
  have h_funext : (fun slot : Fin (k + 1) => ∑' (eF : (e : ι) × X (k + arity e)),
      (fun p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e)) =>
        V.rate p.2.1 s * V.value (k + arity p.2.1) p.2.2 s) ⟨slot, eF⟩) =
      fun _ => ∑' e : ι, V.rate e s * V.sum (k + arity e) s := funext h_const
  rw [h_funext]
  rw [tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  push_cast; rfl

private noncomputable def eventTerm {ι : Type} {arity : ι → ℕ} {inputs : Bool}
    {X : ℕ → Type} {D : LatestEventSplit ι arity inputs X} (V : LatestEventValues D)
    (k : ℕ) (t : ℝ) (p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e))) (s : ℝ) : ℂ :=
  (Real.exp (-(((k : ℝ) + 1) * V.damping * (t - s))) : ℂ) *
    (V.rate p.2.1 s * V.value (k + arity p.2.1) p.2.2 s)

private lemma eventTerm_continuous {ι : Type} {arity : ι → ℕ} {inputs : Bool}
    {X : ℕ → Type} {D : LatestEventSplit ι arity inputs X} (V : LatestEventValues D)
    (k : ℕ) (t : ℝ) (p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e))) :
    Continuous (eventTerm V k t p) := by
  refine Continuous.mul ?_ (Continuous.mul (V.rate_continuous p.2.1) (V.value_continuous (k + arity p.2.1) p.2.2))
  exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.sub continuous_id)).neg)

private lemma norm_exp_damping_le_one {ι : Type} {arity : ι → ℕ} {inputs : Bool}
    {X : ℕ → Type} {D : LatestEventSplit ι arity inputs X} (V : LatestEventValues D)
    (k : ℕ) {t s : ℝ} (hst : s ≤ t) :
    ‖(Real.exp (-(((k : ℝ) + 1) * V.damping * (t - s))) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_of_nonneg (Real.exp_pos _).le]
  have harg : -(((k : ℝ) + 1) * V.damping * (t - s)) ≤ 0 := by
    rw [neg_nonpos]
    have h1 : 0 ≤ (k : ℝ) + 1 := by positivity
    have h2 : 0 ≤ V.damping := V.damping_nonneg
    have h3 : 0 ≤ t - s := sub_nonneg.2 hst
    exact mul_nonneg (mul_nonneg h1 h2) h3
  exact (Real.exp_le_exp.2 harg).trans (by simp)

private lemma norm_eventTerm_le {ι : Type} {arity : ι → ℕ} {inputs : Bool}
    {X : ℕ → Type} {D : LatestEventSplit ι arity inputs X} (V : LatestEventValues D)
    (k : ℕ) {t s : ℝ} (hst : s ≤ t)
    (p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e))) :
    ‖eventTerm V k t p s‖ ≤ ‖V.rate p.2.1 s‖ * ‖V.value (k + arity p.2.1) p.2.2 s‖ := by
  dsimp [eventTerm]
  rw [norm_mul, norm_mul]
  have h1 := norm_exp_damping_le_one V k hst
  calc ‖(Real.exp (-(((k : ℝ) + 1) * V.damping * (t - s))) : ℂ)‖ * (‖V.rate p.2.1 s‖ * ‖V.value (k + arity p.2.1) p.2.2 s‖)
      ≤ 1 * (‖V.rate p.2.1 s‖ * ‖V.value (k + arity p.2.1) p.2.2 s‖) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖V.rate p.2.1 s‖ * ‖V.value (k + arity p.2.1) p.2.2 s‖ := one_mul _

private lemma tsum_eventTerm_eq {ι : Type} {arity : ι → ℕ} {inputs : Bool}
    {X : ℕ → Type} {D : LatestEventSplit ι arity inputs X} (V : LatestEventValues D)
    [Countable ι] [∀ k, Countable (X k)]
    {ℓ : ℝ → ℝ} (hℓ : ContinuousOn ℓ (Icc 0 1)) {ρ : ℝ} (hρ : 0 < ρ)
    (hq : RateBound arity V.rate ℓ ρ) (hsmall : ‖V.start‖ + ∫ s in (0 : ℝ)..1, ℓ s ≤ ρ)
    (k : ℕ) (t : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    (∑' (p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e))), eventTerm V k t p s) =
    (Real.exp (-(((k : ℝ) + 1) * V.damping * (t - s))) : ℂ) *
      (((k : ℂ) + 1) * ∑' e : ι, V.rate e s * V.sum (k + arity e) s) := by
  dsimp [eventTerm]
  rw [tsum_mul_left, event_sum_regroup V hℓ hρ hq hsmall k hs]

/-- The summed forest values solve the Carleman integral system with the
homogeneous leaf term, and its integrands are interval integrable. -/
theorem LatestEventValues.sum_succ {ι : Type} {arity : ι → ℕ} {inputs : Bool}
    {X : ℕ → Type} {D : LatestEventSplit ι arity inputs X} (V : LatestEventValues D)
    [Countable ι] [∀ k, Countable (X k)]
    {ℓ : ℝ → ℝ} (hℓ : ContinuousOn ℓ (Icc 0 1)) {ρ : ℝ} (hρ : 0 < ρ)
    (hq : RateBound arity V.rate ℓ ρ) (hsmall : ‖V.start‖ + ∫ s in (0 : ℝ)..1, ℓ s ≤ ρ) :
    ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun s => (Real.exp (-(((k : ℝ) + 1) * V.damping * (t - s))) : ℂ) *
        (((k : ℂ) + 1) * ∑' e, V.rate e s * V.sum (k + arity e) s)) volume 0 t ∧
      V.sum (k + 1) t = ((Real.exp (-(V.damping * t)) : ℂ) * V.start) ^ (k + 1) +
        ∫ s in (0 : ℝ)..t, (Real.exp (-(((k : ℝ) + 1) * V.damping * (t - s))) : ℂ) *
          (((k : ℂ) + 1) * ∑' e, V.rate e s * V.sum (k + arity e) s) := by
  intro k t ht
  have h_meas : ∀ p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e)),
      AEStronglyMeasurable (eventTerm V k t p) (volume.restrict (Ioc 0 t)) := fun p =>
    (eventTerm_continuous V k t p).stronglyMeasurable.aestronglyMeasurable
  have h_aemeas : ∀ p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e)),
      AEMeasurable (fun s => ‖eventTerm V k t p s‖ₑ) (volume.restrict (Ioc 0 t)) := fun p =>
    (eventTerm_continuous V k t p).measurable.enorm.aemeasurable
  have h_lintegral_tsum_lt : (∫⁻ s in Ioc 0 t, ∑' p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e)),
      ‖eventTerm V k t p s‖ₑ) < ⊤ := by
    have h_pt : ∀ s ∈ Ioc 0 t, (∑' p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e)),
        ‖eventTerm V k t p s‖ₑ) ≤ ((k + 1 : ℕ) : ENNReal) * (ENNReal.ofReal ρ ^ k) * ‖ℓ s‖ₑ := by
      intro s hs
      have hs_icc : s ∈ Icc 0 1 := ⟨hs.1.le, hs.2.trans ht.2⟩
      have h_bound_p : ∀ p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e)),
          ‖eventTerm V k t p s‖ₑ ≤ ‖V.rate p.2.1 s‖ₑ * ‖V.value (k + arity p.2.1) p.2.2 s‖ₑ := by
        intro p
        dsimp [eventTerm]
        rw [enorm_mul, enorm_mul]
        have h1 : ‖(Real.exp (-(((k : ℝ) + 1) * V.damping * (t - s))) : ℂ)‖ₑ ≤ 1 := by
          rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (norm_exp_damping_le_one V k hs.2)
        calc ‖(Real.exp (-(((k : ℝ) + 1) * V.damping * (t - s))) : ℂ)‖ₑ * (‖V.rate p.2.1 s‖ₑ * ‖V.value (k + arity p.2.1) p.2.2 s‖ₑ)
            ≤ 1 * (‖V.rate p.2.1 s‖ₑ * ‖V.value (k + arity p.2.1) p.2.2 s‖ₑ) := by gcongr
          _ = ‖V.rate p.2.1 s‖ₑ * ‖V.value (k + arity p.2.1) p.2.2 s‖ₑ := one_mul _
      have h_sum_le : (∑' p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e)), ‖eventTerm V k t p s‖ₑ)
          ≤ ∑' p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e)),
            ‖V.rate p.2.1 s‖ₑ * ‖V.value (k + arity p.2.1) p.2.2 s‖ₑ :=
        ENNReal.tsum_le_tsum h_bound_p
      refine h_sum_le.trans ?_
      rw [ENNReal.tsum_sigma']
      have h_slot : ∀ slot : Fin (k + 1),
          (∑' eF : (e : ι) × X (k + arity e), ‖V.rate eF.1 s‖ₑ * ‖V.value (k + arity eF.1) eF.2 s‖ₑ)
          ≤ (ENNReal.ofReal ρ ^ k) * ‖ℓ s‖ₑ := by
        intro slot
        rw [ENNReal.tsum_sigma']
        have h_e : ∀ e : ι, (∑' F : X (k + arity e), ‖V.rate e s‖ₑ * ‖V.value (k + arity e) F s‖ₑ)
            = ‖V.rate e s‖ₑ * ∑' F : X (k + arity e), ‖V.value (k + arity e) F s‖ₑ := fun e =>
          ENNReal.tsum_mul_left
        simp_rw [h_e]
        have h_F_le : ∀ e : ι, (∑' F : X (k + arity e), ‖V.value (k + arity e) F s‖ₑ)
            ≤ (ENNReal.ofReal ρ ^ (k + arity e)) := by
          intro e
          have h_le := (V.norm_sum_le hℓ hρ hq hsmall (k + arity e) s hs_icc).2
          have hℓ0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ u := fun u hu =>
            (tsum_nonneg fun e => by positivity).trans (hq u hu).2
          have hZ0 : 0 ≤ ‖V.start‖ + ∫ u in (0 : ℝ)..s, ℓ u := by
            have : 0 ≤ ∫ u in (0 : ℝ)..s, ℓ u := intervalIntegral.integral_nonneg hs_icc.1
              (fun u hu => hℓ0 u ⟨hu.1, hu.2.trans hs_icc.2⟩)
            positivity
          have hZle' : ‖V.start‖ + ∫ u in (0 : ℝ)..s, ℓ u ≤ ρ := by
            refine le_trans ?_ hsmall
            gcongr
            apply intervalIntegral.integral_mono_interval le_rfl hs_icc.1 hs_icc.2
            · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
              exact hℓ0 u ⟨hu.1.le, hu.2⟩
            · exact (hℓ.mono (Icc_subset_Icc le_rfl le_rfl)).intervalIntegrable_of_Icc zero_le_one
          have h_sum_le' : (∑' F : X (k + arity e), ‖V.value (k + arity e) F s‖) ≤ ρ ^ (k + arity e) :=
            h_le.trans (pow_le_pow_left₀ hZ0 hZle' _)
          have h_tsum_coe : (∑' F : X (k + arity e), ‖V.value (k + arity e) F s‖ₑ)
              = ENNReal.ofReal (∑' F : X (k + arity e), ‖V.value (k + arity e) F s‖) := by
            simp_rw [← ofReal_norm]
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _)
              (V.norm_sum_le hℓ hρ hq hsmall (k + arity e) s hs_icc).1]
          rw [h_tsum_coe, ← ENNReal.ofReal_pow hρ.le]
          exact ENNReal.ofReal_le_ofReal h_sum_le'
        have h_prod : (∑' e : ι, ‖V.rate e s‖ₑ * ∑' F : X (k + arity e), ‖V.value (k + arity e) F s‖ₑ)
            ≤ ∑' e : ι, ‖V.rate e s‖ₑ * (ENNReal.ofReal ρ ^ (k + arity e)) :=
          ENNReal.tsum_le_tsum (fun e => by gcongr; exact h_F_le e)
        refine h_prod.trans ?_
        have h_pow : ∀ e : ι, ‖V.rate e s‖ₑ * (ENNReal.ofReal ρ ^ (k + arity e))
            = (ENNReal.ofReal ρ ^ k) * (‖V.rate e s‖ₑ * (ENNReal.ofReal ρ ^ arity e)) := by
          intro e
          rw [pow_add, mul_left_comm]
        simp_rw [h_pow]
        rw [ENNReal.tsum_mul_left]
        gcongr
        have hq_sum := (hq s hs_icc).2
        have h_tsum_rate : (∑' e : ι, ‖V.rate e s‖ₑ * (ENNReal.ofReal ρ ^ arity e)) ≤ ‖ℓ s‖ₑ := by
          have h_eq : (∑' e : ι, ‖V.rate e s‖ₑ * (ENNReal.ofReal ρ ^ arity e))
              = ENNReal.ofReal (∑' e : ι, ‖V.rate e s‖ * ρ ^ arity e) := by
            have : (fun e => ‖V.rate e s‖ₑ * (ENNReal.ofReal ρ ^ arity e))
                = fun e => ENNReal.ofReal (‖V.rate e s‖ * ρ ^ arity e) := by
              ext e
              rw [← ofReal_norm, ← ofReal_pow hρ.le, ← ENNReal.ofReal_mul (norm_nonneg _)]
            rw [this, ← ofReal_tsum_of_nonneg (fun _ => by positivity) (hq s hs_icc).1]
          rw [h_eq]
          have hℓ0 : 0 ≤ ℓ s := (tsum_nonneg fun e => by positivity).trans hq_sum
          rw [← ofReal_norm, Real.norm_of_nonneg hℓ0]
          exact ENNReal.ofReal_le_ofReal hq_sum
        exact h_tsum_rate
      have h_fin : (∑' slot : Fin (k + 1), ∑' eF : (e : ι) × X (k + arity e),
          ‖V.rate eF.1 s‖ₑ * ‖V.value (k + arity eF.1) eF.2 s‖ₑ)
          ≤ ∑' slot : Fin (k + 1), ((ENNReal.ofReal ρ ^ k) * ‖ℓ s‖ₑ) :=
        ENNReal.tsum_le_tsum h_slot
      refine h_fin.trans ?_
      rw [tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]
    have h_lintegral_tsum_le : (∫⁻ s in Ioc 0 t, ∑' p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e)),
        ‖eventTerm V k t p s‖ₑ) ≤ ∫⁻ s in Ioc 0 t, (((k + 1 : ℕ) : ENNReal) * (ENNReal.ofReal ρ ^ k) * ‖ℓ s‖ₑ) := by
      refine lintegral_mono_ae ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
      exact h_pt s hs
    have h_int_ell : (∫⁻ s in Ioc 0 t, ‖ℓ s‖ₑ) < ⊤ := by
      have h_int_on : IntegrableOn ℓ (Ioc 0 t) volume :=
        hℓ.integrableOn_Icc.mono_set
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))
      exact h_int_on.2
    have h_rhs_lt : (∫⁻ s in Ioc 0 t, (((k + 1 : ℕ) : ENNReal) * (ENNReal.ofReal ρ ^ k) * ‖ℓ s‖ₑ)) < ⊤ := by
      rw [lintegral_const_mul' _ _ (by finiteness)]
      rw [lt_top_iff_ne_top]
      exact ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (k + 1))
          (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
        h_int_ell.ne
    exact h_lintegral_tsum_le.trans_lt h_rhs_lt
  have h_lintegral_lt : (∑' p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e)),
      ∫⁻ s in Ioc 0 t, ‖eventTerm V k t p s‖ₑ) < ⊤ := by
    rw [← lintegral_tsum h_aemeas]
    exact h_lintegral_tsum_lt
  have h_int_tsum : ∫ s in Ioc 0 t, (∑' p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e)), eventTerm V k t p s) =
      ∑' p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e)), ∫ s in Ioc 0 t, eventTerm V k t p s :=
    integral_tsum h_meas h_lintegral_lt.ne
  have h_eq_on : ∀ s ∈ Ioc 0 t, (∑' p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e)), eventTerm V k t p s) =
      (Real.exp (-(((k : ℝ) + 1) * V.damping * (t - s))) : ℂ) *
        (((k : ℂ) + 1) * ∑' e, V.rate e s * V.sum (k + arity e) s) := fun s hs =>
    tsum_eventTerm_eq V hℓ hρ hq hsmall k t ⟨hs.1.le, hs.2.trans ht.2⟩
  have h_ae_eq : (fun s => ∑' p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e)),
      eventTerm V k t p s) =ᵐ[volume.restrict (Ioc 0 t)]
      fun s => (Real.exp (-(((k : ℝ) + 1) * V.damping * (t - s))) : ℂ) *
        (((k : ℂ) + 1) * ∑' e, V.rate e s * V.sum (k + arity e) s) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
    exact h_eq_on s hs
  have h_meas_tsum : AEStronglyMeasurable (fun s => ∑' p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e)),
      eventTerm V k t p s) (volume.restrict (Ioc 0 t)) :=
    AEStronglyMeasurable.tsum h_meas
  have h_meas_integrand : AEStronglyMeasurable (fun s => (Real.exp (-(((k : ℝ) + 1) * V.damping * (t - s))) : ℂ) *
      (((k : ℂ) + 1) * ∑' e, V.rate e s * V.sum (k + arity e) s)) (volume.restrict (Ioc 0 t)) :=
    h_meas_tsum.congr h_ae_eq
  have h_integrable : IntegrableOn (fun s => (Real.exp (-(((k : ℝ) + 1) * V.damping * (t - s))) : ℂ) *
      (((k : ℂ) + 1) * ∑' e, V.rate e s * V.sum (k + arity e) s)) (Ioc 0 t) volume := by
    refine ⟨h_meas_integrand, ?_⟩
    have h_norm_eq : (fun s => ‖(Real.exp (-(((k : ℝ) + 1) * V.damping * (t - s))) : ℂ) *
        (((k : ℂ) + 1) * ∑' e, V.rate e s * V.sum (k + arity e) s)‖ₑ)
        =ᵐ[volume.restrict (Ioc 0 t)] fun s => ‖∑' p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e)),
          eventTerm V k t p s‖ₑ := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
      rw [h_eq_on s hs]
    rw [HasFiniteIntegral, lintegral_congr_ae h_norm_eq]
    refine (lintegral_mono (fun s => enorm_tsum_le_tsum_enorm)).trans_lt h_lintegral_tsum_lt
  have h_intervalIntegrable : IntervalIntegrable (fun s => (Real.exp (-(((k : ℝ) + 1) * V.damping * (t - s))) : ℂ) *
      (((k : ℂ) + 1) * ∑' e, V.rate e s * V.sum (k + arity e) s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2 h_integrable
  refine ⟨h_intervalIntegrable, ?_⟩
  have h_split := ((D.split k).symm.tsum_eq (fun F => V.value (k + 1) F t)).symm
  have h_sum_total : V.sum (k + 1) t =
      ((Real.exp (-(V.damping * t)) : ℂ) * V.start) ^ (k + 1) +
      ∑' p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e)),
        V.value (k + 1) ((D.split k).symm (Sum.inr p)) t := by
    rw [LatestEventValues.sum, h_split]
    have h_summable := (V.norm_sum_le hℓ hρ hq hsmall (k + 1) t ht).1.of_norm
    have h_split_summable := ((D.split k).symm.summable_iff).2 h_summable
    change Summable (fun c => V.value (k + 1) ((D.split k).symm c) t) at h_split_summable
    rw [Summable.tsum_sum (h_split_summable.comp_injective Sum.inl_injective)
      (h_split_summable.comp_injective Sum.inr_injective)]
    rw [leaf_sum_eq V k t]
  rw [h_sum_total]
  congr 1
  have h_terms : (∑' p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e)),
      V.value (k + 1) ((D.split k).symm (Sum.inr p)) t) =
      ∑' p : ((_ : Fin (k + 1)) × (e : ι) × X (k + arity e)), ∫ s in Ioc 0 t, eventTerm V k t p s := by
    congr 1; ext p
    rw [V.value_event k p.1 p.2.1 p.2.2 t ht.1]
    exact intervalIntegral.integral_of_le ht.1
  rw [h_terms, ← h_int_tsum]
  rw [← intervalIntegral.integral_of_le ht.1]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  exact tsum_eventTerm_eq V hℓ hρ hq hsmall k t ⟨hs.1, hs.2.trans ht.2⟩

end Hilbert16.MixedLayers
