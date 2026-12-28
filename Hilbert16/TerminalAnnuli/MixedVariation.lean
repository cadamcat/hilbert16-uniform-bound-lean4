import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.MixedSchwarz
/-!
# Total state variation of an undamped mixed passage

Every fast profile decays at rate at least half the fast lower bound, so the
sum of fast layers has an explicit antiderivative whose total increase over
the normalized interval is bounded by the fast amplitude divided by the rate,
uniformly in the length. Any state whose derivative is dominated by a
multiple of the length times the fast sum stays in a tube of that width.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

/-- A derivative bound by the derivative of a comparison function bounds the
displacement by the increase of the comparison function. -/
theorem displacement_le_of_deriv_le (b : ℝ) (y y' Ψ Ψ' : ℝ → ℝ)
    (hy : ∀ t ∈ Icc (0 : ℝ) b, HasDerivAt y (y' t) t)
    (hΨ : ∀ t ∈ Icc (0 : ℝ) b, HasDerivAt Ψ (Ψ' t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) b, |y' t| ≤ Ψ' t) :
    ∀ t ∈ Icc (0 : ℝ) b, |y t - y 0| ≤ Ψ t - Ψ 0 := by
  have hyc : ContinuousOn y (Icc 0 b) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have hΨc : ContinuousOn Ψ (Icc 0 b) := fun t ht => (hΨ t ht).continuousAt.continuousWithinAt
  have hB : ContinuousOn (fun t => Ψ t - Ψ 0) (Icc 0 b) := hΨc.sub continuousOn_const
  have hB' : ∀ t ∈ Ico (0 : ℝ) b, HasDerivWithinAt (fun t => Ψ t - Ψ 0) (Ψ' t) (Ici t) t :=
    fun t ht => ((hΨ t (Ico_subset_Icc_self ht)).sub_const (Ψ 0)).hasDerivWithinAt
  have hup := image_le_of_deriv_right_le_deriv_boundary (f := fun t => y t - y 0)
    (f' := y') (hyc.sub continuousOn_const)
    (fun t ht => ((hy t (Ico_subset_Icc_self ht)).sub_const (y 0)).hasDerivWithinAt)
    (by simp) hB hB'
    (fun t ht => (le_abs_self _).trans (hb t (Ico_subset_Icc_self ht)))
  have hdown := image_le_of_deriv_right_le_deriv_boundary (f := fun t => -(y t - y 0))
    (f' := fun t => -y' t) (hyc.sub continuousOn_const).neg
    (fun t ht => ((hy t (Ico_subset_Icc_self ht)).sub_const (y 0)).neg.hasDerivWithinAt)
    (by simp) hB hB'
    (fun t ht => (neg_le_abs _).trans (hb t (Ico_subset_Icc_self ht)))
  intro t ht
  exact abs_le.mpr ⟨by linarith [hdown ht], hup ht⟩

/-- Sum of the fast layers of one rate list at normalized time `s`. -/
def fastSum (R : MixedRateList) (c L : ℝ) (e : Space R.count) (s : ℝ) : ℝ :=
  ∑ j ∈ R.fast, |e j| * Real.exp (-R.rate c j * L * s)

/-- Antiderivative of the left fast layers. -/
def fastPsiLeft (R : MixedRateList) (c L : ℝ) (e : Space R.count) (t : ℝ) : ℝ :=
  ∑ j ∈ R.fast, |e j| / R.rate c j * (1 - Real.exp (-R.rate c j * L * t))

/-- Antiderivative of the right fast layers, evaluated at reversed time. -/
def fastPsiRight (R : MixedRateList) (c L : ℝ) (d : Space R.count) (t : ℝ) : ℝ :=
  ∑ j ∈ R.fast, |d j| / R.rate c j * Real.exp (-R.rate c j * L * (1 - t))

theorem fastMask_profiles_le (R : MixedRateList) (L W s : ℝ) (e : Space R.count) :
    ‖fastMask R (mixedProfiles R L W s e)‖ ≤ fastSum R (W / L) L e s := by
  have hnn : ∀ j ∈ R.fast, 0 ≤ |e j| * Real.exp (-R.rate (W / L) j * L * s) :=
    fun j _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg hnn)).mpr
  intro j
  by_cases hj : j ∈ R.fast
  · simp only [fastMask, hj, ite_true, mixedProfiles, norm_mul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact Finset.single_le_sum hnn hj
  · simp only [fastMask, hj, ite_false, norm_zero]
    exact Finset.sum_nonneg hnn

theorem fastPsiLeft_hasDerivAt (R : MixedRateList) (c L : ℝ) (e : Space R.count)
    (hr : ∀ j ∈ R.fast, R.rate c j ≠ 0) (t : ℝ) :
    HasDerivAt (fastPsiLeft R c L e) (L * fastSum R c L e t) t := by
  have h : HasDerivAt (fastPsiLeft R c L e)
      (∑ j ∈ R.fast, |e j| / R.rate c j *
        (-(Real.exp (-R.rate c j * L * t) * (-R.rate c j * L)))) t := by
    unfold fastPsiLeft
    apply HasDerivAt.fun_sum
    intro j _
    apply HasDerivAt.const_mul
    apply HasDerivAt.const_sub
    have hl : HasDerivAt (fun t => -R.rate c j * L * t) (-R.rate c j * L) t := by
      simpa using (hasDerivAt_id t).const_mul (-R.rate c j * L)
    exact hl.exp
  convert h using 1
  unfold fastSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  field_simp [hr j hj]

theorem fastPsiRight_hasDerivAt (R : MixedRateList) (c L : ℝ) (d : Space R.count)
    (hr : ∀ j ∈ R.fast, R.rate c j ≠ 0) (t : ℝ) :
    HasDerivAt (fastPsiRight R c L d) (L * fastSum R c L d (1 - t)) t := by
  have h : HasDerivAt (fastPsiRight R c L d)
      (∑ j ∈ R.fast, |d j| / R.rate c j *
        (Real.exp (-R.rate c j * L * (1 - t)) * (R.rate c j * L))) t := by
    unfold fastPsiRight
    apply HasDerivAt.fun_sum
    intro j _
    apply HasDerivAt.const_mul
    have hl : HasDerivAt (fun t => -R.rate c j * L * (1 - t)) (R.rate c j * L) t := by
      have h1 := ((hasDerivAt_id t).const_sub 1).const_mul (-R.rate c j * L)
      have e : -R.rate c j * L * -1 = R.rate c j * L := by ring
      rw [e] at h1
      exact h1
    exact hl.exp
  convert h using 1
  unfold fastSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  field_simp [hr j hj]

/-- Each fast layer contributes at most twice its amplitude over the fast
lower bound. -/
theorem fast_layer_bound (R : MixedRateList) (c amp lower : ℝ) (e : Space R.count)
    (hlower : 0 < lower) (hr : ∀ j ∈ R.fast, lower / 2 < R.rate c j) (he : ‖e‖ < amp) :
    ∑ j ∈ R.fast, |e j| / R.rate c j ≤ R.fast.card * (2 * amp / lower) := by
  have hb : ∀ j ∈ R.fast, |e j| / R.rate c j ≤ 2 * amp / lower := by
    intro j hj
    have hrj : 0 < R.rate c j := lt_trans (by linarith) (hr j hj)
    have hej : |e j| ≤ amp := by
      have := norm_le_pi_norm e j
      rw [Real.norm_eq_abs] at this
      linarith
    rw [div_le_div_iff₀ hrj hlower]
    have h1 : |e j| * lower ≤ amp * lower := mul_le_mul_of_nonneg_right hej hlower.le
    have hamp : 0 ≤ amp := (norm_nonneg e).trans he.le
    have h2 : amp * lower ≤ 2 * amp * R.rate c j := by nlinarith [hr j hj]
    linarith
  calc ∑ j ∈ R.fast, |e j| / R.rate c j ≤ ∑ _j ∈ R.fast, 2 * amp / lower :=
        Finset.sum_le_sum hb
    _ = R.fast.card * (2 * amp / lower) := by rw [Finset.sum_const, nsmul_eq_mul]

theorem fastPsiLeft_le (R : MixedRateList) (c L : ℝ) (e : Space R.count) (hL : 0 ≤ L)
    (hr : ∀ j ∈ R.fast, 0 < R.rate c j) (t : ℝ) (ht : 0 ≤ t) :
    fastPsiLeft R c L e t ≤ ∑ j ∈ R.fast, |e j| / R.rate c j := by
  apply Finset.sum_le_sum
  intro j hj
  have hq : 0 ≤ |e j| / R.rate c j := div_nonneg (abs_nonneg _) (hr j hj).le
  have hexp : 0 ≤ Real.exp (-R.rate c j * L * t) := (Real.exp_pos _).le
  calc |e j| / R.rate c j * (1 - Real.exp (-R.rate c j * L * t))
      ≤ |e j| / R.rate c j * 1 := mul_le_mul_of_nonneg_left (by linarith) hq
    _ = |e j| / R.rate c j := mul_one _

theorem fastPsiLeft_zero (R : MixedRateList) (c L : ℝ) (e : Space R.count) :
    fastPsiLeft R c L e 0 = 0 := by
  simp [fastPsiLeft]

theorem fastPsiRight_le (R : MixedRateList) (c L : ℝ) (d : Space R.count) (hL : 0 ≤ L)
    (hr : ∀ j ∈ R.fast, 0 < R.rate c j) (t : ℝ) (ht : t ≤ 1) :
    fastPsiRight R c L d t ≤ ∑ j ∈ R.fast, |d j| / R.rate c j := by
  apply Finset.sum_le_sum
  intro j hj
  have hq : 0 ≤ |d j| / R.rate c j := div_nonneg (abs_nonneg _) (hr j hj).le
  have harg : -R.rate c j * L * (1 - t) ≤ 0 := by
    have : 0 ≤ R.rate c j * L * (1 - t) :=
      mul_nonneg (mul_nonneg (hr j hj).le hL) (by linarith)
    linarith
  have hexp : Real.exp (-R.rate c j * L * (1 - t)) ≤ 1 := Real.exp_le_one_iff.mpr harg
  calc |d j| / R.rate c j * Real.exp (-R.rate c j * L * (1 - t))
      ≤ |d j| / R.rate c j * 1 := mul_le_mul_of_nonneg_left hexp hq
    _ = |d j| / R.rate c j := mul_one _

theorem fastPsiRight_nonneg (R : MixedRateList) (c L : ℝ) (d : Space R.count)
    (hr : ∀ j ∈ R.fast, 0 < R.rate c j) (t : ℝ) : 0 ≤ fastPsiRight R c L d t :=
  Finset.sum_nonneg fun j hj =>
    mul_nonneg (div_nonneg (abs_nonneg _) (hr j hj).le) (Real.exp_pos _).le

/-- Tube bound: a state whose derivative is dominated by `C L` times the fast
sums moves by at most `C (n_left + n_right) 2 amp / lower`, uniformly in `L`. -/
theorem mixed_tube_variation (S : MixedSpec) (L W amp C b : ℝ) (hb1 : b ≤ 1)
    (e : Space S.left.count) (d : Space S.right.count) (hL : 0 < L) (hC : 0 ≤ C)
    (hrL : ∀ j ∈ S.left.fast, S.fastLower / 2 < S.left.rate (W / L) j)
    (hrR : ∀ j ∈ S.right.fast, S.fastLower / 2 < S.right.rate (W / L) j)
    (he : ‖e‖ < amp) (hd : ‖d‖ < amp)
    (y y' : ℝ → ℝ) (hy : ∀ t ∈ Icc (0 : ℝ) b, HasDerivAt y (y' t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) b, |y' t| ≤
      C * (L * (fastSum S.left (W / L) L e t + fastSum S.right (W / L) L d (1 - t)))) :
    ∀ t ∈ Icc (0 : ℝ) b, |y t - y 0| ≤
      C * ((S.left.fast.card + S.right.fast.card) * (2 * amp / S.fastLower)) := by
  have hlow := S.fastLower_positive
  have hposL : ∀ j ∈ S.left.fast, 0 < S.left.rate (W / L) j :=
    fun j hj => lt_trans (by linarith) (hrL j hj)
  have hposR : ∀ j ∈ S.right.fast, 0 < S.right.rate (W / L) j :=
    fun j hj => lt_trans (by linarith) (hrR j hj)
  set Ψ : ℝ → ℝ := fun t => C * (fastPsiLeft S.left (W / L) L e t +
    fastPsiRight S.right (W / L) L d t) with hΨ
  have hΨd : ∀ t ∈ Icc (0 : ℝ) b, HasDerivAt Ψ
      (C * (L * fastSum S.left (W / L) L e t + L * fastSum S.right (W / L) L d (1 - t))) t :=
    fun t _ => ((fastPsiLeft_hasDerivAt S.left _ L e (fun j hj => (hposL j hj).ne') t).add
      (fastPsiRight_hasDerivAt S.right _ L d (fun j hj => (hposR j hj).ne') t)).const_mul C
  have hmain := displacement_le_of_deriv_le b y y' Ψ _ hy hΨd
    (fun t ht => by rw [← mul_add]; exact hb t ht)
  intro t ht
  refine (hmain t ht).trans ?_
  have hl := fastPsiLeft_le S.left (W / L) L e hL.le hposL t ht.1
  have hr := fastPsiRight_le S.right (W / L) L d hL.le hposR t (ht.2.trans hb1)
  have hr0 := fastPsiRight_nonneg S.right (W / L) L d hposR 0
  have hbl := fast_layer_bound S.left (W / L) amp S.fastLower e hlow hrL he
  have hbr := fast_layer_bound S.right (W / L) amp S.fastLower d hlow hrR hd
  simp only [hΨ, fastPsiLeft_zero, zero_add]
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hC
  linarith

#print axioms displacement_le_of_deriv_le
#print axioms fastMask_profiles_le
#print axioms mixed_tube_variation

end Hilbert16.TerminalAnnuli
