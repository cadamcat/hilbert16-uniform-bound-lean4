import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.CharPathDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-! # The damping gain of the diagonal coefficient along a characteristic path -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The weight of the clock-correction profile (the last slow entry) is `-1`. -/
private lemma diagGain_weight_last (S : SlowProfileList) :
    additiveSlowWeight S (Fin.last S.count) = -1 := by
  have h : Fin.last S.count = Fin.natAdd S.count (0 : Fin 1) := rfl
  rw [h]
  simp [additiveSlowWeight, Fin.append_right]

/-- The clock-correction profile at an endpoint `ζ` is `c z / ζ`, with `z` the inner clock. -/
private lemma diagGain_profile_last {S : AdditiveASpec} (G : AdditiveLateralGeometry)
    (upper : Bool) (q R : ℝ) (z ζ : ℂ)
    (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (hexz : Complex.exp (G.logarithm upper q R z) = z)
    (hexζ : Complex.exp (G.logarithm upper q R ζ) = ζ) :
    lateralSlowProfiles G S.slow upper q R (z, ζ, a) (Fin.last S.slow.count) =
      a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) * z / ζ := by
  have hneg : ¬ (0 < (-1 : ℚ)) := by norm_num
  have hexp : Complex.exp (((-1 : ℚ) : ℂ) *
      (G.logarithm upper q R ζ - G.logarithm upper q R z)) = z / ζ := by
    rw [show ((-1 : ℚ) : ℂ) * (G.logarithm upper q R ζ - G.logarithm upper q R z) =
        G.logarithm upper q R z - G.logarithm upper q R ζ by push_cast; ring,
      Complex.exp_sub, hexz, hexζ]
  unfold lateralSlowProfiles
  dsimp only
  rw [diagGain_weight_last, ite_eq_right hneg, hexp]
  ring

/-- A clock-correction profile is small when the endpoint modulus is at least two thirds of the inner clock. -/
private lemma diagGain_norm_profile {c z ζ : ℂ} (hz : 0 < ‖z‖) (hζ : 2 * ‖z‖ ≤ 3 * ‖ζ‖)
    (hc : ‖c‖ ≤ 1 / 64) : ‖c * z / ζ‖ ≤ 3 / 128 := by
  have hζpos : 0 < ‖ζ‖ := by
    have := norm_nonneg ζ
    linarith
  have hratio : ‖z‖ / ‖ζ‖ ≤ 3 / 2 := by
    rw [div_le_iff₀ hζpos]
    linarith
  have hcz : ‖c * z / ζ‖ = ‖c‖ * (‖z‖ / ‖ζ‖) := by
    rw [norm_div, norm_mul]
    ring
  rw [hcz]
  have h1 : ‖c‖ * (‖z‖ / ‖ζ‖) ≤ (1 / 64) * (3 / 2) :=
    mul_le_mul hc hratio (div_nonneg (norm_nonneg _) (le_of_lt hζpos)) (by norm_num)
  have h2 : (1 / 64 : ℝ) * (3 / 2) = 3 / 128 := by norm_num
  linarith

/-- The prefix sums of the segment increments telescope. -/
private lemma diagGain_prefix_sum (P : Fin 5 → ℂ) (k : Fin 4) :
    (∑ j : Fin 4, if j < k then (P j.succ - P j.castSucc) else 0) = P k.castSucc - P 0 := by
  fin_cases k <;> simp [Fin.sum_univ_four]

/-- Along a path moving in the damped direction (`sign Re (ζ - w) ≤ -ℓ/4`) at modulus `≥ ‖w‖/3`, with a small clock correction at
the inner clock `w/2`, the real part of the integral of the diagonal coefficient is at most `-ℓ/5`.
Proof sketch: on the principal side (`lateralFormalArguments_principal`-type: the lateral logarithms are principal on the polygon's
right part and the left part reached above the obstacle — use `lateral_logarithm_eq_log`) the correction profile is
`Z(ζ) = a_last (w/2) / ζ`, `|Z(ζ)| ≤ (‖a_last‖ ‖w‖/2)/(‖w‖/3) ≤ 3/128`. Then `∫ sign (1 + Z) γ' = sign (γ - w) + ∫ sign Z γ'`
(`intervalIntegral.integral_const_mul`, `integral_id`… the integral of `γ'` along a segment is the increment), and
`|∫ Z γ'| ≤ (3/128) ℓ` (`intervalIntegral.norm_integral_le_of_norm_le_const`). So the real part is `≤ -ℓ/4 + 3ℓ/128 ≤ -ℓ/5`.
Source: `06-additive.tex:351–364,696–726`. -/
theorem charPath_diagGain {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (upper : Bool) {q₀ R₁ : ℝ}
    (hq₀ : L.geometry.threshold < q₀) (hR₁ : 4 * q₀ < R₁) {w : ℂ}
    {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz : w / 2 ∈ L.geometry.innerRoom upper q₀ R₁) (hre : 0 < w.re)
    (hZ : ‖a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ ≤ 1 / 64) {P : Fin 5 → ℂ} (hP0 : P 0 = w)
    (hpath : ∀ (k : Fin 4) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      ((k : ℕ) < 3 ∨ s < 1 →
        charPathPoint P k s ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
          L.geometry.tilt q₀ R₁ upper) ∧
      ‖w‖ / 3 ≤ ‖charPathPoint P k s‖ ∧ S.sign * (charPathPoint P k s - w).re ≤ -(charPathLength P k s / 4))
    (k : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (charPathIntegral (lateralDiag L upper q₀ R₁ (w / 2) a) P k s).re ≤ -(charPathLength P k s / 5) := by
  have hq₀pos : 0 < q₀ := by linarith [L.geometry.threshold_large]
  have hR₁pos : 0 < R₁ := by linarith
  have hwne : w ≠ 0 := by
    intro h
    rw [h] at hre
    simp at hre
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hwne
  have hw2 : ‖w / 2‖ = ‖w‖ / 2 := by
    rw [norm_div]
    norm_num
  have hzroom := hz
  simp only [AdditiveLateralGeometry.innerRoom, Set.mem_ofPred_eq] at hzroom
  obtain ⟨hzpoly, -, -⟩ := hzroom
  have hexw : Complex.exp (L.geometry.logarithm upper q₀ R₁ (w / 2)) = w / 2 :=
    L.geometry.exponential upper q₀ R₁ (w / 2) hq₀ hR₁ (Or.inl (Or.inl hzpoly))
  set c : ℂ := a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) with hc
  set Z : ℂ → ℂ := fun ζ => c * (w / 2) / ζ with hZdef
  set F : ℂ → ℂ := lateralDiag L upper q₀ R₁ (w / 2) a with hF
  set G : ℂ → ℂ := fun ζ => (S.sign : ℂ) * Z ζ with hG
  have hZc : ‖c‖ ≤ 1 / 64 := hZ
  have hsign : ‖(S.sign : ℂ)‖ = 1 := by
    rcases S.sign_choice with h | h <;> rw [h] <;> norm_num
  -- the two pointwise bounds extend to the closed parameter interval
  have hbounds : ∀ (j : Fin 4) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ‖w‖ / 3 ≤ ‖charPathPoint P j t‖ ∧
      S.sign * (charPathPoint P j t - w).re ≤ -(charPathLength P j t / 4) := by
    intro j t ht
    rcases lt_or_ge t 1 with ht1 | ht1
    · exact ⟨(hpath j t ht).2.1, (hpath j t ht).2.2⟩
    · have ht_eq : t = 1 := le_antisymm ht.2 ht1
      subst ht_eq
      have hclosure : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
        rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1)]
        exact ⟨by norm_num, le_rfl⟩
      constructor
      · have hcont : Continuous (fun t : ℝ => ‖charPathPoint P j t‖) := by
          unfold charPathPoint
          fun_prop
        refine (isClosed_le continuous_const hcont).closure_subset_iff.mpr ?_ hclosure
        intro t ht
        exact (hpath j t ⟨ht.1, le_of_lt ht.2⟩).2.1
      · have hcont : Continuous (fun t : ℝ =>
            S.sign * (charPathPoint P j t - w).re + charPathLength P j t / 4) := by
          unfold charPathLength charPathPoint
          fun_prop
        have hsub : Ico (0 : ℝ) 1 ⊆
            {t : ℝ | S.sign * (charPathPoint P j t - w).re + charPathLength P j t / 4 ≤ 0} := by
          intro t ht
          have h := (hpath j t ⟨ht.1, le_of_lt ht.2⟩).2.2
          change S.sign * (charPathPoint P j t - w).re + charPathLength P j t / 4 ≤ 0
          linarith
        have hle := (isClosed_le hcont continuous_const).closure_subset_iff.mpr hsub hclosure
        change S.sign * (charPathPoint P j 1 - w).re + charPathLength P j 1 / 4 ≤ 0 at hle
        linarith
  -- the correction profile is bounded along every segment
  have hZle : ∀ (j : Fin 4) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ‖Z (charPathPoint P j t)‖ ≤ 3 / 128 := by
    intro j t ht
    have hlow := (hbounds j t ht).1
    have hz2 : 0 < ‖w / 2‖ := by rw [hw2]; linarith
    have hζ2 : 2 * ‖w / 2‖ ≤ 3 * ‖charPathPoint P j t‖ := by rw [hw2]; linarith
    exact diagGain_norm_profile hz2 hζ2 hZc
  -- the correction integrand is continuous on every segment
  have hGint : ∀ (j : Fin 4) (b : ℝ), b ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun t : ℝ => G (charPathPoint P j t) * (P j.succ - P j.castSucc)) MeasureTheory.volume 0 b := by
    intro j b hb
    have hγc : Continuous (fun t : ℝ => charPathPoint P j t) := by
      unfold charPathPoint
      fun_prop
    have hZc : ContinuousOn Z {ζ : ℂ | ζ ≠ 0} := by
      rw [hZdef]
      exact continuousOn_const.div continuousOn_id (fun ζ hζ => hζ)
    have hsub : uIcc (0 : ℝ) b ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hb.1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc le_rfl hb.2
    apply ContinuousOn.intervalIntegrable
    have hcomp : ContinuousOn (fun t : ℝ => Z (charPathPoint P j t)) (uIcc (0 : ℝ) 1) := by
      refine hZc.comp hγc.continuousOn (fun t ht => ?_)
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact ht
      have hlow := (hbounds j t ht').1
      intro hzero
      rw [hzero, norm_zero] at hlow
      linarith
    have hGc : ContinuousOn (fun t : ℝ => G (charPathPoint P j t)) (uIcc (0 : ℝ) 1) := by
      rw [hG]
      exact continuousOn_const.mul hcomp
    exact (hGc.mul continuousOn_const).mono hsub
  have hseg_alg : ∀ (b : ℝ) (s u v I : ℂ),
      (((b - 0 : ℝ)) : ℂ) * (s * (u - v)) + I = s * ((b : ℂ) * (u - v)) + I := by
    intro b s u v I
    push_cast
    ring
  -- every segment splits into the damped increment and the correction
  have hterm : ∀ (j : Fin 4) (b : ℝ), b ∈ Icc (0 : ℝ) 1 →
      ∫ t in (0 : ℝ)..b, F (charPathPoint P j t) * (P j.succ - P j.castSucc)
        = (S.sign : ℂ) * ((b : ℂ) * (P j.succ - P j.castSucc)) +
          ∫ t in (0 : ℝ)..b, G (charPathPoint P j t) * (P j.succ - P j.castSucc) := by
    intro j b hb
    have hne1 : ∀ᵐ (t : ℝ) ∂MeasureTheory.volume, t ≠ 1 := by
      rw [MeasureTheory.ae_iff]
      simp
    have hae : ∀ᵐ (t : ℝ) ∂MeasureTheory.volume, t ∈ uIoc (0 : ℝ) b →
        F (charPathPoint P j t) * (P j.succ - P j.castSucc) =
          ((S.sign : ℂ) * (P j.succ - P j.castSucc) +
            G (charPathPoint P j t) * (P j.succ - P j.castSucc)) := by
      filter_upwards [hne1] with t ht1 htI
      have htI' : t ∈ Ioc (0 : ℝ) b := by
        rwa [uIoc_of_le hb.1] at htI
      have htlt : t < 1 := lt_of_le_of_ne (le_trans htI'.2 hb.2) ht1
      have hmem := (hpath j t ⟨le_of_lt htI'.1, le_of_lt htlt⟩).1 (Or.inr htlt)
      have hexγ : Complex.exp (L.geometry.logarithm upper q₀ R₁ (charPathPoint P j t)) =
          charPathPoint P j t :=
        L.geometry.exponential upper q₀ R₁ _ hq₀ hR₁ (Or.inl (Or.inl hmem))
      have hval := diagGain_profile_last L.geometry upper q₀ R₁ (w / 2) (charPathPoint P j t) a hexw hexγ
      have hdiag : lateralDiag L upper q₀ R₁ (w / 2) a (charPathPoint P j t) =
          (S.sign : ℂ) * (1 + Z (charPathPoint P j t)) := by
        simp only [hZdef, lateralDiag, hval, hc]
      simp only [hF, hG, hdiag]
      ring
    rw [intervalIntegral.integral_congr_ae hae]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hGint j b hb)]
    rw [intervalIntegral.integral_const, RCLike.real_smul_eq_coe_mul]
    generalize hI : (∫ t in (0 : ℝ)..b, G (charPathPoint P j t) * (P j.succ - P j.castSucc)) = I
    exact hseg_alg b (S.sign : ℂ) (P j.succ) (P j.castSucc) I
  -- the total damping gain along the path
  have hsplit : charPathIntegral F P k s
      = (S.sign : ℂ) * (charPathPoint P k s - w) + charPathIntegral G P k s := by
    rw [charPathIntegral, charPathIntegral]
    have h1 : (∑ j : Fin 4, if j < k then
          ∫ t in (0 : ℝ)..1, F (charPathPoint P j t) * (P j.succ - P j.castSucc) else 0)
        = ∑ j : Fin 4, if j < k then
            ((S.sign : ℂ) * ((1 : ℂ) * (P j.succ - P j.castSucc)) +
              ∫ t in (0 : ℝ)..1, G (charPathPoint P j t) * (P j.succ - P j.castSucc)) else 0 := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs with hjk
      · simpa using hterm j 1 (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
      · rfl
    have h2 : (∑ j : Fin 4, if j < k then
            ((S.sign : ℂ) * ((1 : ℂ) * (P j.succ - P j.castSucc)) +
              ∫ t in (0 : ℝ)..1, G (charPathPoint P j t) * (P j.succ - P j.castSucc)) else 0)
        = ((S.sign : ℂ) * (P k.castSucc - P 0)) +
          (∑ j : Fin 4, if j < k then
            ∫ t in (0 : ℝ)..1, G (charPathPoint P j t) * (P j.succ - P j.castSucc) else 0) := by
      have h3 : (∑ j : Fin 4, if j < k then
            ((S.sign : ℂ) * ((1 : ℂ) * (P j.succ - P j.castSucc))) else 0)
          = (S.sign : ℂ) * (P k.castSucc - P 0) := by
        have h4 : ∀ j : Fin 4, (if j < k then
              ((S.sign : ℂ) * ((1 : ℂ) * (P j.succ - P j.castSucc))) else 0)
            = (S.sign : ℂ) * (if j < k then (P j.succ - P j.castSucc) else 0) := by
          intro j
          split_ifs <;> simp
        rw [Finset.sum_congr rfl (fun j _ => h4 j), ← Finset.mul_sum, diagGain_prefix_sum]
      have h5 : (∑ j : Fin 4, if j < k then
            ((S.sign : ℂ) * ((1 : ℂ) * (P j.succ - P j.castSucc)) +
              ∫ t in (0 : ℝ)..1, G (charPathPoint P j t) * (P j.succ - P j.castSucc)) else 0)
          = (∑ j : Fin 4, if j < k then
              ((S.sign : ℂ) * ((1 : ℂ) * (P j.succ - P j.castSucc))) else 0) +
            (∑ j : Fin 4, if j < k then
              ∫ t in (0 : ℝ)..1, G (charPathPoint P j t) * (P j.succ - P j.castSucc) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        split_ifs <;> simp
      rw [h5, h3]
    rw [h1, h2, hterm k s hs, hP0]
    simp only [charPathPoint]
    ring
  -- the correction contributes at most `3/128` of the length
  have hZbound : ‖charPathIntegral G P k s‖ ≤ (3 / 128) * charPathLength P k s := by
    rw [charPathIntegral]
    have hseg : ∀ (j : Fin 4) (b : ℝ), b ∈ Icc (0 : ℝ) 1 →
        ‖∫ t in (0 : ℝ)..b, G (charPathPoint P j t) * (P j.succ - P j.castSucc)‖
          ≤ (3 / 128) * ‖P j.succ - P j.castSucc‖ * b := by
      intro j b hb
      have hne1 : ∀ᵐ (t : ℝ) ∂MeasureTheory.volume, t ≠ 1 := by
        rw [MeasureTheory.ae_iff]
        simp
      have hae : ∀ᵐ (t : ℝ) ∂MeasureTheory.volume, t ∈ uIoc (0 : ℝ) b →
          ‖G (charPathPoint P j t) * (P j.succ - P j.castSucc)‖
            ≤ (3 / 128) * ‖P j.succ - P j.castSucc‖ := by
        filter_upwards [hne1] with t ht1 htI
        have htI' : t ∈ Ioc (0 : ℝ) b := by
          rwa [uIoc_of_le hb.1] at htI
        have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt htI'.1, le_trans htI'.2 hb.2⟩
        have hle := hZle j t ht'
        have hGle : ‖G (charPathPoint P j t)‖ ≤ 3 / 128 := by
          simp only [hG]
          rw [norm_mul, hsign, one_mul]
          exact hle
        rw [norm_mul]
        exact mul_le_mul hGle le_rfl (norm_nonneg _) (by norm_num)
      have hmain := intervalIntegral.norm_integral_le_of_norm_le_const_ae
        (a := (0 : ℝ)) (b := b) (C := (3 / 128) * ‖P j.succ - P j.castSucc‖) hae
      rwa [sub_zero, abs_of_nonneg hb.1] at hmain
    have hsingle := hseg k s hs
    have hsum : ‖∑ j : Fin 4, if j < k then
          ∫ t in (0 : ℝ)..1, G (charPathPoint P j t) * (P j.succ - P j.castSucc) else 0‖
        ≤ ∑ j : Fin 4, if j < k then (3 / 128) * ‖P j.succ - P j.castSucc‖ else 0 := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun j _ => ?_))
      split_ifs with hjk
      · simpa using hseg j 1 (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
      · simp
    have hsplitmul : (∑ j : Fin 4, if j < k then
          (3 / 128) * ‖P j.succ - P j.castSucc‖ else 0)
        = (3 / 128) * (∑ j : Fin 4, if j < k then ‖P j.succ - P j.castSucc‖ else 0) := by
      have h4 : ∀ j : Fin 4, (if j < k then (3 / 128) * ‖P j.succ - P j.castSucc‖ else 0)
          = (3 / 128) * (if j < k then ‖P j.succ - P j.castSucc‖ else 0) := by
        intro j
        split_ifs <;> simp
      rw [Finset.sum_congr rfl (fun j _ => h4 j), ← Finset.mul_sum]
    calc ‖(∑ j : Fin 4, if j < k then
            ∫ t in (0 : ℝ)..1, G (charPathPoint P j t) * (P j.succ - P j.castSucc) else 0) +
          ∫ t in (0 : ℝ)..s, G (charPathPoint P k t) * (P k.succ - P k.castSucc)‖
        ≤ ‖∑ j : Fin 4, if j < k then
            ∫ t in (0 : ℝ)..1, G (charPathPoint P j t) * (P j.succ - P j.castSucc) else 0‖ +
          ‖∫ t in (0 : ℝ)..s, G (charPathPoint P k t) * (P k.succ - P k.castSucc)‖ :=
          norm_add_le _ _
      _ ≤ (∑ j : Fin 4, if j < k then (3 / 128) * ‖P j.succ - P j.castSucc‖ else 0) +
          (3 / 128) * ‖P k.succ - P k.castSucc‖ * s := add_le_add hsum hsingle
      _ = (3 / 128) * charPathLength P k s := by
        rw [hsplitmul]
        unfold charPathLength
        ring
  have hlen : 0 ≤ charPathLength P k s := by
    unfold charPathLength
    have h1 : 0 ≤ ∑ j : Fin 4, if j < k then ‖P j.succ - P j.castSucc‖ else 0 :=
      Finset.sum_nonneg (fun j _ => by split_ifs <;> positivity)
    have h2 : 0 ≤ s * ‖P k.succ - P k.castSucc‖ := mul_nonneg hs.1 (norm_nonneg _)
    linarith
  have hmain : (charPathIntegral F P k s).re ≤
      -(charPathLength P k s / 4) + (3 / 128) * charPathLength P k s := by
    rw [hsplit, Complex.add_re]
    have h1 : ((S.sign : ℂ) * (charPathPoint P k s - w)).re ≤ -(charPathLength P k s / 4) := by
      rw [Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact (hbounds k s hs).2
    have h2 : (charPathIntegral G P k s).re ≤ ‖charPathIntegral G P k s‖ := Complex.re_le_norm _
    linarith
  linarith

end Hilbert16.AdditiveA
