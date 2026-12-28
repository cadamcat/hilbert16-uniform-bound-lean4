import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Pending.Sources.EnteringAffineAux
import Hilbert16.OneRateLayers.Pending.EnteringExceptionalLog
import Hilbert16.OneRateLayers.Pending.EnteringGuardBand
/-! # Guarded entering allowances from a valid dependent cutoff -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory

open Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped BigOperators

/-- A bound on the current scales of a valid cutoff room controls every guarded entering
allowance at that point. The coefficient is fixed before the point and its scale budget. -/
theorem entering_affine_of_scales
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ i (sign₀ : Bool) (j₀ r : Fin m),
      r < j₀ → r ∉ Set.range F.freeNode → (∀ l, l < j₀ → F.coefficient r l = 0) →
      ∀ z, z ∈ ((T.test i).geometry.room sign₀ j₀).domain →
      (T.test i).workingAnchor - R.backstep ≤ z.re →
      ∀ X : ℝ, 0 ≤ X →
      (∀ l, j₀ ≤ l → |(((T.test i).geometry.determination sign₀ j₀).scale l z).re| +
        logPlusNorm (((T.test i).geometry.determination sign₀ j₀).scale l z) ≤ X) →
      ∀ (sign : Bool) (j : Fin m), z ∈ ((T.test i).geometry.room sign j).belowSide →
        z ∉ ((T.test i).geometry.room sign j).fringe →
        (T.test i).path.enteringExceptional j ≤ C₂ + C₂ * X := by
  obtain ⟨C, hC0, hCb⟩ := controlled_enteringExceptional_le_log T
  set Kb : ℝ := (2 * (T.bufferBound : ℝ) + 2) ^ T.bufferBound with hKb
  obtain ⟨S, _, hSr⟩ : ∃ S : ℝ, 0 ≤ S ∧ ∀ r : Fin m, ∑ l : Fin m, |F.coefficient r l| ≤ S :=
    ⟨∑ r : Fin m, ∑ l : Fin m, |F.coefficient r l|,
      Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun l _ => abs_nonneg _)),
      fun r => Finset.single_le_sum (f := fun r : Fin m => ∑ l : Fin m, |F.coefficient r l|)
        (fun r _ => Finset.sum_nonneg (fun l _ => abs_nonneg _)) (Finset.mem_univ r)⟩
  obtain ⟨Tt, hTt1, hTt⟩ : ∃ Tt : ℝ, 1 ≤ Tt ∧ S * Kb ^ 2 + T.commonBound ≤ Tt :=
    ⟨max 1 (S * Kb ^ 2 + T.commonBound), le_max_left _ _, le_max_right _ _⟩
  have hMx : 0 < T.commonBound := T.commonBound_positive
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * (T.polylogBound + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = (T.commonBound ^ 2 + 1) * Tt ^ (T.polylogBound + 1) + Kb ^ 2 :=
    ⟨_, rfl⟩
  have hTp1 : 1 ≤ Tt ^ (T.polylogBound + 1) := one_le_pow₀ hTt1
  have hTp0 : 0 ≤ Tt ^ (T.polylogBound + 1) := by linarith
  have hKQ : Kb ^ 2 ≤ Q := by rw [hQdef]; nlinarith [sq_nonneg T.commonBound]
  have hTQ : Tt ^ (T.polylogBound + 1) ≤ Q := by
    rw [hQdef]; nlinarith [sq_nonneg T.commonBound, sq_nonneg Kb]
  have hMQ : T.commonBound ^ 2 * Tt ^ (T.polylogBound + 1) ≤ Q := by
    rw [hQdef]; nlinarith [sq_nonneg Kb]
  have hQ1 : 1 ≤ Q := le_trans hTp1 hTQ
  have hQ0 : 0 ≤ Q := by linarith
  have hC₂0 : 0 ≤ |C + C * Real.log Q| + C * (N : ℝ) :=
    add_nonneg (abs_nonneg _) (mul_nonneg hC0 (Nat.cast_nonneg _))
  refine ⟨|C + C * Real.log Q| + C * (N : ℝ), hC₂0, ?_⟩
  intro i sign₀ j₀ r hr hd hl z hzD hcut X hX0 hhyp sign j hb hf
  have hj₀ : 0 < j₀.val := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hr)
  have hcs : (T.test i).geometry.commonStart < z.re := by
    have h := hzD.1
    rwa [(T.test i).geometry.common_start] at h
  rcases enteringGuard_band (T.test i).geometry hj₀ hzD hb hf with hj0 | hjle
  · have hE0 : (T.test i).path.enteringExceptional j = 0 := by
      simp [FreePath.enteringExceptional, hj0]
    rw [hE0]
    exact add_nonneg hC₂0 (mul_nonneg hC₂0 hX0)
  · have hjpos : 0 < j.val := lt_of_lt_of_le hj₀ (Fin.le_def.mp hjle)
    have hEb := hCb i j hjpos z.re hcs
    have hsc : ∀ l : Fin m, j₀ ≤ l →
        Real.exp ((T.test i).path.referenceLog l z.re) ≤ Kb ^ 2 * (1 + X) ^ 2 := by
      intro l hl
      have hscale := current_scale_sq T i sign₀ j₀ z hzD X hX0 hhyp l hl
      simpa [FreePath.scale, ← hKb] using hscale
    have hX1 : 1 ≤ 1 + X := by linarith
    have hNle2 : (1 + X) ^ 2 ≤ (1 + X) ^ N := pow_le_pow_right₀ hX1 (by omega)
    have hQN : 0 ≤ (1 + X) ^ N := pow_nonneg (by linarith) _
    have hfb : (T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re ≤
        Q * (1 + X) ^ N := by
      have hstartR : ∀ (sg : Bool) (jj : Fin m),
          ((T.test i).geometry.room sg jj).start < z.re := by
        intro sg jj
        rw [(T.test i).geometry.common_start]
        exact hcs
      rcases eq_or_lt_of_le hjle with hjeq | hjlt
      · subst j
        have hPstart : (T.test i).path.start < z.re :=
          lt_of_le_of_lt (T.test i).geometry.path_start hcs
        have hdep := (T.test i).path.dependent_agreement r z.re hPstart hd
        have hterm : ∀ l : Fin m,
            F.coefficient r l * Real.exp ((T.test i).path.referenceLog l z.re) ≤
              |F.coefficient r l| * (Kb ^ 2 * (1 + X) ^ 2) := by
          intro l
          by_cases hlb : j₀ ≤ l
          · exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
              (mul_le_mul_of_nonneg_left (hsc l hlb) (abs_nonneg _))
          · have hlt : l < j₀ := lt_of_not_ge hlb
            rw [hl l hlt]
            simp
        have hsum : ∑ l : Fin m, F.coefficient r l *
            Real.exp ((T.test i).path.referenceLog l z.re) ≤
              S * (Kb ^ 2 * (1 + X) ^ 2) := by
          calc ∑ l : Fin m, F.coefficient r l *
                Real.exp ((T.test i).path.referenceLog l z.re)
              ≤ ∑ l : Fin m, |F.coefficient r l| * (Kb ^ 2 * (1 + X) ^ 2) :=
                Finset.sum_le_sum (fun l _ => hterm l)
            _ = (∑ l : Fin m, |F.coefficient r l|) * (Kb ^ 2 * (1 + X) ^ 2) := by
                rw [Finset.sum_mul]
            _ ≤ S * (Kb ^ 2 * (1 + X) ^ 2) :=
                mul_le_mul_of_nonneg_right (hSr r) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        have hbg : (T.test i).path.referenceBackground z.re r ≤ T.commonBound := by
          have hdom := T.background_domain i sign₀ j₀ r ⟨hzD, hcut⟩
          have hmem : (z.re : ℂ) + Complex.I * (z.im : ℂ) ∈
              (T.backgroundControl i sign₀ j₀ r).domain := by
            have hz_eq : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
              apply Complex.ext <;> simp
            rw [hz_eq]
            exact hdom
          have hjb := (T.backgroundControl i sign₀ j₀ r).real_jet_bound 0
            (Nat.zero_le _) z.re ⟨z.im, hmem⟩
          have hcon := T.background_bound i sign₀ j₀ r
          simp only [realJet, Function.iterate_zero, id_eq] at hjb
          rw [T.background_reference, Complex.norm_real, Real.norm_eq_abs] at hjb
          exact le_trans (le_abs_self _) (le_trans hjb hcon)
        have hfr1 : 1 < (T.test i).path.referenceLog r z.re :=
          (T.test i).geometry.reference_positive sign₀ j₀ r z.re (hstartR _ _)
        have hfr : (T.test i).path.referenceLog r z.re ≤ Tt * (1 + X) ^ 2 := by
          rw [hdep]
          have h1 : 1 ≤ (1 + X) ^ 2 := one_le_pow₀ hX1
          have h2 : (S * Kb ^ 2 + T.commonBound) * (1 + X) ^ 2 ≤ Tt * (1 + X) ^ 2 :=
            mul_le_mul_of_nonneg_right hTt (sq_nonneg _)
          have h3 : T.commonBound ≤ T.commonBound * (1 + X) ^ 2 :=
            le_mul_of_one_le_right hMx.le h1
          have h4 : (S * Kb ^ 2 + T.commonBound) * (1 + X) ^ 2 =
              S * (Kb ^ 2 * (1 + X) ^ 2) + T.commonBound * (1 + X) ^ 2 := by ring
          linarith [hsum, hbg]
        have hTt_le : Tt ≤ Tt ^ (T.polylogBound + 1) := le_self_pow₀ hTt1 (by omega)
        have hTpN : Tt * (1 + X) ^ 2 ≤ Q * (1 + X) ^ N :=
          le_trans (mul_le_mul hTt_le hNle2 (sq_nonneg _) hTp0)
            (mul_le_mul_of_nonneg_right hTQ hQN)
        by_cases hra : r.val = j₀.val - 1
        · have hidx : (⟨j₀.val - 1, by omega⟩ : Fin m) = r :=
            Fin.ext (by show j₀.val - 1 = r.val; omega)
          rw [hidx]
          exact le_trans hfr hTpN
        · have hlt : r < (⟨j₀.val - 1, by omega⟩ : Fin m) := by
            rw [Fin.lt_def]
            show r.val < j₀.val - 1
            omega
          have hrate := rate_chain_bound (T.test i).geometry sign₀ j₀
            (hstartR sign₀ j₀) hlt T.commonBound (T.geometry_bound i)
            T.polylogBound (T.polylog_bound i) hfr1
          have hfr0 : 0 ≤ (T.test i).path.referenceLog r z.re := by linarith
          have hpow : (T.test i).path.referenceLog r z.re ^ (T.polylogBound + 1) ≤
              (Tt * (1 + X) ^ 2) ^ (T.polylogBound + 1) := pow_le_pow_left₀ hfr0 hfr _
          have hpow2 : (Tt * (1 + X) ^ 2) ^ (T.polylogBound + 1) =
              Tt ^ (T.polylogBound + 1) * (1 + X) ^ N := by
            rw [mul_pow, ← pow_mul, hN]
          calc (T.test i).path.referenceLog ⟨j₀.val - 1, by omega⟩ z.re
              ≤ T.commonBound ^ 2 *
                  (T.test i).path.referenceLog r z.re ^ (T.polylogBound + 1) := hrate
            _ ≤ T.commonBound ^ 2 * (Tt ^ (T.polylogBound + 1) * (1 + X) ^ N) :=
                mul_le_mul_of_nonneg_left (le_trans hpow (le_of_eq hpow2)) (sq_nonneg _)
            _ = (T.commonBound ^ 2 * Tt ^ (T.polylogBound + 1)) * (1 + X) ^ N := by ring
            _ ≤ Q * (1 + X) ^ N := mul_le_mul_of_nonneg_right hMQ hQN
      · have hjl : j₀ ≤ (⟨j.val - 1, by omega⟩ : Fin m) := by
          rw [Fin.le_def]
          have := Fin.lt_def.mp hjlt
          show j₀.val ≤ j.val - 1
          omega
        have hsc' := hsc _ hjl
        have hfle : (T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re ≤
            Real.exp ((T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re) := by
          linarith [Real.add_one_le_exp
            ((T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re)]
        exact le_trans hfle (le_trans hsc' (mul_le_mul hKQ hNle2 (sq_nonneg _) hQ0))
    have hf1 : 1 < (T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re :=
      (T.test i).geometry.reference_positive sign₀ j _ z.re
        (by rw [(T.test i).geometry.common_start]; exact hcs)
    have hlogf : Real.log ((T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re) ≤
        Real.log Q + (N : ℝ) * X := by
      have hposf : 0 < (T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re := by
        linarith
      have h1 := Real.log_le_log hposf hfb
      have hQpos : (0 : ℝ) < Q := by linarith
      have hXpos : (0 : ℝ) < 1 + X := by linarith
      rw [Real.log_mul hQpos.ne' (pow_pos hXpos N).ne', Real.log_pow] at h1
      have h2 := Real.log_le_sub_one_of_pos hXpos
      nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)]
    have hCl : C * Real.log ((T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re) ≤
        C * (Real.log Q + (N : ℝ) * X) := mul_le_mul_of_nonneg_left hlogf hC0
    have hfinal : C + C * Real.log Q + C * (N : ℝ) * X ≤
        |C + C * Real.log Q| + C * (N : ℝ) +
          (|C + C * Real.log Q| + C * (N : ℝ)) * X := by
      nlinarith [le_abs_self (C + C * Real.log Q),
        mul_nonneg (abs_nonneg (C + C * Real.log Q)) hX0,
        mul_nonneg (mul_nonneg hC0 (Nat.cast_nonneg N)) hX0]
    nlinarith [hEb, hCl, hfinal]

end Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory
