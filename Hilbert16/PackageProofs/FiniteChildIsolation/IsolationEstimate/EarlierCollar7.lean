import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar1
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar5
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar6
/-!
# EarlierCollar

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem ec_side_rate_cos_le (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
    {u : ℝ} (hu : (geometry.room sign j).start < u)
    (herr : geometry.error.value u ≤ 1) (hf : 2 < P.referenceLog j u)
    (hσle : (∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
        Real.exp (-(P.referenceLog j u - P.referenceLog i u))) ≤
      Real.exp (-2) / (2 * geometry.sideWeight)) :
    P.rate j u *
        Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u)) ≤
      2 * Real.exp 1 * (
        P.rate j u * geometry.error.value u * Real.exp (-P.referenceLog j u) +
        2 * geometry.sideWeight * geometry.constant * Real.exp 1 *
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
            Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
              (P.rate j u - P.rate i u)) +
        P.rate j u * Real.exp 1 / (P.referenceLog j u - 1) ^ 2) := by
  set Λ := P.rate j u
  set L := P.referenceLog j u
  set η := Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u))
  set E := geometry.error.value u
  set A := geometry.sideWeight
  set Cg := geometry.constant
  set s := Finset.univ.filter (fun i : Fin m => j < i)
  set σ := ∑ i ∈ s, Real.exp (-(L - P.referenceLog i u))
  set τ := ∑ i ∈ s, Real.exp (-(L - P.referenceLog i u)) * (Λ - P.rate i u)
  set z := atHeight sign u ((geometry.room sign j).side u)
  have hΛ : 0 < Λ := geometry.rates_positive sign j u hu
  have hA : 0 < A := geometry.sideWeight_positive
  have hown := ec_own_scale_re_ge geometry sign j hu herr
  have hdiv := ec_side_div_le geometry sign j hu herr hf
  have hbarr := ec_side_barrier_re_le geometry sign j hu
  have hsum := ec_later_abs_scale_sum_le geometry sign j hu herr
  have hscale_id : ((geometry.determination sign j).barrier j A geometry.sidePower z).re =
      ((geometry.determination sign j).scale j z).re -
        A * ∑ i ∈ s, ((geometry.determination sign j).scale i z).re -
        ((geometry.determination sign j).scale j z /
          Complex.exp ((geometry.sidePower : ℂ) *
            Complex.log ((geometry.determination sign j).logarithm j z))).re := by
    simp [s, BandDetermination.barrier, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum]
  have hre_le : ((geometry.determination sign j).scale j z).re ≤
      E + A * ∑ i ∈ s, |((geometry.determination sign j).scale i z).re| +
        ‖(geometry.determination sign j).scale j z /
          Complex.exp ((geometry.sidePower : ℂ) *
            Complex.log ((geometry.determination sign j).logarithm j z))‖ := by
    have hsum_re : ∑ i ∈ s, ((geometry.determination sign j).scale i z).re ≤
        ∑ i ∈ s, |((geometry.determination sign j).scale i z).re| :=
      Finset.sum_le_sum fun _ _ => le_abs_self _
    have hmul := mul_le_mul_of_nonneg_left hsum_re hA.le
    have hdiv_re : ((geometry.determination sign j).scale j z /
          Complex.exp ((geometry.sidePower : ℂ) *
            Complex.log ((geometry.determination sign j).logarithm j z))).re ≤
        ‖(geometry.determination sign j).scale j z /
          Complex.exp ((geometry.sidePower : ℂ) *
            Complex.log ((geometry.determination sign j).logarithm j z))‖ :=
      le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
    have hbar_le : ((geometry.determination sign j).barrier j A geometry.sidePower z).re ≤ E :=
      le_trans (le_abs_self _) (by simpa [z, E] using hbarr)
    linarith [hscale_id]
  have hsum' : ∑ i ∈ s, |((geometry.determination sign j).scale i z).re| ≤
      Real.exp (L + 1) * (η * σ + (2 * Cg / Λ) * τ) := by
    simpa [s, η, z, L, Λ, σ, τ, Cg] using hsum
  have hdiv' : ‖(geometry.determination sign j).scale j z /
      Complex.exp ((geometry.sidePower : ℂ) *
        Complex.log ((geometry.determination sign j).logarithm j z))‖ ≤
      Real.exp (L + 1) / (L - 1) ^ 2 := by
    simpa [z, L] using hdiv
  have hown' : Real.exp (L - 1) * η ≤ ((geometry.determination sign j).scale j z).re := by
    simpa [z, L, η] using hown
  have hupper : Real.exp (L - 1) * η ≤
      E + A * Real.exp (L + 1) * (η * σ + (2 * Cg / Λ) * τ) +
        Real.exp (L + 1) / (L - 1) ^ 2 := by
    have hcomb : E + A * ∑ i ∈ s, |((geometry.determination sign j).scale i z).re| +
        ‖(geometry.determination sign j).scale j z /
          Complex.exp ((geometry.sidePower : ℂ) *
            Complex.log ((geometry.determination sign j).logarithm j z))‖ ≤
        E + A * (Real.exp (L + 1) * (η * σ + (2 * Cg / Λ) * τ)) +
          Real.exp (L + 1) / (L - 1) ^ 2 := by
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum' hA.le)) hdiv'
    have hassoc : A * (Real.exp (L + 1) * (η * σ + (2 * Cg / Λ) * τ)) =
        A * Real.exp (L + 1) * (η * σ + (2 * Cg / Λ) * τ) := by ring
    linarith [hown', hre_le]
  set D := Real.exp (-1) - A * Real.exp 1 * σ
  have hDlow : Real.exp (-1) / 2 ≤ D := by
    have hσ : σ ≤ Real.exp (-2) / (2 * A) := by simpa [σ, s, L] using hσle
    have hprod : A * Real.exp 1 * σ ≤ Real.exp (-1) / 2 := by
      calc A * Real.exp 1 * σ
          ≤ A * Real.exp 1 * (Real.exp (-2) / (2 * A)) :=
            mul_le_mul_of_nonneg_left hσ (mul_nonneg hA.le (Real.exp_pos _).le)
        _ = Real.exp 1 * Real.exp (-2) / 2 := by field_simp [hA.ne']
        _ = Real.exp (-1) / 2 := by rw [← Real.exp_add]; ring_nf
    dsimp [D]
    linarith
  have hDpos : 0 < D := by
    exact (by positivity : (0 : ℝ) < Real.exp (-1) / 2).trans_le hDlow
  have hfactor : Real.exp (L - 1) - A * Real.exp (L + 1) * σ = Real.exp L * D := by
    have hsub : Real.exp (L - 1) = Real.exp L * Real.exp (-1) := by
      rw [sub_eq_add_neg, Real.exp_add]
    have hadd : Real.exp (L + 1) = Real.exp L * Real.exp 1 := by
      rw [← Real.exp_add]
    rw [hsub, hadd]; ring
  have hmove : η * Real.exp L * D ≤
      E + A * Real.exp (L + 1) * ((2 * Cg / Λ) * τ) + Real.exp (L + 1) / (L - 1) ^ 2 := by
    have hsplit : A * Real.exp (L + 1) * (η * σ + (2 * Cg / Λ) * τ) =
        A * Real.exp (L + 1) * η * σ + A * Real.exp (L + 1) * ((2 * Cg / Λ) * τ) := by ring
    have hsub : Real.exp (L - 1) * η - A * Real.exp (L + 1) * η * σ ≤
        E + A * Real.exp (L + 1) * ((2 * Cg / Λ) * τ) +
          Real.exp (L + 1) / (L - 1) ^ 2 := by
      rw [hsplit] at hupper
      linarith
    have hleft : Real.exp (L - 1) * η - A * Real.exp (L + 1) * η * σ =
        η * Real.exp L * D := by
      calc Real.exp (L - 1) * η - A * Real.exp (L + 1) * η * σ
          = η * (Real.exp (L - 1) - A * Real.exp (L + 1) * σ) := by ring
        _ = η * (Real.exp L * D) := by rw [hfactor]
        _ = η * Real.exp L * D := by ring
    linarith
  have hexp : Real.exp (L + 1) * Real.exp (-L) = Real.exp 1 := by
    rw [← Real.exp_add]; ring_nf
  have ht : Λ * η * D ≤
      Λ * E * Real.exp (-L) + 2 * A * Cg * Real.exp 1 * τ +
        Λ * Real.exp 1 / (L - 1) ^ 2 := by
    have hpos : 0 ≤ Λ * Real.exp (-L) := mul_nonneg hΛ.le (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left hmove hpos
    have hleft : Λ * Real.exp (-L) * (η * Real.exp L * D) = Λ * η * D := by
      calc Λ * Real.exp (-L) * (η * Real.exp L * D)
          = Λ * η * D * (Real.exp (-L) * Real.exp L) := by ring
        _ = Λ * η * D := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hsecond : Λ * Real.exp (-L) * (A * Real.exp (L + 1) * ((2 * Cg / Λ) * τ)) =
        2 * A * Cg * Real.exp 1 * τ := by
      have hstep : Λ * Real.exp (-L) * (A * Real.exp (L + 1) * ((2 * Cg / Λ) * τ)) =
          Real.exp (-L) * A * Real.exp (L + 1) * (2 * Cg * τ) := by
        field_simp [hΛ.ne']
      calc Λ * Real.exp (-L) * (A * Real.exp (L + 1) * ((2 * Cg / Λ) * τ))
          = Real.exp (-L) * A * Real.exp (L + 1) * (2 * Cg * τ) := hstep
        _ = 2 * A * Cg * τ * (Real.exp (-L) * Real.exp (L + 1)) := by ring
        _ = 2 * A * Cg * τ * Real.exp 1 := by
            rw [mul_comm (Real.exp (-L)) (Real.exp (L + 1)), hexp]
        _ = 2 * A * Cg * Real.exp 1 * τ := by ring
    have hthird : Λ * Real.exp (-L) * (Real.exp (L + 1) / (L - 1) ^ 2) =
        Λ * Real.exp 1 / (L - 1) ^ 2 := by
      calc Λ * Real.exp (-L) * (Real.exp (L + 1) / (L - 1) ^ 2)
          = Λ * (Real.exp (-L) * Real.exp (L + 1)) / (L - 1) ^ 2 := by ring
        _ = Λ * Real.exp 1 / (L - 1) ^ 2 := by
            rw [mul_comm (Real.exp (-L)) (Real.exp (L + 1)), hexp]
    have hboundeq : Λ * Real.exp (-L) *
          (E + A * Real.exp (L + 1) * ((2 * Cg / Λ) * τ) +
            Real.exp (L + 1) / (L - 1) ^ 2) =
        Λ * E * Real.exp (-L) + 2 * A * Cg * Real.exp 1 * τ +
          Λ * Real.exp 1 / (L - 1) ^ 2 := by
      have hE : Λ * Real.exp (-L) * E = Λ * E * Real.exp (-L) := by ring
      calc Λ * Real.exp (-L) *
            (E + A * Real.exp (L + 1) * ((2 * Cg / Λ) * τ) +
              Real.exp (L + 1) / (L - 1) ^ 2)
          = Λ * Real.exp (-L) * E +
              Λ * Real.exp (-L) * (A * Real.exp (L + 1) * ((2 * Cg / Λ) * τ)) +
              Λ * Real.exp (-L) * (Real.exp (L + 1) / (L - 1) ^ 2) := by ring
        _ = Λ * E * Real.exp (-L) + 2 * A * Cg * Real.exp 1 * τ +
              Λ * Real.exp 1 / (L - 1) ^ 2 := by rw [hE, hsecond, hthird]
    exact hleft.symm.trans_le (hmul.trans_eq hboundeq)
  have hinv : (1 : ℝ) / D ≤ 2 * Real.exp 1 := by
    rw [div_le_iff₀ hDpos]
    have hbase : (1 : ℝ) = 2 * Real.exp 1 * (Real.exp (-1) / 2) := by
      rw [Real.exp_neg]; field_simp
    have hmul := mul_le_mul_of_nonneg_left hDlow
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.exp_pos (1 : ℝ)).le)
    rw [← hbase] at hmul
    exact hmul
  have hτ : 0 ≤ τ := by
    refine Finset.sum_nonneg fun i hi => ?_
    have hi' : j < i := by simpa [s, Finset.mem_filter] using hi
    have hΔ : 0 ≤ Λ - P.rate i u := by
      have horder := geometry.real_rate_order sign j j i u hu hi'
      simpa [Λ, sub_nonneg] using horder.le
    exact mul_nonneg (Real.exp_pos (-(L - P.referenceLog i u))).le hΔ
  have hnn : 0 ≤ Λ * E * Real.exp (-L) + 2 * A * Cg * Real.exp 1 * τ +
      Λ * Real.exp 1 / (L - 1) ^ 2 := by
    have hden : 0 < (L - 1) ^ 2 := by
      have : 0 < L - 1 := by linarith [hf]
      positivity
    have ht1 : 0 ≤ Λ * E * Real.exp (-L) := by
      exact mul_nonneg (mul_nonneg hΛ.le (geometry.error.nonnegative u)) (Real.exp_pos _).le
    have ht2 : 0 ≤ 2 * A * Cg * Real.exp 1 * τ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (geometry.constant_positive.le))
        (Real.exp_pos _).le) hτ
    have ht3 : 0 ≤ Λ * Real.exp 1 / (L - 1) ^ 2 :=
      div_nonneg (mul_nonneg hΛ.le (Real.exp_pos _).le) hden.le
    linarith
  have hdivle : (Λ * η * D) / D ≤
      (Λ * E * Real.exp (-L) + 2 * A * Cg * Real.exp 1 * τ +
        Λ * Real.exp 1 / (L - 1) ^ 2) / D :=
    div_le_div_of_nonneg_right ht hDpos.le
  calc Λ * η
      = (Λ * η * D) / D := by field_simp [hDpos.ne']
    _ ≤ (Λ * E * Real.exp (-L) + 2 * A * Cg * Real.exp 1 * τ +
          Λ * Real.exp 1 / (L - 1) ^ 2) / D := hdivle
    _ = (Λ * E * Real.exp (-L) + 2 * A * Cg * Real.exp 1 * τ +
          Λ * Real.exp 1 / (L - 1) ^ 2) * (1 / D) := by ring
    _ ≤ (Λ * E * Real.exp (-L) + 2 * A * Cg * Real.exp 1 * τ +
          Λ * Real.exp 1 / (L - 1) ^ 2) * (2 * Real.exp 1) :=
        mul_le_mul_of_nonneg_left hinv hnn
    _ = 2 * Real.exp 1 * (Λ * E * Real.exp (-L) +
          2 * A * Cg * Real.exp 1 * τ + Λ * Real.exp 1 / (L - 1) ^ 2) := by ring

theorem ec_side_rate_cos_tendsto (geometry : AngularGeometry P) (sign : Bool) (j : Fin m) :
    Tendsto (fun u => P.rate j u *
      Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u))) atTop (𝓝 0) := by
  set bound : ℝ → ℝ := fun u =>
    2 * Real.exp 1 * (
      P.rate j u * geometry.error.value u * Real.exp (-P.referenceLog j u) +
      2 * geometry.sideWeight * geometry.constant * Real.exp 1 *
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
          Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
            (P.rate j u - P.rate i u)) +
      P.rate j u * Real.exp 1 / (P.referenceLog j u - 1) ^ 2)
  have h1 : Tendsto (fun u => P.rate j u * Real.exp (-P.referenceLog j u) *
      geometry.error.value u) atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((ec_rate_exp_neg_tendsto geometry sign j).mul geometry.error.tends_zero)
  have h2 : Tendsto (fun u => 2 * geometry.sideWeight * geometry.constant * Real.exp 1 *
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
        Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
          (P.rate j u - P.rate i u))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (ec_later_gap_sum_tendsto geometry sign j).const_mul
        (2 * geometry.sideWeight * geometry.constant * Real.exp 1)
  have h3 : Tendsto (fun u => Real.exp 1 * (P.rate j u / (P.referenceLog j u - 1) ^ 2))
      atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((ec_rate_over_log_sq_tendsto geometry sign j).const_mul (Real.exp 1))
  have hbound : Tendsto bound atTop (𝓝 0) := by
    have hraw := ((h1.add h2).add h3).const_mul (2 * Real.exp 1)
    have hzero : Tendsto (fun u => 2 * Real.exp 1 *
        (P.rate j u * Real.exp (-P.referenceLog j u) * geometry.error.value u +
          2 * geometry.sideWeight * geometry.constant * Real.exp 1 *
            (∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
              Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
                (P.rate j u - P.rate i u)) +
          Real.exp 1 * (P.rate j u / (P.referenceLog j u - 1) ^ 2))) atTop (𝓝 0) := by
      simpa [mul_zero] using hraw
    refine hzero.congr fun u => ?_
    simp only [bound]
    ring
  refine squeeze_zero' ?_ ?_ hbound
  · filter_upwards [eventually_gt_atTop geometry.commonStart] with u hu
    have hstart : (geometry.room sign j).start < u := by rwa [geometry.common_start]
    exact mul_nonneg (geometry.rates_positive sign j u hstart).le
      (ec_cos_phase_pos geometry (ec_side_height_mem_band _ hstart) le_rfl).le
  · filter_upwards [eventually_gt_atTop geometry.commonStart,
        geometry.error.tends_zero.eventually (Iio_mem_nhds one_pos),
        (geometry.reference_diverges j).eventually_gt_atTop 2,
        (ec_later_exp_neg_sum_tendsto geometry j).eventually
          (Iio_mem_nhds (div_pos (Real.exp_pos (-2))
            (mul_pos two_pos geometry.sideWeight_positive)))] with u hu herr hf hσ
    have hstart : (geometry.room sign j).start < u := by rwa [geometry.common_start]
    simpa [bound] using ec_side_rate_cos_le geometry sign j hstart herr.le hf hσ.le

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
