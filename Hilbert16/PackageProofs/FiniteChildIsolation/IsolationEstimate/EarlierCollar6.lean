import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar1
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar5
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

theorem ec_later_scale_re_le (geometry : AngularGeometry P) (sign : Bool)
    {j i : Fin m} (hi : j < i) {u : ℝ}
    (hu : (geometry.room sign j).start < u) (herr : geometry.error.value u ≤ 1) :
    |((geometry.determination sign j).scale i
        (atHeight sign u ((geometry.room sign j).side u))).re| ≤
      Real.exp (P.referenceLog j u + 1) *
        (Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u)) *
            Real.exp (-(P.referenceLog j u - P.referenceLog i u)) +
          (2 * geometry.constant / P.rate j u) *
            (Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
              (P.rate j u - P.rate i u))) := by
  set z := atHeight sign u ((geometry.room sign j).side u)
  have hz : z ∈ (geometry.room sign j).domain := ec_side_height_mem_band _ hu
  set η := Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u))
  have hη : 0 < η := by simpa [η] using ec_cos_phase_pos geometry hz le_rfl
  set logj := (geometry.determination sign j).logarithm j z
  set logi := (geometry.determination sign j).logarithm i z
  set gap := P.referenceLog j u - P.referenceLog i u
  set Δ := P.rate j u - P.rate i u
  have hreal := geometry.angular_real sign j i z (le_of_lt hi) hz
  rw [ec_atHeight_re] at hreal
  have hre : logi.re ≤ P.referenceLog i u + 1 := by
    linarith [(abs_le.mp hreal).2, herr]
  have hΔ : 0 < Δ := by
    have horder := geometry.real_rate_order sign j j i u hu hi
    simpa [Δ] using horder
  have hΛ : 0 < P.rate j u := geometry.rates_positive sign j u hu
  have hgap := geometry.angular_gap sign j j i z le_rfl hi hz
  rw [ec_atHeight_re] at hgap
  have hwidth := geometry.angular_width sign j z hz
  rw [ec_atHeight_re] at hwidth
  have him : |logj.im - logi.im| ≤ (1 + geometry.error.value u) * |z.im| * Δ := by
    have hsub : |(logj - logi).im - z.im * Δ| ≤ geometry.error.value u * |z.im| * Δ := by
      simpa [logj, logi, Δ, Complex.sub_im] using hgap
    have htri : |(logj - logi).im| ≤ |(logj - logi).im - z.im * Δ| + |z.im * Δ| := by
      have h := abs_add_le ((logj - logi).im - z.im * Δ) (z.im * Δ)
      simpa [sub_add_cancel] using h
    have habs : |z.im * Δ| = |z.im| * Δ := by rw [abs_mul, abs_of_pos hΔ]
    calc |logj.im - logi.im|
        = |(logj - logi).im| := by rw [Complex.sub_im]
      _ ≤ |(logj - logi).im - z.im * Δ| + |z.im * Δ| := htri
      _ ≤ geometry.error.value u * |z.im| * Δ + |z.im| * Δ := by
          rw [habs]; exact add_le_add hsub le_rfl
      _ = (1 + geometry.error.value u) * |z.im| * Δ := by ring
  have him2 : |logj.im - logi.im| ≤ 2 * geometry.constant * Δ / P.rate j u := by
    have hcoeff : 1 + geometry.error.value u ≤ 2 := by linarith
    have hleft : (1 + geometry.error.value u) * |z.im| ≤ 2 * |z.im| :=
      mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
    have h1 : |logj.im - logi.im| ≤ 2 * |z.im| * Δ := by
      calc |logj.im - logi.im|
          ≤ (1 + geometry.error.value u) * |z.im| * Δ := him
        _ ≤ 2 * |z.im| * Δ := mul_le_mul_of_nonneg_right hleft hΔ.le
    have h2 : 2 * |z.im| * Δ ≤ 2 * (geometry.constant / P.rate j u) * Δ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hwidth (by norm_num)) hΔ.le
    have h3 : 2 * (geometry.constant / P.rate j u) * Δ =
        2 * geometry.constant * Δ / P.rate j u := by field_simp [hΛ.ne']
    exact h1.trans (h2.trans_eq h3)
  have hcosj : Real.cos logj.im = η := by
    simpa [η, ecPhase, logj, z] using
      (ec_cos_phase geometry sign j j u ((geometry.room sign j).side u)).symm
  have hcos : |Real.cos logi.im| ≤ η + |logj.im - logi.im| := by
    calc |Real.cos logi.im|
        = |Real.cos logi.im - Real.cos logj.im + Real.cos logj.im| := by rw [sub_add_cancel]
      _ ≤ |Real.cos logi.im - Real.cos logj.im| + |Real.cos logj.im| := abs_add_le _ _
      _ ≤ |logi.im - logj.im| + |Real.cos logj.im| :=
          add_le_add (Real.abs_cos_sub_cos_le _ _) le_rfl
      _ = η + |logj.im - logi.im| := by rw [abs_sub_comm, hcosj, abs_of_pos hη, add_comm]
  have hscale : ((geometry.determination sign j).scale i z).re =
      Real.exp logi.re * Real.cos logi.im := by
    simp [BandDetermination.scale, Complex.exp_re, logi]
  have habs_scale : |((geometry.determination sign j).scale i z).re| =
      Real.exp logi.re * |Real.cos logi.im| := by
    rw [hscale, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hcos2 : |Real.cos logi.im| ≤ η + 2 * geometry.constant * Δ / P.rate j u := by
    linarith [hcos, him2]
  have hmul' : |((geometry.determination sign j).scale i z).re| ≤
      Real.exp (P.referenceLog i u + 1) * (η + 2 * geometry.constant * Δ / P.rate j u) := by
    rw [habs_scale]
    exact mul_le_mul (Real.exp_le_exp.mpr hre) hcos2 (abs_nonneg _) (Real.exp_pos _).le
  have hsplit : Real.exp (P.referenceLog i u + 1) =
      Real.exp (P.referenceLog j u + 1) *
        Real.exp (-(P.referenceLog j u - P.referenceLog i u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hdist : Real.exp (P.referenceLog i u + 1) *
      (η + 2 * geometry.constant * Δ / P.rate j u) =
      Real.exp (P.referenceLog j u + 1) *
        (η * Real.exp (-(P.referenceLog j u - P.referenceLog i u)) +
          (2 * geometry.constant / P.rate j u) *
            (Real.exp (-(P.referenceLog j u - P.referenceLog i u)) * Δ)) := by
    rw [hsplit]
    field_simp [hΛ.ne']
  have hgoal : |((geometry.determination sign j).scale i z).re| ≤
      Real.exp (P.referenceLog j u + 1) *
        (η * Real.exp (-gap) + (2 * geometry.constant / P.rate j u) * (Real.exp (-gap) * Δ)) :=
    hmul'.trans_eq hdist
  simpa [η, gap, Δ, z] using hgoal

theorem ec_later_exp_neg_sum_tendsto (geometry : AngularGeometry P) (j : Fin m) :
    Tendsto (fun u => ∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
      Real.exp (-(P.referenceLog j u - P.referenceLog i u))) atTop (𝓝 0) := by
  have hsum := tendsto_finsetSum (Finset.univ.filter (fun i : Fin m => j < i))
    (fun i hi => by
      have hij : j < i := by
        rw [Finset.mem_filter] at hi
        exact hi.2
      simpa [Function.comp_apply] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (geometry.gap_diverges j i hij)))
  simpa [Finset.sum_const_zero] using hsum

theorem ec_later_abs_scale_sum_le (geometry : AngularGeometry P) (sign : Bool)
    (j : Fin m) {u : ℝ} (hu : (geometry.room sign j).start < u)
    (herr : geometry.error.value u ≤ 1) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
        |((geometry.determination sign j).scale i
            (atHeight sign u ((geometry.room sign j).side u))).re| ≤
      Real.exp (P.referenceLog j u + 1) *
        (Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u)) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
              Real.exp (-(P.referenceLog j u - P.referenceLog i u)) +
          (2 * geometry.constant / P.rate j u) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
              Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
                (P.rate j u - P.rate i u)) := by
  set s := Finset.univ.filter (fun i : Fin m => j < i)
  set η := Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u))
  set z := atHeight sign u ((geometry.room sign j).side u)
  have hterm : ∀ i ∈ s, |((geometry.determination sign j).scale i z).re| ≤
      Real.exp (P.referenceLog j u + 1) *
        (η * Real.exp (-(P.referenceLog j u - P.referenceLog i u)) +
          (2 * geometry.constant / P.rate j u) *
            (Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
              (P.rate j u - P.rate i u))) := by
    intro i hi
    have hi' : j < i := by simpa [s, Finset.mem_filter] using hi
    simpa [η, z] using ec_later_scale_re_le geometry sign hi' hu herr
  have hsum := Finset.sum_le_sum hterm
  rw [show ∑ i ∈ s, Real.exp (P.referenceLog j u + 1) *
        (η * Real.exp (-(P.referenceLog j u - P.referenceLog i u)) +
          (2 * geometry.constant / P.rate j u) *
            (Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
              (P.rate j u - P.rate i u))) =
      Real.exp (P.referenceLog j u + 1) *
        ∑ i ∈ s, (η * Real.exp (-(P.referenceLog j u - P.referenceLog i u)) +
          (2 * geometry.constant / P.rate j u) *
            (Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
              (P.rate j u - P.rate i u))) from (Finset.mul_sum _ _ _).symm] at hsum
  rw [show ∑ i ∈ s, (η * Real.exp (-(P.referenceLog j u - P.referenceLog i u)) +
        (2 * geometry.constant / P.rate j u) *
          (Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
            (P.rate j u - P.rate i u))) =
      η * ∑ i ∈ s, Real.exp (-(P.referenceLog j u - P.referenceLog i u)) +
        (2 * geometry.constant / P.rate j u) *
          ∑ i ∈ s, Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
            (P.rate j u - P.rate i u) from ?eq] at hsum
  · simpa [s, η, z] using hsum
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
