import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.UniformFamilies
/-!
# The angular cosine at the sides of a family of geometries is small against the rate

For a family of geometries with common controls on the paths of a family, the product of the rate
and the cosine of the own phase at the side of every band tends to zero uniformly: it is at most any
`δ > 0` at every point ready for one gated threshold.
Source: 02-flags.tex:581–597,672–690.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem ec_atHeight_re (sign : Bool) (u v : ℝ) : (atHeight sign u v).re = u := by
  simp [atHeight]

private theorem ec_atHeight_im (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).im = lateralSign sign * v := by
  simp [atHeight]

private theorem ec_signedHeight_atHeight (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

private theorem ec_atHeight_signedHeight (sign : Bool) (z : ℂ) :
    atHeight sign z.re (signedHeight sign z) = z := by
  cases sign <;> apply Complex.ext <;> simp [signedHeight, atHeight, lateralSign]

private theorem ec_atHeight_mem_band_iff {sign : Bool} (room : BandRoom sign) (u v : ℝ) :
    atHeight sign u v ∈ room.domain ↔
      room.start < u ∧ room.lower u < v ∧ v < room.upper u := by
  simp only [BandRoom.domain, mem_ofPred_eq, ec_atHeight_re, ec_signedHeight_atHeight]

private theorem ec_side_height_mem_band {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : atHeight sign u (room.side u) ∈ room.domain := by
  apply (ec_atHeight_mem_band_iff room _ _).mpr
  have horder := room.ordered u hu
  have hc := room.collar_positive u hu
  have hs := room.side_positive u hu
  exact ⟨hu, by linarith, by linarith⟩

variable {P : FreePath F}

/-- Signed imaginary part of one logarithm along a vertical slice. -/
private def ecPhase (geometry : AngularGeometry P) (sign : Bool) (j l : Fin m)
    (u v : ℝ) : ℝ :=
  lateralSign sign * ((geometry.determination sign j).logarithm l (atHeight sign u v)).im

private theorem ec_cos_phase (geometry : AngularGeometry P) (sign : Bool)
    (j l : Fin m) (u v : ℝ) :
    Real.cos (ecPhase geometry sign j l u v) =
      Real.cos (((geometry.determination sign j).logarithm l (atHeight sign u v)).im) := by
  cases sign <;> simp [ecPhase, lateralSign]

private theorem ec_cos_phase_pos (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j ≤ l) : 0 < Real.cos (ecPhase geometry sign j l u v) := by
  have hbuf := geometry.retained_buffer sign j l (atHeight sign u v) hjl hv
  have hu : (geometry.room sign j).start < u := by simpa [ec_atHeight_re] using hv.1
  have hposlog := geometry.reference_positive sign j l u hu
  have hdiv : 0 < P.scale l u / (1 + P.referenceLog l u) ^ geometry.bufferPower := by
    refine div_pos ?_ (pow_pos (by linarith [hposlog]) _)
    simp only [FreePath.scale]
    exact Real.exp_pos _
  have hre : 0 < ((geometry.determination sign j).scale l (atHeight sign u v)).re := by
    have hbuf' : P.scale l u / (1 + P.referenceLog l u) ^ geometry.bufferPower ≤
        ((geometry.determination sign j).scale l (atHeight sign u v)).re := by
      simpa [ec_atHeight_re] using hbuf
    exact hdiv.trans_le hbuf'
  rw [BandDetermination.scale, Complex.exp_re] at hre
  have hcos : 0 < Real.cos (((geometry.determination sign j).logarithm l
      (atHeight sign u v)).im) :=
    pos_of_mul_pos_right hre (Real.exp_pos _).le
  simpa [ec_cos_phase] using hcos

private theorem ec_side_barrier_re_le (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
    {u : ℝ} (hu : (geometry.room sign j).start < u) :
    |((geometry.determination sign j).barrier j geometry.sideWeight geometry.sidePower
        (atHeight sign u ((geometry.room sign j).side u))).re| ≤ geometry.error.value u := by
  have hgeometry := (Complex.abs_re_le_norm _).trans
    (geometry.side_approximation sign j (atHeight sign u ((geometry.room sign j).side u))
      (ec_side_height_mem_band _ hu))
  have hzero := geometry.side_equation sign j u hu
  simp only [Complex.sub_re, hzero, zero_sub, abs_neg] at hgeometry
  simpa [ec_atHeight_re] using hgeometry

private theorem ec_own_scale_re_ge (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
    {u : ℝ} (hu : (geometry.room sign j).start < u) (herr : geometry.error.value u ≤ 1) :
    Real.exp (P.referenceLog j u - 1) *
        Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u)) ≤
      ((geometry.determination sign j).scale j
        (atHeight sign u ((geometry.room sign j).side u))).re := by
  set z := atHeight sign u ((geometry.room sign j).side u)
  have hz : z ∈ (geometry.room sign j).domain := ec_side_height_mem_band _ hu
  set logj := (geometry.determination sign j).logarithm j z
  have hreal := geometry.angular_real sign j j z le_rfl hz
  rw [ec_atHeight_re] at hreal
  have hre : P.referenceLog j u - 1 ≤ logj.re := by
    linarith [(abs_le.mp hreal).1, herr]
  have hη : 0 ≤ Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u)) :=
    (ec_cos_phase_pos geometry hz le_rfl).le
  have hscale : ((geometry.determination sign j).scale j z).re =
      Real.exp logj.re * Real.cos logj.im := by
    simp [BandDetermination.scale, Complex.exp_re, logj]
  have hcos : Real.cos logj.im =
      Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u)) := by
    simpa [ecPhase, logj, z] using
      (ec_cos_phase geometry sign j j u ((geometry.room sign j).side u)).symm
  rw [hscale, hcos]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) hη

private theorem ec_side_div_le (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
    {u : ℝ} (hu : (geometry.room sign j).start < u)
    (herr : geometry.error.value u ≤ 1) (hf : 2 < P.referenceLog j u) :
    ‖(geometry.determination sign j).scale j (atHeight sign u ((geometry.room sign j).side u)) /
        Complex.exp ((geometry.sidePower : ℂ) * Complex.log
          ((geometry.determination sign j).logarithm j
            (atHeight sign u ((geometry.room sign j).side u))))‖ ≤
      Real.exp (P.referenceLog j u + 1) / (P.referenceLog j u - 1) ^ 2 := by
  set z := atHeight sign u ((geometry.room sign j).side u)
  have hz : z ∈ (geometry.room sign j).domain := ec_side_height_mem_band _ hu
  set logj := (geometry.determination sign j).logarithm j z
  have hreal := geometry.angular_real sign j j z le_rfl hz
  rw [ec_atHeight_re] at hreal
  have hre_low : P.referenceLog j u - 1 ≤ logj.re := by
    linarith [(abs_le.mp hreal).1, herr]
  have hre_high : logj.re ≤ P.referenceLog j u + 1 := by
    linarith [(abs_le.mp hreal).2, herr]
  have hnorm_ge : P.referenceLog j u - 1 ≤ ‖logj‖ := by
    have habs : |logj.re| ≤ ‖logj‖ := Complex.abs_re_le_norm logj
    have hre0 : 0 ≤ logj.re := by linarith
    rw [abs_of_nonneg hre0] at habs
    exact habs.trans' hre_low
  have hbase : (1 : ℝ) ≤ P.referenceLog j u - 1 := by linarith
  have hpos : 0 < ‖logj‖ := by linarith
  have hw : ((geometry.sidePower : ℂ) * Complex.log logj).re =
      geometry.sidePower * Real.log ‖logj‖ := by
    rw [Complex.mul_re, Complex.log_re]
    simp [Complex.ofReal_re, Complex.ofReal_im]
  have hden : ‖Complex.exp ((geometry.sidePower : ℂ) * Complex.log logj)‖ =
      ‖logj‖ ^ geometry.sidePower := by
    rw [Complex.norm_exp, hw, mul_comm, ← Real.rpow_def_of_pos hpos]
  have hnum : ‖(geometry.determination sign j).scale j z‖ = Real.exp logj.re := by
    simp [BandDetermination.scale, Complex.norm_exp, logj]
  rw [norm_div, hnum, hden]
  have hexp : Real.exp logj.re ≤ Real.exp (P.referenceLog j u + 1) :=
    Real.exp_le_exp.mpr hre_high
  have hpow : (P.referenceLog j u - 1) ^ geometry.sidePower ≤ ‖logj‖ ^ geometry.sidePower :=
    Real.rpow_le_rpow (by linarith) hnorm_ge (by linarith [geometry.sidePower_lower])
  have hsq : (P.referenceLog j u - 1) ^ 2 ≤
      (P.referenceLog j u - 1) ^ geometry.sidePower := by
    rw [← Real.rpow_natCast (P.referenceLog j u - 1) 2]
    exact Real.rpow_le_rpow_of_exponent_le hbase geometry.sidePower_lower
  have hchain : (P.referenceLog j u - 1) ^ 2 ≤ ‖logj‖ ^ geometry.sidePower := hsq.trans hpow
  have hden_pos : 0 < (P.referenceLog j u - 1) ^ 2 := pow_pos (by linarith) 2
  have h1 : Real.exp logj.re / ‖logj‖ ^ geometry.sidePower ≤
      Real.exp (P.referenceLog j u + 1) / ‖logj‖ ^ geometry.sidePower :=
    div_le_div_of_nonneg_right hexp (by positivity)
  have h2 : Real.exp (P.referenceLog j u + 1) / ‖logj‖ ^ geometry.sidePower ≤
      Real.exp (P.referenceLog j u + 1) / (P.referenceLog j u - 1) ^ 2 :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hchain
  exact h1.trans h2

private theorem ec_later_scale_re_le (geometry : AngularGeometry P) (sign : Bool)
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

private theorem ec_later_abs_scale_sum_le (geometry : AngularGeometry P) (sign : Bool)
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

/-- At the outer side, `Λ cos(phase)` is controlled by the vanishing barrier error. -/
private theorem ec_side_rate_cos_le (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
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
    simp [s, BandDetermination.barrier, Complex.sub_re, Complex.re_sum]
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

private theorem ec_poly_exp_neg_tendsto (N : ℕ) :
    Tendsto (fun t : ℝ => t * (1 + Real.log t) ^ N * Real.exp (-t)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + 1))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have : 0 ≤ Real.log t := Real.log_nonneg ht
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hlog : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hpos : (0 : ℝ) ≤ 1 + Real.log t := by
      have : 0 ≤ Real.log t := Real.log_nonneg ht
      linarith
    have hle : 1 + Real.log t ≤ t := by linarith
    have hpow : (1 + Real.log t) ^ N ≤ t ^ N := pow_le_pow_left₀ hpos hle N
    have hexp : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    calc t * (1 + Real.log t) ^ N * Real.exp (-t)
        = t * ((1 + Real.log t) ^ N * Real.exp (-t)) := by ring
      _ ≤ t * (t ^ N * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hexp) (by linarith)
      _ = t ^ (N + 1) * Real.exp (-t) := by rw [← mul_assoc, pow_succ']

private theorem ec_log_poly_over_tendsto (N : ℕ) :
    Tendsto (fun t : ℝ => (1 + Real.log t) ^ N / t) atTop (𝓝 0) := by
  have haux : Tendsto (fun s : ℝ => (1 + s) ^ N * Real.exp (-s)) atTop (𝓝 0) := by
    have hg : Tendsto (fun s : ℝ => (2 : ℝ) ^ N * (s ^ N * Real.exp (-s))) atTop (𝓝 0) := by
      simpa [mul_zero] using
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).const_mul ((2 : ℝ) ^ N)
    refine squeeze_zero' ?_ ?_ hg
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      have h1 : 1 + s ≤ 2 * s := by linarith
      have hpow : (1 + s) ^ N ≤ (2 * s) ^ N := pow_le_pow_left₀ (by linarith) h1 N
      calc (1 + s) ^ N * Real.exp (-s)
          ≤ (2 * s) ^ N * Real.exp (-s) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ = (2 : ℝ) ^ N * (s ^ N * Real.exp (-s)) := by rw [mul_pow]; ring
  have hcomp := haux.comp Real.tendsto_log_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp [Function.comp_apply, Real.exp_neg, Real.exp_log ht, div_eq_mul_inv]

private def allGaps (m : ℕ) (g : ℝ) : List (RateExpression m × ℝ) :=
  (List.finRange m).flatMap fun a =>
    (List.finRange m).filterMap fun b =>
      if a < b then some (.add (.logarithm a) (.mul (.constant (-1)) (.logarithm b)), g) else none

private theorem mem_allGaps {m : ℕ} {g : ℝ} {a b : Fin m} (hab : a < b) :
    (.add (.logarithm a) (.mul (.constant (-1)) (.logarithm b)), g) ∈ allGaps m g := by
  simp only [allGaps, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  refine ⟨a, ?_⟩
  refine ⟨b, ?_⟩
  simp [hab]

private theorem allGaps_spec {m : ℕ} {g : ℝ} {e : RateExpression m × ℝ} (he : e ∈ allGaps m g) :
    ∃ a b : Fin m, a < b ∧ e = (.add (.logarithm a) (.mul (.constant (-1)) (.logarithm b)), g) := by
  simp only [allGaps, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at he
  rcases he with ⟨a, b, hb⟩
  split_ifs at hb with hab
  cases hb
  exact ⟨a, b, hab, rfl⟩

/-- The rate times the cosine of the own phase at the side is uniformly small along
`readyFilter`. Source: 02-flags.tex:581–597,672–690. -/
theorem uniform_side_rate_cos {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ)
    {P1 : ℕ → FreePath F} (G : ∀ q, AngularGeometry (P1 q))
    (hlog : ∀ q, (P1 q).referenceLog = (A.test q).path.referenceLog)
    {K W : ℝ} {N : ℕ} (e : VanishingModulus) (hK : ∀ q, (G q).constant ≤ K)
    (hW : ∀ q, (G q).sideWeight ≤ W) (hN : ∀ q, (G q).polylogPower ≤ N)
    (he : ∀ q u, (G q).commonStart < u → (G q).error.value u ≤ e.value u) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in readyFilter A, ∀ sign (j : Fin m), ((G x.1).room sign j).start < x.2 →
      (P1 x.1).rate j x.2 * Real.cos (lateralSign sign *
        (((G x.1).determination sign j).logarithm j
          (atHeight sign x.2 (((G x.1).room sign j).side x.2))).im) ≤ δ := by
  by_cases hm : m = 0
  · subst hm
    refine Eventually.of_forall fun x sign j => Fin.elim0 j
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hm_real : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hK_pos : 0 < K := (G 0).constant_positive.trans_le (hK 0)
  have hW_pos : 0 < W := (G 0).sideWeight_positive.trans_le (hW 0)
  let ε1 : ℝ := δ / (6 * Real.exp 1 * K)
  have he1_pos : 0 < ε1 := by positivity
  let ε3 : ℝ := δ / (24 * (Real.exp 1) ^ 2 * K)
  have he3_pos : 0 < ε3 := by positivity
  let ε2 : ℝ := δ / (12 * (Real.exp 1) ^ 2 * W * K ^ 2 * (m : ℝ))
  have he2_pos : 0 < ε2 := by positivity
  let σ_bound : ℝ := Real.exp (-2) / (2 * W * (m : ℝ))
  have hσ_pos : 0 < σ_bound := by positivity
  obtain ⟨T_time, hT_time⟩ := eventually_atTop.mp
    (e.tends_zero.eventually (Iio_mem_nhds one_pos))
  obtain ⟨T_poly1, hT_poly1⟩ := eventually_atTop.mp
    ((ec_poly_exp_neg_tendsto N).eventually (Iio_mem_nhds he1_pos))
  obtain ⟨T_over, hT_over⟩ := eventually_atTop.mp
    ((ec_log_poly_over_tendsto N).eventually (Iio_mem_nhds he3_pos))
  obtain ⟨T_poly2, hT_poly2⟩ := eventually_atTop.mp
    ((ec_poly_exp_neg_tendsto N).eventually (Iio_mem_nhds he2_pos))
  obtain ⟨T_exp, hT_exp⟩ := eventually_atTop.mp
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (Iio_mem_nhds hσ_pos))
  let T_log := max 3 (max T_poly1 T_over)
  let T_gap := max 1 (max T_exp T_poly2)
  let last : Fin m := ⟨m - 1, by omega⟩
  let H : RateThreshold m := ⟨
    (.logarithm last, Real.exp T_time) ::
    ((List.finRange m).map fun j => (.logarithm j, T_log)) ++
    allGaps m T_gap⟩
  have hgate : familyGate A H := by
    intro item hitem
    simp only [H, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and] at hitem
    rcases hitem with (rfl | ⟨j, hj⟩) | he_gap
    · obtain ⟨t, ht, ht_eq⟩ := A.logarithm_comparisons last
      exact ⟨t, ht, by rw [ht_eq]⟩
    · cases hj
      obtain ⟨t, ht, ht_eq⟩ := A.logarithm_comparisons j
      exact ⟨t, ht, by rw [ht_eq]⟩
    · obtain ⟨a, b, hab, rfl⟩ := allGaps_spec he_gap
      obtain ⟨t, ht, ht_eq⟩ := A.gap_comparisons a b hab
      exact ⟨t, ht, by rw [ht_eq]⟩
  have hfree : H.ClockFree := by
    intro item hitem
    simp only [H, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and] at hitem
    rcases hitem with (rfl | ⟨j, hj⟩) | he_gap
    · trivial
    · cases hj
      trivial
    · obtain ⟨a, b, hab, rfl⟩ := allGaps_spec he_gap
      simp [RateExpression.ClockFree]
  have hmem : {x : ℕ × ℝ | H.Ready (A.test x.1).path x.2} ∈ readyFilter A :=
    readyFilter_ready_of_clockFree A H hgate hfree
  refine Filter.mem_of_superset hmem fun ⟨q, u⟩ hx sign j hu => ?_
  have hlast_ready := hx (.logarithm last, Real.exp T_time) (by
    simp only [H, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inl trivial))
  dsimp [RateExpression.eval] at hlast_ready
  rw [← hlog q] at hlast_ready
  have hstart_path : (P1 q).start < u :=
    lt_of_le_of_lt (G q).path_start (by rwa [(G q).common_start sign j] at hu)
  have hlast_eq : (P1 q).smallestNode = last := by
    ext
    change (P1 q).smallestNode.val = m - 1
    have := (P1 q).smallest_last
    omega
  have hsmall : (P1 q).referenceLog last u = Real.exp u := by
    rw [← hlast_eq, (P1 q).smallest_log u hstart_path]
  rw [hsmall] at hlast_ready
  have hTu : T_time ≤ u := Real.exp_le_exp.mp hlast_ready
  have herr_e : e.value u ≤ 1 := (hT_time u hTu).le
  have herr : (G q).error.value u ≤ 1 := (he q u (by rwa [(G q).common_start sign j] at hu)).trans herr_e
  have hj_ready := hx (.logarithm j, T_log) (by
    simp only [H, List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange, true_and]
    exact Or.inl (Or.inr ⟨j, rfl⟩))
  dsimp [RateExpression.eval] at hj_ready
  rw [← hlog q] at hj_ready
  have hf : 2 < (P1 q).referenceLog j u := by
    have : 3 ≤ T_log := le_max_left _ _
    linarith
  set s := Finset.univ.filter (fun i : Fin m => j < i)
  have hgap_bounds : ∀ i ∈ s,
      1 ≤ (P1 q).referenceLog j u - (P1 q).referenceLog i u ∧
      T_gap ≤ (P1 q).referenceLog j u - (P1 q).referenceLog i u := by
    intro i hi
    have hi' : j < i := by simpa [s, Finset.mem_filter] using hi
    have hgap_in : (.add (.logarithm j) (.mul (.constant (-1)) (.logarithm i)), T_gap) ∈
        H.comparisons := List.mem_append_right _ (mem_allGaps (g := T_gap) hi')
    have hready := hx _ hgap_in
    simp only [RateExpression.eval] at hready
    rw [← hlog q] at hready
    have hsub : T_gap ≤ (P1 q).referenceLog j u - (P1 q).referenceLog i u := by linarith [hready]
    have : 1 ≤ T_gap := le_max_left _ _
    exact ⟨by linarith, hsub⟩
  have hσle : (∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u))) ≤
      Real.exp (-2) / (2 * (G q).sideWeight) := by
    have hterm_le : ∀ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) ≤
        Real.exp (-T_gap) := fun i hi =>
      Real.exp_le_exp.mpr (neg_le_neg (hgap_bounds i hi).2)
    have hsum_le : ∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) ≤
        (s.card : ℝ) * Real.exp (-T_gap) := by
      have h1 := Finset.sum_le_sum hterm_le
      have h2 : ∑ i ∈ s, Real.exp (-T_gap) = (s.card : ℝ) * Real.exp (-T_gap) := by
        simp [nsmul_eq_mul]
      exact h1.trans_eq h2
    have hs_card : (s.card : ℝ) ≤ (m : ℝ) := by
      have : s.card ≤ m := by simpa using (Finset.card_le_univ s)
      exact Nat.cast_le.mpr this
    have hsum_m : (s.card : ℝ) * Real.exp (-T_gap) ≤ (m : ℝ) * Real.exp (-T_gap) :=
      mul_le_mul_of_nonneg_right hs_card (Real.exp_pos _).le
    have hT_gap_exp : T_exp ≤ T_gap := (le_max_left T_exp T_poly2).trans (le_max_right 1 _)
    have hexp_le : Real.exp (-T_gap) ≤ Real.exp (-T_exp) :=
      Real.exp_le_exp.mpr (neg_le_neg hT_gap_exp)
    have hexp_lt : Real.exp (-T_exp) < σ_bound := hT_exp T_exp le_rfl
    have hprod : (m : ℝ) * Real.exp (-T_gap) ≤ Real.exp (-2) / (2 * W) := by
      have hprod' : (m : ℝ) * Real.exp (-T_gap) ≤ (m : ℝ) * (Real.exp (-2) / (2 * W * (m : ℝ))) :=
        (mul_le_mul_of_nonneg_left hexp_le hm_real.le).trans
          (mul_le_mul_of_nonneg_left hexp_lt.le hm_real.le)
      calc (m : ℝ) * Real.exp (-T_gap)
          ≤ (m : ℝ) * (Real.exp (-2) / (2 * W * (m : ℝ))) := hprod'
        _ = Real.exp (-2) / (2 * W) := by
            field_simp [hm_real.ne']
    have hW_le : Real.exp (-2) / (2 * W) ≤ Real.exp (-2) / (2 * (G q).sideWeight) := by
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le
        (mul_pos two_pos (G q).sideWeight_positive)
        (mul_le_mul_of_nonneg_left (hW q) two_pos.le)
    exact hsum_le.trans (hsum_m.trans (hprod.trans hW_le))
  have hmain := ec_side_rate_cos_le (G q) sign j hu herr hf hσle
  have hL_pos : 0 < (P1 q).referenceLog j u := by linarith [hf]
  have hL_ge1 : 1 ≤ (P1 q).referenceLog j u := by linarith [hf]
  have hlog_ge0 : 0 ≤ Real.log ((P1 q).referenceLog j u) := Real.log_nonneg hL_ge1
  have hbase_ge1 : 1 ≤ 1 + Real.log ((P1 q).referenceLog j u) := by linarith
  have hpow_le : (1 + Real.log ((P1 q).referenceLog j u)) ^ (G q).polylogPower ≤
      (1 + Real.log ((P1 q).referenceLog j u)) ^ N :=
    pow_le_pow_right₀ hbase_ge1 (hN q)
  have hrate_bound := ((G q).real_rate_bounds sign j j u hu).2
  have hrate_le : (P1 q).rate j u ≤ K * (P1 q).referenceLog j u *
      (1 + Real.log ((P1 q).referenceLog j u)) ^ N := by
    calc (P1 q).rate j u
        ≤ (G q).constant * (P1 q).referenceLog j u *
            (1 + Real.log ((P1 q).referenceLog j u)) ^ (G q).polylogPower := hrate_bound
      _ ≤ K * (P1 q).referenceLog j u *
            (1 + Real.log ((P1 q).referenceLog j u)) ^ (G q).polylogPower := by
          gcongr; exact hK q
      _ ≤ K * (P1 q).referenceLog j u *
            (1 + Real.log ((P1 q).referenceLog j u)) ^ N := by
          gcongr
  have hT_poly1_le : T_poly1 ≤ (P1 q).referenceLog j u := by
    have : T_poly1 ≤ T_log := (le_max_left T_poly1 T_over).trans (le_max_right 3 _)
    linarith [hj_ready]
  have hpoly1_val : (P1 q).referenceLog j u *
      (1 + Real.log ((P1 q).referenceLog j u)) ^ N *
      Real.exp (-((P1 q).referenceLog j u)) < ε1 :=
    hT_poly1 ((P1 q).referenceLog j u) hT_poly1_le
  have hTerm1 : (P1 q).rate j u * (G q).error.value u *
      Real.exp (-((P1 q).referenceLog j u)) ≤
      K * ((P1 q).referenceLog j u *
        (1 + Real.log ((P1 q).referenceLog j u)) ^ N *
        Real.exp (-((P1 q).referenceLog j u))) := by
    have h1 : (P1 q).rate j u * (G q).error.value u *
        Real.exp (-((P1 q).referenceLog j u)) ≤
        (P1 q).rate j u * 1 * Real.exp (-((P1 q).referenceLog j u)) := by
      have : 0 ≤ (P1 q).rate j u := ((G q).rates_positive sign j u hu).le
      gcongr
    have h2 : (P1 q).rate j u * 1 * Real.exp (-((P1 q).referenceLog j u)) ≤
        (K * (P1 q).referenceLog j u *
          (1 + Real.log ((P1 q).referenceLog j u)) ^ N) *
          Real.exp (-((P1 q).referenceLog j u)) := by
      rw [mul_one]
      have : 0 ≤ (P1 q).rate j u := ((G q).rates_positive sign j u hu).le
      gcongr
    have h3 : (K * (P1 q).referenceLog j u *
        (1 + Real.log ((P1 q).referenceLog j u)) ^ N) *
        Real.exp (-((P1 q).referenceLog j u)) =
        K * ((P1 q).referenceLog j u *
          (1 + Real.log ((P1 q).referenceLog j u)) ^ N *
          Real.exp (-((P1 q).referenceLog j u))) := by ring
    exact h1.trans (h2.trans_eq h3)
  have hTerm1_bound : 2 * Real.exp 1 * ((P1 q).rate j u * (G q).error.value u *
      Real.exp (-((P1 q).referenceLog j u))) ≤ δ / 3 := by
    have hmul : 2 * Real.exp 1 * ((P1 q).rate j u * (G q).error.value u *
        Real.exp (-((P1 q).referenceLog j u))) ≤
        2 * Real.exp 1 * (K * ε1) := by
      have := mul_le_mul_of_nonneg_left hpoly1_val.le hK_pos.le
      calc 2 * Real.exp 1 * ((P1 q).rate j u * (G q).error.value u *
            Real.exp (-((P1 q).referenceLog j u)))
          ≤ 2 * Real.exp 1 * (K * ((P1 q).referenceLog j u *
              (1 + Real.log ((P1 q).referenceLog j u)) ^ N *
              Real.exp (-((P1 q).referenceLog j u)))) :=
            mul_le_mul_of_nonneg_left hTerm1 (by positivity)
        _ ≤ 2 * Real.exp 1 * (K * ε1) := by gcongr
    have heq : 2 * Real.exp 1 * (K * ε1) = δ / 3 := by
      dsimp [ε1]
      field_simp; ring
    exact hmul.trans_eq heq
  have hT_over_le : T_over ≤ (P1 q).referenceLog j u := by
    have : T_over ≤ T_log := (le_max_right T_poly1 T_over).trans (le_max_right 3 _)
    linarith [hj_ready]
  have hover_val : (1 + Real.log ((P1 q).referenceLog j u)) ^ N /
      (P1 q).referenceLog j u < ε3 :=
    hT_over ((P1 q).referenceLog j u) hT_over_le
  have hhalf : (P1 q).referenceLog j u / 2 ≤ (P1 q).referenceLog j u - 1 := by linarith
  have hden : ((P1 q).referenceLog j u / 2) ^ 2 ≤ ((P1 q).referenceLog j u - 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hhalf 2
  have hdiv : (P1 q).rate j u / ((P1 q).referenceLog j u - 1) ^ 2 ≤
      (P1 q).rate j u / ((P1 q).referenceLog j u / 2) ^ 2 :=
    div_le_div_of_nonneg_left ((G q).rates_positive sign j u hu).le (pow_pos (by linarith) 2) hden
  have hsq : ((P1 q).referenceLog j u / 2) ^ 2 = ((P1 q).referenceLog j u) ^ 2 / 4 := by ring
  have hdiv2 : (P1 q).rate j u / ((P1 q).referenceLog j u - 1) ^ 2 ≤
      4 * K * ((1 + Real.log ((P1 q).referenceLog j u)) ^ N / (P1 q).referenceLog j u) := by
    calc (P1 q).rate j u / ((P1 q).referenceLog j u - 1) ^ 2
        ≤ (P1 q).rate j u / ((P1 q).referenceLog j u / 2) ^ 2 := hdiv
      _ = (P1 q).rate j u * 4 / ((P1 q).referenceLog j u) ^ 2 := by rw [hsq]; field_simp
      _ ≤ (K * (P1 q).referenceLog j u *
            (1 + Real.log ((P1 q).referenceLog j u)) ^ N) * 4 /
            ((P1 q).referenceLog j u) ^ 2 := by gcongr
      _ = 4 * K * ((1 + Real.log ((P1 q).referenceLog j u)) ^ N / (P1 q).referenceLog j u) := by
          field_simp
  have hTerm3_bound : 2 * Real.exp 1 * ((P1 q).rate j u * Real.exp 1 /
      ((P1 q).referenceLog j u - 1) ^ 2) ≤ δ / 3 := by
    have h1 : 2 * Real.exp 1 * ((P1 q).rate j u * Real.exp 1 /
        ((P1 q).referenceLog j u - 1) ^ 2) =
        2 * (Real.exp 1) ^ 2 * ((P1 q).rate j u / ((P1 q).referenceLog j u - 1) ^ 2) := by
      ring
    have h2 : 2 * (Real.exp 1) ^ 2 * ((P1 q).rate j u / ((P1 q).referenceLog j u - 1) ^ 2) ≤
        2 * (Real.exp 1) ^ 2 * (4 * K * ε3) := by
      have := (mul_le_mul_of_nonneg_left hover_val.le (by positivity : 0 ≤ 4 * K))
      have hcomp := hdiv2.trans this
      exact mul_le_mul_of_nonneg_left hcomp (by positivity)
    have heq : 2 * (Real.exp 1) ^ 2 * (4 * K * ε3) = δ / 3 := by
      dsimp [ε3]
      field_simp
      ring
    rw [h1]
    exact h2.trans_eq heq
  have hgap_terms : ∀ i ∈ s,
      Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) *
        ((P1 q).rate j u - (P1 q).rate i u) ≤ K * ε2 := by
    intro i hi
    have hi' : j < i := by simpa [s, Finset.mem_filter] using hi
    set gap := (P1 q).referenceLog j u - (P1 q).referenceLog i u
    have hgap_ge1 := (hgap_bounds i hi).1
    have hgap_T := (hgap_bounds i hi).2
    have hgap_log : 0 ≤ Real.log gap := Real.log_nonneg hgap_ge1
    have hgap_base : 1 ≤ 1 + Real.log gap := by linarith
    have hgap_pow : (1 + Real.log gap) ^ (G q).polylogPower ≤ (1 + Real.log gap) ^ N :=
      pow_le_pow_right₀ hgap_base (hN q)
    have hrate_diff := ((G q).real_gap_bounds sign j j i u hu hi').2
    have hdiff_le : (P1 q).rate j u - (P1 q).rate i u ≤ K * gap * (1 + Real.log gap) ^ N := by
      calc (P1 q).rate j u - (P1 q).rate i u
          ≤ (G q).constant * gap * (1 + Real.log gap) ^ (G q).polylogPower := hrate_diff
        _ ≤ K * gap * (1 + Real.log gap) ^ (G q).polylogPower := by
            gcongr; exact hK q
        _ ≤ K * gap * (1 + Real.log gap) ^ N := by
            gcongr
    have hT_poly2_le : T_poly2 ≤ gap := ((le_max_right T_exp T_poly2).trans (le_max_right 1 _)).trans hgap_T
    have hpoly2_val : gap * (1 + Real.log gap) ^ N * Real.exp (-gap) < ε2 :=
      hT_poly2 gap hT_poly2_le
    calc Real.exp (-gap) * ((P1 q).rate j u - (P1 q).rate i u)
        ≤ Real.exp (-gap) * (K * gap * (1 + Real.log gap) ^ N) := by
          gcongr
      _ = K * (gap * (1 + Real.log gap) ^ N * Real.exp (-gap)) := by ring
      _ ≤ K * ε2 := mul_le_mul_of_nonneg_left hpoly2_val.le hK_pos.le
  have hsum_gap_le : ∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) *
      ((P1 q).rate j u - (P1 q).rate i u) ≤ (m : ℝ) * (K * ε2) := by
    have h1 : ∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) *
        ((P1 q).rate j u - (P1 q).rate i u) ≤ ∑ i ∈ s, K * ε2 :=
      Finset.sum_le_sum hgap_terms
    have h2 : ∑ i ∈ s, K * ε2 = (s.card : ℝ) * (K * ε2) := by
      simp [nsmul_eq_mul]
    have hs_card : (s.card : ℝ) ≤ (m : ℝ) := by
      have : s.card ≤ m := by simpa using (Finset.card_le_univ s)
      exact Nat.cast_le.mpr this
    have h3 : (s.card : ℝ) * (K * ε2) ≤ (m : ℝ) * (K * ε2) :=
      mul_le_mul_of_nonneg_right hs_card (by positivity)
    exact h1.trans (h2.trans_le h3)
  have hTerm2_bound : 2 * Real.exp 1 * (2 * (G q).sideWeight * (G q).constant * Real.exp 1 *
      (∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) *
        ((P1 q).rate j u - (P1 q).rate i u))) ≤ δ / 3 := by
    have hcoeff : 2 * (G q).sideWeight * (G q).constant * Real.exp 1 ≤
        2 * W * K * Real.exp 1 := by
      have hW' := hW q
      have hK' := hK q
      have : 0 ≤ (G q).constant := (G q).constant_positive.le
      have : 0 ≤ (G q).sideWeight := (G q).sideWeight_positive.le
      gcongr
    have hmul : 2 * (G q).sideWeight * (G q).constant * Real.exp 1 *
        (∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) *
          ((P1 q).rate j u - (P1 q).rate i u)) ≤
        (2 * W * K * Real.exp 1) * ((m : ℝ) * (K * ε2)) := by
      have hnonneg : 0 ≤ ∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) *
          ((P1 q).rate j u - (P1 q).rate i u) := by
        refine Finset.sum_nonneg fun i hi => ?_
        have hi' : j < i := by simpa [s, Finset.mem_filter] using hi
        have horder := (G q).real_rate_order sign j j i u hu hi'
        exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr horder.le)
      exact mul_le_mul hcoeff hsum_gap_le hnonneg (by positivity)
    have htot : 2 * Real.exp 1 * (2 * (G q).sideWeight * (G q).constant * Real.exp 1 *
        (∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) *
          ((P1 q).rate j u - (P1 q).rate i u))) ≤
        2 * Real.exp 1 * ((2 * W * K * Real.exp 1) * ((m : ℝ) * (K * ε2))) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    have heq : 2 * Real.exp 1 * ((2 * W * K * Real.exp 1) * ((m : ℝ) * (K * ε2))) =
        δ / 3 := by
      dsimp [ε2]
      field_simp; ring
    exact htot.trans_eq heq
  have hphase_eq : ecPhase (G q) sign j j u (((G q).room sign j).side u) =
      lateralSign sign * (((G q).determination sign j).logarithm j
        (atHeight sign u (((G q).room sign j).side u))).im := rfl
  rw [hphase_eq] at hmain
  have hcomb : 2 * Real.exp 1 * (
      (P1 q).rate j u * (G q).error.value u * Real.exp (-((P1 q).referenceLog j u)) +
      2 * (G q).sideWeight * (G q).constant * Real.exp 1 *
        (∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) *
          ((P1 q).rate j u - (P1 q).rate i u)) +
      (P1 q).rate j u * Real.exp 1 / ((P1 q).referenceLog j u - 1) ^ 2) ≤ δ := by
    have hdist : 2 * Real.exp 1 * (
        (P1 q).rate j u * (G q).error.value u * Real.exp (-((P1 q).referenceLog j u)) +
        2 * (G q).sideWeight * (G q).constant * Real.exp 1 *
          (∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) *
            ((P1 q).rate j u - (P1 q).rate i u)) +
        (P1 q).rate j u * Real.exp 1 / ((P1 q).referenceLog j u - 1) ^ 2) =
        2 * Real.exp 1 * ((P1 q).rate j u * (G q).error.value u *
          Real.exp (-((P1 q).referenceLog j u))) +
        2 * Real.exp 1 * (2 * (G q).sideWeight * (G q).constant * Real.exp 1 *
          (∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) *
            ((P1 q).rate j u - (P1 q).rate i u))) +
        2 * Real.exp 1 * ((P1 q).rate j u * Real.exp 1 /
          ((P1 q).referenceLog j u - 1) ^ 2) := by ring
    rw [hdist]
    linarith [hTerm1_bound, hTerm2_bound, hTerm3_bound]
  exact hmain.trans hcomb

end Hilbert16.Separation
