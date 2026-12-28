import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.BackgroundBound
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
/-!
# Far test inputs lie in far bins
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- A weighted bound on the later real parts leaves a positive fraction of the leading row. -/
private theorem farBin_row_lower {d : ℕ} (c Z : Fin d → ℝ) (r : Fin d) (w : ℝ)
    (ha : 0 < c r) (hw : 0 < w)
    (hlow : ∀ l, l < r → c l = 0)
    (hZ : ∀ l, r ≤ l → 0 ≤ Z l)
    (hweight : w * c r = (∑ l, |c l|) + 2 * c r)
    (hratio : ∀ l, r < l → w * Z l ≤ Z r) :
    c r * Z r / w ≤ ∑ l, c l * Z l := by
  classical
  have ht : ∀ l ∈ (Finset.univ : Finset (Fin d)).erase r,
      -|c l| * Z r ≤ w * (c l * Z l) := by
    intro l hl
    have hne : l ≠ r := Finset.ne_of_mem_erase hl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlow l hlt]
    · have h1 := mul_le_mul_of_nonneg_right (neg_abs_le (c l)) (hZ l hgt.le)
      have h2 := mul_le_mul_of_nonneg_left h1 hw.le
      have h3 := mul_le_mul_of_nonneg_left (hratio l hgt) (abs_nonneg (c l))
      nlinarith
  have hsum := Finset.sum_le_sum ht
  have hleft : (∑ l ∈ (Finset.univ : Finset (Fin d)).erase r, -|c l| * Z r) =
      -(∑ l ∈ (Finset.univ : Finset (Fin d)).erase r, |c l|) * Z r := by
    rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  have hright : (∑ l ∈ (Finset.univ : Finset (Fin d)).erase r, w * (c l * Z l)) =
      w * ∑ l ∈ (Finset.univ : Finset (Fin d)).erase r, c l * Z l := by
    rw [Finset.mul_sum]
  rw [hleft, hright] at hsum
  have habs : (∑ l ∈ (Finset.univ : Finset (Fin d)).erase r, |c l|) ≤ ∑ l, |c l| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun l _ _ => abs_nonneg _)
  have hlower := mul_le_mul_of_nonneg_right habs (hZ r le_rfl)
  have hsplit : (∑ l, c l * Z l) =
      c r * Z r + ∑ l ∈ (Finset.univ : Finset (Fin d)).erase r, c l * Z l :=
    (Finset.add_sum_erase Finset.univ (fun l => c l * Z l) (Finset.mem_univ r)).symm
  apply (div_le_iff₀ hw).mpr
  rw [hsplit]
  have hweightZ := congrArg (fun q : ℝ => q * Z r) hweight
  have hpos := mul_nonneg ha.le (hZ r le_rfl)
  nlinarith

/-- An exponential divided by any fixed polynomial exceeds a prescribed constant. -/
private theorem farBin_exists_exp_div_pow (p : ℕ) (M : ℝ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ L : ℝ, T ≤ L → M ≤ Real.exp L / (1 + L) ^ p := by
  refine ⟨max 1 ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p * max M 1), le_max_left _ _, ?_⟩
  intro L hL
  have hL1 : (1 : ℝ) ≤ L := le_trans (le_max_left _ _) hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hfact : (0 : ℝ) < (Nat.factorial (p + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (p + 1)
  have htwo : (0 : ℝ) < (2 : ℝ) ^ p := pow_pos (by norm_num) p
  have hden : 0 < (Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p := mul_pos hfact htwo
  have hbound : (Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p * max M 1 ≤ L :=
    le_trans (le_max_right _ _) hL
  have h1L : 1 + L ≤ 2 * L := by linarith
  have hpow : (1 + L) ^ p ≤ (2 * L) ^ p :=
    pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + L) h1L p
  have hsplit : (2 * L) ^ p = (2 : ℝ) ^ p * L ^ p := by rw [mul_pow]
  have hden1 : 0 < (1 + L) ^ p := pow_pos (by linarith) p
  have hden2 : 0 < (2 : ℝ) ^ p * L ^ p := mul_pos htwo (pow_pos hL0 p)
  have hcmp : (1 + L) ^ p ≤ (2 : ℝ) ^ p * L ^ p := by
    rw [← hsplit]
    exact hpow
  have hseries : L ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) ≤ Real.exp L :=
    Real.pow_div_factorial_le_exp L hL0.le (p + 1)
  have hstep1 : Real.exp L / ((2 : ℝ) ^ p * L ^ p) ≤ Real.exp L / (1 + L) ^ p :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hden1 hcmp
  have hstep2 : (L ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)) / ((2 : ℝ) ^ p * L ^ p) ≤
      Real.exp L / ((2 : ℝ) ^ p * L ^ p) :=
    div_le_div_of_nonneg_right hseries (le_of_lt hden2)
  have hrew : (L ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)) / ((2 : ℝ) ^ p * L ^ p) =
      L / ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) := by
    have hLp : L ^ p ≠ 0 := (pow_pos hL0 p).ne'
    rw [div_div, pow_succ, mul_comm (L ^ p) L]
    have hassoc : (Nat.factorial (p + 1) : ℝ) * ((2 : ℝ) ^ p * L ^ p) =
        ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) * L ^ p := by ring
    rw [hassoc, mul_div_mul_right _ _ hLp]
  have hquot : L / ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) ≤
      Real.exp L / (1 + L) ^ p :=
    (hrew ▸ hstep2).trans hstep1
  have hM1 : max M 1 ≤ L / ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) := by
    rw [le_div_iff₀ hden]
    have hord : max M 1 * ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) =
        (Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p * max M 1 := by ring
    rw [hord]
    exact hbound
  calc M ≤ max M 1 := le_max_left _ _
    _ ≤ L / ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) := hM1
    _ ≤ Real.exp L / (1 + L) ^ p := hquot

/- The first nonzero coefficient of the bin row is positive and lies at or after every
retained band. Whole-room ratio dominance leaves a positive fraction of that leading
term. The retained polynomial buffer then exceeds the fixed background and modulus
bounds at a reference-logarithm threshold. The shared vanishing modulus is the input
needed by ratio dominance. -/
/-- Active weighted bands lie in far bins under the stated angular controls.
Only bands preceding binLimit use the bin modulus; earlier nodes in later bands are not
subject to angular_real. Source: `08-mixed.tex:1185–1222`; `02-flags.tex:581–657`. -/
theorem MixedWeightedChart.far_bins (X : MixedWeightedChart word A) (W : PacketRequest m n k b)
    (M : ℝ) (p : ℕ) (εm : VanishingModulus) (R₀ : ℝ) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W, ChartTestRooms X.extension T → T.geometry.constant ≤ M →
        T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.commonStart ≤ u → T.geometry.error.value u ≤ εm.value u) →
        ∀ sign (j : Fin m) z, j.val < X.binLimit →
          z ∈ (T.geometry.room sign j).domain →
          T.ordinary.value z ∈ Metric.ball (fun l => (b l : ℂ)) X.radius →
          T.geometry.error.value z.re ≤ 1 / 10 →
          H.Ready T.path z.re → R₀ ≤ binModulus X.extension X.binNode (T.input z) := by
  classical
  obtain ⟨r, hbr, ha, hlow⟩ := F.leading X.binNode X.bin_dependent
  let c : Fin m → ℝ := F.coefficient X.binNode
  let a₀ : ℝ := c r
  let S₀ : ℝ := ∑ l, |c l|
  let w : ℝ := 2 + S₀ / a₀
  have ha₀ : 0 < a₀ := ha
  have hS₀ : 0 ≤ S₀ := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hw : 0 < w := by dsimp [w]; positivity
  have hwa : w * a₀ = S₀ + 2 * a₀ := by
    dsimp [w]
    field_simp [ha₀.ne']
    ring
  have hrlim : X.binLimit ≤ r.val + 1 := by
    by_contra h
    have hz := X.bin_row_later r (by omega)
    linarith
  have hballE : Metric.ball (complexify b) (2 * X.radius) ⊆ X.baseExtension.domain := by
    intro x hx
    have hx4 := Metric.ball_subset_ball (by linarith [X.radius_pos] : 2 * X.radius ≤ 4 * X.radius) hx
    exact (X.ball_inside hx4).1.1.1
  obtain ⟨B₀, hB₀⟩ := exists_background_ball_bound X.baseExtension X.radius_pos hballE
  let B : ℝ := max B₀ 0
  let L₀ : ℝ := Real.log (max 1 R₀)
  obtain ⟨L, hL, hlarge⟩ := farBin_exists_exp_div_pow p (w / a₀ * (B + L₀))
  obtain ⟨H₀, hH₀, hratio⟩ := chart_ratio_dominance (n := n) (b := b) (C := D) r w hw.le εm
  let H : RateThreshold m := ⟨H₀.comparisons ++ [(.logarithm r, L)]⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH₀ e he
    · have heq : e = (.logarithm r, L) := List.mem_singleton.mp he
      subst e
      exact Or.inl ⟨r, rfl⟩
  intro T hrooms hM hp hpoly herr sign j z hj hz hballOrd herrz hready
  have hjr : j ≤ r := by change j.val ≤ r.val; omega
  have hready₀ : H₀.Ready T.path z.re :=
    fun e he => hready e (List.mem_append_left _ he)
  have hlog : L ≤ T.path.referenceLog r z.re :=
    hready (.logarithm r, L) (List.mem_append_right _ (by simp))
  have hsc : ∀ l, flagScales X.extension (T.input z) l =
      (T.geometry.determination sign j).scale l z :=
    fun l => flagScales_input_eq_scale X.extension T hz (hrooms.1 sign j z hz) l
  have hpos : ∀ l, j ≤ l → 0 ≤ ((T.geometry.determination sign j).scale l z).re := by
    intro l hjl
    have href := T.geometry.reference_positive sign j l z.re hz.1
    have hden : 0 < (1 + T.path.referenceLog l z.re) ^ T.geometry.bufferPower := by positivity
    exact (div_nonneg (Real.exp_pos _).le hden.le).trans
      (T.geometry.retained_buffer sign j l z hjl hz)
  have hside : w ≤ T.geometry.sideWeight := T.geometry.dependency_dominance X.binNode r ha hlow
  have hrats : ∀ l, r < l →
      w * ((T.geometry.determination sign j).scale l z).re ≤
        ((T.geometry.determination sign j).scale r z).re := by
    intro l hrl
    have h := hratio X.extension T hrooms hside (fun u hu => herr u hu.le) sign j z hjr hz hready₀ l hrl
    rwa [hsc l, hsc r] at h
  have hrow := farBin_row_lower c
    (fun l => ((T.geometry.determination sign j).scale l z).re) r w
    ha₀ hw hlow (fun l hrl => hpos l (hjr.trans hrl)) hwa hrats
  have hsumre : (∑ l, (c l : ℂ) * (T.geometry.determination sign j).scale l z).re =
      ∑ l, c l * ((T.geometry.determination sign j).scale l z).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun l _ => Complex.re_ofReal_mul _ _
  have href := T.geometry.reference_positive sign j r z.re hz.1
  have hpow : (1 + T.path.referenceLog r z.re) ^ T.geometry.bufferPower ≤
      (1 + T.path.referenceLog r z.re) ^ p := pow_le_pow_right₀ (by linarith) hp
  have hpolyLower : w / a₀ * (B + L₀) ≤ ((T.geometry.determination sign j).scale r z).re := by
    refine (hlarge _ hlog).trans (le_trans ?_ (T.geometry.retained_buffer sign j r z hjr hz))
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hpow
  have hmain : B + L₀ ≤ a₀ * ((T.geometry.determination sign j).scale r z).re / w := by
    apply (le_div_iff₀ hw).mpr
    have h := mul_le_mul_of_nonneg_left hpolyLower ha₀.le
    have hcanc : a₀ * (w / a₀ * (B + L₀)) = (B + L₀) * w := by
      field_simp [ha₀.ne']
    rwa [hcanc] at h
  have hbg : |((T.geometry.determination sign j).background z X.binNode).re| ≤ B := by
    rw [hrooms.1 sign j z hz X.binNode]
    exact (Complex.abs_re_le_norm _).trans ((hB₀ _ hballOrd X.binNode).trans (le_max_left _ _))
  have hdep := (T.geometry.determination sign j).dependency_identity z
    (T.geometry.domain_inside sign j hz) X.binNode X.bin_dependent
  have hlogLower : L₀ ≤ ((T.geometry.determination sign j).logarithm X.binNode z).re := by
    rw [hdep, Complex.add_re]
    change L₀ ≤ (∑ l, (c l : ℂ) * (T.geometry.determination sign j).scale l z).re + _
    rw [hsumre]
    have hb := (abs_le.mp hbg).1
    linarith [hmain, hrow]
  have hnorm : binModulus X.extension X.binNode (T.input z) =
      Real.exp (((T.geometry.determination sign j).logarithm X.binNode z).re) := by
    unfold binModulus
    rw [hsc X.binNode, BandDetermination.scale, Complex.norm_exp]
  rw [hnorm]
  calc
    R₀ ≤ max 1 R₀ := le_max_right _ _
    _ = Real.exp L₀ := (Real.exp_log (show 0 < max 1 R₀ by positivity)).symm
    _ ≤ _ := Real.exp_le_exp.mpr hlogLower

end Hilbert16.MixedLayers
