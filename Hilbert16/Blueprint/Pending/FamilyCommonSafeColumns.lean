import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.FamilyCommonSafeColumns.Bounds
import Hilbert16.Blueprint.Pending.FamilyCommonSafeColumns.Collar
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Pending.WindowPeriodCounting
import Hilbert16.SafeColumns.Columns
/-! # Common safe columns of finitely many pole sweeps on a controlled family -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter

private theorem safe_of_re_detuning {w : ℂ} {x p δ η : ℝ} (hδ : δ ≤ 1)
    (hreal : δ + η ≤ |x - p|)
    (hshift : |w.im| < 1 → |w.re - x| ≤ η) : δ ≤ ‖w - (p : ℂ)‖ := by
  by_cases him : |w.im| < 1
  · have h1 := hshift him
    have h2 := abs_sub_le x w.re p
    have h3 : |w.re - p| ≤ ‖w - (p : ℂ)‖ := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (w - (p : ℂ))
    rw [abs_sub_comm x w.re] at h2
    linarith
  · have h1 : 1 ≤ |w.im| := le_of_not_gt him
    have h2 := Complex.abs_im_le_norm (w - (p : ℂ))
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
    linarith

/- Choose the detuned column in the middle half of the ready interval. Active
exceptional windows have real width at most a quarter of that interval's length,
so the sweep controls are available on the whole window. Their displacement and
the complex real-part shift each consume half the remaining detuning slack.
Source: `02-flags.tex:842–917`; `03-separation.tex:149–172`. -/
/-- **Common safe columns of finite pole sweeps on a controlled family**: for every interval length
and entering-collar window constant there are a `δ ∈ (0, 1/2]` and a threshold built from the
family's comparison expressions such that every ready interval of that length after the common start
of a member contains a column that is `δ`-safe for all sweeps at once.
Source: `02-flags.tex:842–899`; `03-separation.tex:149–172`. -/
theorem FamilyPoleSweeps.exists_safe_columns {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι} {σ : Type}
    [Finite σ] (S : FamilyPoleSweeps T σ) (L Cw : ℝ) (hL : 0 < L) (hCw : 0 < Cw) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      (∀ i e, e ∈ H.comparisons → Tendsto (e.1.eval (T.test i).path) atTop atTop) ∧
      ∀ i a, (T.test i).geometry.commonStart < a →
        (∀ u ∈ Icc a (a + L), H.Ready (T.test i).path u) →
        ∃ u ∈ Icc a (a + L), S.SafeAt Cw δ i u := by
  classical
  letI := Fintype.ofFinite σ
  let r := Fintype.card σ
  let e : Fin r ≃ σ := (Fintype.equivFin σ).symm
  let per : Fin r → ℝ := fun c => S.period (e c)
  let off : Fin r → ℝ := fun c => S.offset (e c)
  let δ := Hilbert16.SafeColumns.detuning per
  obtain ⟨hδ, hδ2, hδh⟩ := Hilbert16.SafeColumns.detuning_spec per
    (fun c => S.period_positive (e c))
  refine ⟨δ, hδ, hδ2, ?_⟩
  let G := max (S.constant + 1) T.commonBound
  have hGS : S.constant ≤ G := (by linarith : S.constant ≤ S.constant + 1).trans (le_max_left _ _)
  have hGT : T.commonBound ≤ G := le_max_right _ _
  have hG : 0 < G := T.commonBound_positive.trans_le hGT
  obtain ⟨F₀, D₀, hF₀1, hF₀7, hF₀D, hDspec⟩ :=
    FamilyCommonSafeColumns.exists_collar_bounds G T.startFloor Cw δ L T.polylogBound hδ hL
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let X : ℝ := 1 + G * (∑ c, per c) / Real.log 2
  have hsum : ∀ c, per c ≤ ∑ c, per c := fun c =>
    Finset.single_le_sum (f := per) (fun c _ => (S.period_positive (e c)).le) (Finset.mem_univ c)
  have hX : 0 < X := by
    have : 0 ≤ G * (∑ c, per c) / Real.log 2 :=
      div_nonneg (mul_nonneg hG.le (Finset.sum_nonneg fun c _ => (S.period_positive (e c)).le)) hlog2.le
    dsimp only [X]
    linarith
  have hXh : ∀ c, S.constant * per c ≤ X * Real.log 2 := by
    intro c
    have hexpr : X * Real.log 2 = Real.log 2 + G * ∑ c, per c := by
      dsimp only [X]
      field_simp
    rw [hexpr]
    have hper : 0 ≤ per c := (S.period_positive (e c)).le
    calc S.constant * per c ≤ G * per c := mul_le_mul_of_nonneg_right hGS hper
      _ ≤ G * ∑ c, per c := mul_le_mul_of_nonneg_left (hsum c) hG.le
      _ ≤ Real.log 2 + G * ∑ c, per c := by linarith
  let M : ℝ := 1 + 32 * ((r : ℝ) + 1) * δ / (L / 2)
  have hM : 0 < M := by dsimp only [M]; positivity
  have hML : 32 * ((r : ℝ) + 1) * δ ≤ M * (L / 2) := by
    have : M * (L / 2) = L / 2 + 32 * ((r : ℝ) + 1) * δ := by
      dsimp only [M]
      field_simp
    linarith
  obtain ⟨H₁, hgate₁, hdiv₁, hfar⟩ := S.far X M
  have hUev : ∀ᶠ u in atTop, S.shift.value u ≤ δ / 2 ∧ T.geometry_error.value u ≤ 1 :=
    (S.shift.tends_zero.eventually (ge_mem_nhds (by positivity))).and
      (T.geometry_error.tends_zero.eventually (ge_mem_nhds one_pos))
  obtain ⟨U, hU⟩ := eventually_atTop.mp hUev
  obtain ⟨H, hgate, hdiv, hready⟩ :=
    FamilyCommonSafeColumns.exists_threshold T H₁ hgate₁ hdiv₁ F₀ U
  refine ⟨H, hgate, hdiv, ?_⟩
  intro i a hstart hinterval
  have hr : ∀ s ∈ Icc a (a + L), H₁.Ready (T.test i).path s :=
    fun s hs => (hready i s (hinterval s hs)).1
  choose x hx hx' hdata using hfar i a L hstart hr
  have hsub : Icc (a + L / 4) (a + L / 4 + L / 2) ⊆ Icc a (a + L) := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨u, hu, hdet⟩ := Hilbert16.MixedLayers.exists_window_detuned_column
    (fun c => x (e c)) off per (a + L / 4) (L / 2) δ M X S.constant
    (by positivity) hδ hM hX S.constant_nonnegative hδh hML hXh
    (fun c => hx (e c)) (fun c => hx' (e c))
    (fun c s hs => (hdata (e c) s (hsub hs)).2.1)
    (fun c s hs => (hdata (e c) s (hsub hs)).2.2.1)
    (fun c s hs => (hdata (e c) s (hsub hs)).2.2.2.1)
  have huI := hsub hu
  have hdet' : ∀ c (q : ℤ), 2 * δ ≤ |x c u - (S.offset c + S.period c * q)| := by
    intro c q
    simpa only [off, per, Equiv.apply_symm_apply] using hdet (e.symm c) q
  have hagree : ∀ c s, s ∈ Icc a (a + L) → x c s = (S.value i c s).re :=
    fun c s hs => (hdata c s hs).1
  have hsmall : ∀ s ∈ Icc a (a + L), S.shift.value s ≤ δ / 2 ∧
      (T.test i).geometry.error.value s ≤ 1 := by
    intro s hs
    have hPs : (T.test i).path.start < s :=
      (T.test i).geometry.path_start.trans_lt (hstart.trans_le hs.1)
    have hUs := (hready i s (hinterval s hs)).2.2 hPs
    exact ⟨(hU s hUs).1, (T.geometry_error_bound i s
      ((T.test i).cut_lt_of_commonStart_lt (hstart.trans_le hs.1)).le).trans (hU s hUs).2⟩
  refine ⟨u, huI, ?_, ?_, ?_⟩
  · intro _ c q
    have hnorm := Complex.abs_re_le_norm
      (S.value i c u - ((S.offset c + S.period c * q : ℝ) : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at hnorm
    rw [← hagree c u huI] at hnorm
    exact (hdet' c q).trans hnorm
  · intro c sign z hz hzu q
    apply safe_of_re_detuning (x := x c u) (η := δ) (by linarith)
    · linarith [hdet' c q]
    · intro him
      have hshift := S.complex_shift i c sign z hz him
      rw [hzu, ← hagree c u huI] at hshift
      exact hshift.trans ((hsmall u huI).1.trans (by linarith))
  · intro c hj hactive sign z hz _ hzstart hwin q
    have hfF₀ := (hready i u (hinterval u huI)).2.1 (S.owner c)
    obtain ⟨hzI, hmove⟩ := FamilyCommonSafeColumns.collar_change S G Cw δ L F₀ D₀
      hG hGT hGS hCw.le hF₀7 hF₀D hDspec i c a u hstart hu hL hfF₀
      (fun s hs => (hsmall s hs).2) (x c) (hx c)
      (fun s hs => hM.trans_le (hdata c s hs).2.2.1)
      (fun s hs => (hdata c s hs).2.2.2.2) hj hactive z.re hzstart hwin
    apply safe_of_re_detuning (x := x c z.re) (η := δ / 2) (by linarith)
    · have htriangle := abs_sub_le (x c u) (x c z.re) (S.offset c + S.period c * q)
      rw [abs_sub_comm (x c u) (x c z.re)] at htriangle
      linarith [hdet' c q]
    · intro him
      have hshift := S.complex_shift i c sign z hz him
      rw [← hagree c z.re hzI] at hshift
      exact hshift.trans (hsmall z.re hzI).1

end Hilbert16.Blueprint
