import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.PassageActionRoom
import Hilbert16.AdditiveB.Pending.PassageFieldBounds
import Hilbert16.AdditiveB.Pending.PassagePathRegular
import Hilbert16.AdditiveB.Pending.PassageProfileBounds
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.Pending.AnalyticVolterra
/-! # The complex residual passage as a holomorphic Volterra solution -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private def passagePathParameter {S : AdditiveBSpec}
    (p : ℂ × ℂ × AdditiveBBoundedPoint S) : ℂ × ℂ × ℂ :=
  (p.1, p.2.2.1, p.2.1)

private lemma passagePathParameter_continuous {S : AdditiveBSpec} :
    Continuous (passagePathParameter (S := S)) := by
  unfold passagePathParameter
  fun_prop

private lemma passagePathParameter_analyticAt {S : AdditiveBSpec}
    (p : ℂ × ℂ × AdditiveBBoundedPoint S) :
    AnalyticAt ℂ passagePathParameter p := by
  have hq : AnalyticAt ℂ (fun z : ℂ × ℂ × AdditiveBBoundedPoint S => z.1) p :=
    analyticAt_fst
  have hpq : AnalyticAt ℂ (fun z : ℂ × ℂ × AdditiveBBoundedPoint S => z.2) p :=
    analyticAt_snd
  have hQ : AnalyticAt ℂ (fun z : ℂ × ℂ × AdditiveBBoundedPoint S => z.2.1) p :=
    analyticAt_fst.comp hpq
  have hy : AnalyticAt ℂ (fun z : ℂ × ℂ × AdditiveBBoundedPoint S => z.2.2) p :=
    analyticAt_snd.comp hpq
  have hδ : AnalyticAt ℂ (fun z : ℂ × ℂ × AdditiveBBoundedPoint S => z.2.2.1) p :=
    analyticAt_fst.comp hy
  have hpair := hδ.prod hQ
  change AnalyticAt ℂ (fun z : ℂ × ℂ × AdditiveBBoundedPoint S =>
    (z.1, z.2.2.1, z.2.1)) p
  exact hq.prod hpair

private lemma passageTrajectory_analyticAt_clog {z : ℂ}
    (hz : z ∈ Complex.slitPlane) : AnalyticAt ℂ Complex.log z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [Complex.isOpen_slitPlane.eventually_mem hz] with w hw
  exact Complex.differentiableAt_log hw

private lemma passageTrajectory_analyticAt_clog_comp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {x : E}
    (hf : AnalyticAt ℂ f x) (hz : f x ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun y => Complex.log (f y)) x := by
  have hlog := passageTrajectory_analyticAt_clog (z := f x) hz
  exact AnalyticAt.comp (g := Complex.log) (f := f) hlog hf

private lemma additiveBBoundedBox_isOpen (S : AdditiveBSpec) (r σ ρ : ℝ) :
    IsOpen (additiveBBoundedBox S r σ ρ) := by
  have hδ : IsOpen {y : AdditiveBBoundedPoint S | ‖y.1‖ < r} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have hslow : IsOpen {y : AdditiveBBoundedPoint S | ‖y.2.1‖ < r} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
  have hleft : IsOpen {y : AdditiveBBoundedPoint S | ‖y.2.2.1‖ < r} :=
    isOpen_lt
      (continuous_norm.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      continuous_const
  have hright : IsOpen {y : AdditiveBBoundedPoint S | ‖y.2.2.2.1‖ < r} :=
    isOpen_lt
      (continuous_norm.comp (continuous_fst.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))) continuous_const
  have hstate : IsOpen {y : AdditiveBBoundedPoint S |
      ‖y.2.2.2.2.1 - (S.stateCenter : ℂ)‖ < σ} :=
    isOpen_lt (continuous_norm.comp
      ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp continuous_snd)))).sub continuous_const)) continuous_const
  have hparam : IsOpen {y : AdditiveBBoundedPoint S |
      ‖y.2.2.2.2.2 - complexify S.parameterCenter‖ < ρ} :=
    isOpen_lt (continuous_norm.comp
      ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp continuous_snd)))).sub continuous_const)) continuous_const
  change IsOpen
    ({y : AdditiveBBoundedPoint S | ‖y.1‖ < r} ∩
      ({y : AdditiveBBoundedPoint S | ‖y.2.1‖ < r} ∩
        ({y : AdditiveBBoundedPoint S | ‖y.2.2.1‖ < r} ∩
          ({y : AdditiveBBoundedPoint S | ‖y.2.2.2.1‖ < r} ∩
            ({y : AdditiveBBoundedPoint S | ‖y.2.2.2.2.1 - (S.stateCenter : ℂ)‖ < σ} ∩
              {y : AdditiveBBoundedPoint S |
                ‖y.2.2.2.2.2 - complexify S.parameterCenter‖ < ρ})))))
  exact hδ.inter (hslow.inter (hleft.inter (hright.inter (hstate.inter hparam))))

private lemma passageDomain_eq_pathRoom (S : AdditiveBSpec)
    {θ s ε r σ ρ : ℝ} (hr : r ≤ 1 / 1024) :
    additiveBPassageDomain S θ s ε r σ ρ =
      {p | passagePathParameter p ∈ passagePathRoom θ s ε ∧
        p.2.2 ∈ additiveBBoundedBox S r σ ρ} := by
  ext p
  simp only [additiveBPassageDomain, additiveBLateralDomain, passagePathRoom,
    passagePathParameter, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (⟨hclock, hbox⟩ | ⟨hclock, hbox⟩)
    · refine ⟨⟨Or.inl hclock, ?_⟩, hbox⟩
      have hδ : ‖p.2.2.1‖ < r := by simpa [additiveBBoundedBox] using hbox.1
      exact lt_of_lt_of_le hδ hr
    · refine ⟨⟨Or.inr hclock, ?_⟩, hbox⟩
      have hδ : ‖p.2.2.1‖ < r := by simpa [additiveBBoundedBox] using hbox.1
      exact lt_of_lt_of_le hδ hr
  · rintro ⟨⟨hclock | hclock, hδ⟩, hbox⟩
    · exact Or.inl ⟨hclock, hbox⟩
    · exact Or.inr ⟨hclock, hbox⟩

private lemma additiveB_mem_slitPlane_of_close {a w : ℂ} (ha : 0 < a.re)
    (hd : ‖w - a‖ ≤ ‖a‖ / 64) : w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hw : w.im = 0
  · left
    have him : |a.im| ≤ ‖a‖ / 64 := by
      calc
        |a.im| = |(a - w).im| := by rw [Complex.sub_im, hw, sub_zero]
        _ ≤ ‖a - w‖ := Complex.abs_im_le_norm _
        _ = ‖w - a‖ := norm_sub_rev _ _
        _ ≤ ‖a‖ / 64 := hd
    have hsq : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
      have h := Complex.sq_norm_sub_sq_im a
      nlinarith
    have himsq : a.im ^ 2 ≤ (‖a‖ / 64) ^ 2 := by
      rw [← sq_abs a.im]
      exact (sq_le_sq₀ (abs_nonneg a.im) (by positivity)).2 him
    have hreSq : (‖a‖ / 2) ^ 2 < a.re ^ 2 := by
      have hn : 0 < ‖a‖ := lt_of_lt_of_le ha (Complex.re_le_norm a)
      nlinarith [hsq, himsq, sq_pos_of_pos hn]
    have hreAbs : ‖a‖ / 2 < |a.re| := by
      by_contra h
      have hle : |a.re| ≤ ‖a‖ / 2 := le_of_not_gt h
      have hleSq := (sq_le_sq₀ (abs_nonneg a.re) (by positivity)).2 hle
      rw [sq_abs] at hleSq
      nlinarith [hreSq, hleSq]
    rw [abs_of_pos ha] at hreAbs
    have hreDiff : |w.re - a.re| ≤ ‖a‖ / 64 := by
      exact (Complex.abs_re_le_norm (w - a)).trans hd
    have hwre : 0 < w.re := by
      have := (abs_le.mp hreDiff).1
      nlinarith
    exact hwre
  · exact Or.inr hw

private lemma additiveB_inverseCenter_data {q δ A : ℂ}
    (hp : (q, δ, A) ∈ Hilbert16.AdditiveA.inverseActionRoom) :
    q ≠ 0 ∧ A ≠ 0 ∧ 0 < ‖A / q‖ ∧ 1 / 2 < ‖A / q‖ ∧
      -(‖A / q‖ / 2) < (A / q).re := by
  rcases hp with ⟨hδ, hqA, hsector⟩
  have hA : A ≠ 0 := by
    intro h
    rw [h] at hqA
    simp at hqA
    have : 0 ≤ ‖q‖ / 2 := by positivity
    linarith
  have hq : q ≠ 0 := by
    intro h
    rw [h] at hsector
    simp at hsector
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hApos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have ht : 1 / 2 < ‖A‖ / ‖q‖ := by
    apply (lt_div_iff₀ hqpos).2
    nlinarith [hqA]
  have hcenter : -(‖A / q‖ / 2) < (A / q).re := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq, Complex.norm_div]
    have hcross : -(‖A‖ * ‖q‖ / 2) < A.re * q.re + A.im * q.im := by
      simpa [Complex.mul_re] using hsector
    rw [← add_div]
    have hleft : -(‖A‖ / ‖q‖ / 2) =
        (-(‖A‖ * ‖q‖ / 2)) / ‖q‖ ^ 2 := by
      field_simp [ne_of_gt hqpos]
    rw [hleft]
    apply (lt_div_iff₀ (sq_pos_of_pos hqpos)).2
    have hmul : (-(‖A‖ * ‖q‖ / 2) / ‖q‖ ^ 2) * ‖q‖ ^ 2 =
        -(‖A‖ * ‖q‖ / 2) := by
      field_simp [ne_of_gt hqpos]
    rw [hmul]
    exact hcross
  exact ⟨hq, hA, norm_pos_iff.mpr (div_ne_zero hA hq),
    by simpa [Complex.norm_div] using ht, hcenter⟩

private lemma additiveB_slitPlane_of_center_disk {c y : ℂ}
    (hc : 0 < ‖c‖) (hsector : -(‖c‖ / 2) < c.re)
    (hd : ‖y - c‖ ≤ ‖c‖ / 4) : y ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : y.im = 0
  · left
    have himc : |c.im| ≤ ‖c‖ / 4 := by
      have h := Complex.abs_im_le_norm (c - y)
      rw [Complex.sub_im, him, sub_zero, norm_sub_rev] at h
      exact h.trans hd
    have hsquare : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
      have h := Complex.sq_norm_sub_sq_im c
      nlinarith
    have habs : ‖c‖ / 2 < |c.re| := by
      have hsqim : c.im ^ 2 ≤ (‖c‖ / 4) ^ 2 := by
        rw [← sq_abs c.im]
        nlinarith [himc, sq_nonneg (‖c‖ / 4 - |c.im|), abs_nonneg c.im]
      have hsqre : (‖c‖ / 2) ^ 2 < c.re ^ 2 := by
        nlinarith [hsquare, hsqim, sq_nonneg (‖c‖)]
      nlinarith [sq_abs c.re, abs_nonneg c.re]
    have hcre : ‖c‖ / 2 < c.re := by
      by_contra h
      have hle : c.re ≤ ‖c‖ / 2 := le_of_not_gt h
      by_cases hn : c.re < 0
      · rw [abs_of_neg hn] at habs
        linarith [hsector]
      · rw [abs_of_nonneg (le_of_not_gt hn)] at habs
        linarith
    have hreal : |y.re - c.re| ≤ ‖c‖ / 4 := by
      exact (Complex.abs_re_le_norm (y - c)).trans hd
    have hyre : 0 < y.re := by
      have h := (abs_le.mp hreal).1
      nlinarith [hc]
    exact hyre
  · exact Or.inr him

private lemma additiveBPassagePath_log_domains_side {θ s ε M : ℝ} (hθ : 3 ≤ θ)
    (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s) (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {upper : Bool} {p : ℂ × ℂ × ℂ} (hp : (p.1, p.2.2) ∈
      additiveWideClockRoom θ s ε upper) (hδ : ‖p.2.1‖ < 1 / 1024)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    0 < p.1.re ∧ 0 < p.2.2.re ∧
      additiveBPassagePath M p.1 p.2.1 p.2.2 τ ∈ Complex.slitPlane ∧
      additiveBPassagePath M p.1 p.2.1 p.2.2 τ / p.1 ∈ Complex.slitPlane ∧
      Hilbert16.AdditiveA.complexAction p.1 p.2.1
          (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) =
        additiveBActionPath M p.1 p.2.2 τ := by
  have hq : θ < p.1.re := hp.1
  have hqpos : 0 < p.1.re := by linarith [hθ]
  have hroom := additiveBActionPath_room hθ hM hs hε0 hε hp hδ hτ
  have hApos : 0 < (additiveBActionPath M p.1 p.2.2 τ).re := by
    have hinc := hroom.2.2.2.1
    rw [Complex.sub_re] at hinc
    linarith
  have hroom1 := additiveBActionPath_room hθ hM hs hε0 hε hp hδ
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  have hAone : additiveBActionPath M p.1 p.2.2 1 = p.2.2 := by
    norm_num [additiveBActionPath, smoothStep]
  have hQpos : 0 < p.2.2.re := by
    have hinc := hroom1.2.2.2.1
    rw [hAone, Complex.sub_re] at hinc
    linarith
  have hspec := Hilbert16.AdditiveA.inverseAction_spec.2
    (p.1, p.2.1, additiveBActionPath M p.1 p.2.2 τ) hroom.1
  have hnear : ‖additiveBPassagePath M p.1 p.2.1 p.2.2 τ -
      additiveBActionPath M p.1 p.2.2 τ‖ ≤
        16 * ‖p.2.1‖ * ‖additiveBActionPath M p.1 p.2.2 τ‖ := by
    simpa [additiveBPassagePath] using hspec.2.1
  have hnear64 : ‖additiveBPassagePath M p.1 p.2.1 p.2.2 τ -
      additiveBActionPath M p.1 p.2.2 τ‖ ≤
        ‖additiveBActionPath M p.1 p.2.2 τ‖ / 64 := by
    calc
      _ ≤ 16 * ‖p.2.1‖ * ‖additiveBActionPath M p.1 p.2.2 τ‖ := hnear
      _ ≤ 16 * (1 / 1024) * ‖additiveBActionPath M p.1 p.2.2 τ‖ := by
        gcongr
      _ = _ := by ring
  have hws : additiveBPassagePath M p.1 p.2.1 p.2.2 τ ∈ Complex.slitPlane :=
    additiveB_mem_slitPlane_of_close hApos hnear64
  have hcenter := additiveB_inverseCenter_data hroom.1
  have hqnorm : 0 < ‖p.1‖ := lt_of_lt_of_le hqpos (Complex.re_le_norm p.1)
  have hquotclose :
      ‖additiveBPassagePath M p.1 p.2.1 p.2.2 τ / p.1 -
        additiveBActionPath M p.1 p.2.2 τ / p.1‖ ≤
        ‖additiveBActionPath M p.1 p.2.2 τ / p.1‖ / 4 := by
    have hdiv : additiveBPassagePath M p.1 p.2.1 p.2.2 τ / p.1 -
        additiveBActionPath M p.1 p.2.2 τ / p.1 =
        (additiveBPassagePath M p.1 p.2.1 p.2.2 τ -
          additiveBActionPath M p.1 p.2.2 τ) / p.1 := by
      field_simp [ne_of_gt hqnorm]
    have hnormbound :
        ‖additiveBPassagePath M p.1 p.2.1 p.2.2 τ -
            additiveBActionPath M p.1 p.2.2 τ‖ / ‖p.1‖ ≤
          (‖additiveBActionPath M p.1 p.2.2 τ‖ / ‖p.1‖) / 4 := by
      calc
        _ ≤ (‖additiveBActionPath M p.1 p.2.2 τ‖ / 64) / ‖p.1‖ :=
          (div_le_div_iff₀ hqnorm hqnorm).2
            (mul_le_mul_of_nonneg_right hnear64 hqnorm.le)
        _ = (‖additiveBActionPath M p.1 p.2.2 τ‖ / ‖p.1‖) / 64 := by ring
        _ ≤ (‖additiveBActionPath M p.1 p.2.2 τ‖ / ‖p.1‖) / 4 := by
          have hx : 0 ≤ ‖additiveBActionPath M p.1 p.2.2 τ‖ / ‖p.1‖ := by positivity
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 64)
            (by norm_num : (0 : ℝ) < 4)]
          nlinarith [hx]
    calc
      ‖additiveBPassagePath M p.1 p.2.1 p.2.2 τ / p.1 -
          additiveBActionPath M p.1 p.2.2 τ / p.1‖ =
          ‖additiveBPassagePath M p.1 p.2.1 p.2.2 τ -
            additiveBActionPath M p.1 p.2.2 τ‖ / ‖p.1‖ := by
        rw [hdiv, norm_div]
      _ ≤ (‖additiveBActionPath M p.1 p.2.2 τ‖ / ‖p.1‖) / 4 := hnormbound
      _ = ‖additiveBActionPath M p.1 p.2.2 τ / p.1‖ / 4 := by
        rw [Complex.norm_div]
  have hratioSlit : additiveBPassagePath M p.1 p.2.1 p.2.2 τ / p.1 ∈
      Complex.slitPlane :=
    additiveB_slitPlane_of_center_disk hcenter.2.2.1 hcenter.2.2.2.2 hquotclose
  have hact : Hilbert16.AdditiveA.complexAction p.1 p.2.1
      (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) =
        additiveBActionPath M p.1 p.2.2 τ := by
    simpa [Hilbert16.AdditiveA.complexAction, additiveBPassagePath] using hspec.1
  exact ⟨hqpos, hQpos, hws, hratioSlit, hact⟩

private lemma additiveBPassagePath_log_domains {θ s ε M : ℝ} (hθ : 3 ≤ θ)
    (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s) (hε0 : 0 < ε) (hε : ε ≤ 1 / 512)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ passagePathRoom θ s ε) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    0 < p.1.re ∧ 0 < p.2.2.re ∧
      additiveBPassagePath M p.1 p.2.1 p.2.2 τ ∈ Complex.slitPlane ∧
      additiveBPassagePath M p.1 p.2.1 p.2.2 τ / p.1 ∈ Complex.slitPlane ∧
      Hilbert16.AdditiveA.complexAction p.1 p.2.1
          (additiveBPassagePath M p.1 p.2.1 p.2.2 τ) =
        additiveBActionPath M p.1 p.2.2 τ := by
  rcases hp.1 with hupper | hlower
  · exact additiveBPassagePath_log_domains_side hθ hM hs hε0 hε hupper hp.2 hτ
  · exact additiveBPassagePath_log_domains_side hθ hM hs hε0 hε hlower hp.2 hτ

private lemma passageTrajectory_analyticAt_finAppend {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {m n : ℕ}
    {f : V → ComplexSpace m} {g : V → ComplexSpace n} {x : V}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => Fin.append (f y) (g y)) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hf) j
  · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp hg) j

private lemma passageTrajectory_continuousOn_finAppend {V : Type*}
    [TopologicalSpace V] {m n : ℕ} {s : Set V}
    {f : V → ComplexSpace m} {g : V → ComplexSpace n}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun y => Fin.append (f y) (g y)) s := by
  apply continuousOn_pi.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using (continuousOn_pi.mp hf) j
  · simpa only [Fin.append_right] using (continuousOn_pi.mp hg) j

/- Proof sketch (06-additive.tex:155–163). Take `Cs, Cf` from `passage_profile_bounds` and
`c₀ D := min (1/1024) (min (1 / (4 (Cs D + Cf D))) (1 / (512 (Cf D + 1) (D.boundRatio + 1))))`.
Fix the data; `M := passageMargin D`, `U := additiveBPassageDomain S θ s ε r σ ρ` (open: the wide
clock room, a product of balls; `IsOpen.union`). For `p ∈ U` write `π p := (p.1, p.2.2.1, p.2.1)`; then
`π p ∈ passagePathRoom θ s ε` (`‖δ‖ < r ≤ 1/1024`). Apply `exists_analytic_volterra`
(OneRateLayers/Pending/AnalyticVolterra.lean) with parameter space
`ℂ × ℂ × AdditiveBBoundedPoint S`, `y₀ p := p.2.2.2.2.2.2.1` (the input state),
`Ω := ball c (S.stateRadius / 2)`, radius `S.stateRadius / 4`, and
`G p σ u := additiveBPassagePathDeriv M q δ Q σ * passageEquation S q Q y (additiveBPassagePath M q δ Q σ) u`.
* Profiles stay in the boxes of `passage_field_bounds`: `‖X‖ ≤ Cs r ≤ ρ_S / 2`, fast profiles
  `≤ Cf r ≤ ρ_S / 4` (`r ≤ c₀ min 1 ρ_S`); parameters within `ρ ≤ S.parameterRadius / 2`.
* `hGa`: for fixed `σ` the map `(p, u) ↦ G p σ u` is analytic on `U ×ˢ Ω`: the path and its
  derivative are analytic in `π p` (`additiveBPassagePath_regular`), `log` is analytic off the
  negative axis at `q`, `Q` and at the path points (the path stays in the enlarged half-plane of
  its side, within `‖A‖/64` of the action path), `exp`, and `S.field.value` is analytic on its
  domain, which contains the argument (`S.larger_room`).
* `hGc`: joint continuity from the continuity of the path and its derivative.
* `hM`, `hL`: by `passage_field_bounds`, `‖G p σ u‖ ≤ M p σ` and
  `‖G p σ u - G p σ u'‖ ≤ L p σ ‖u - u'‖` with
  `M p σ := 8 bound/ρ_S · F p σ`, `L p σ := 32 bound/(ρ_S r_S) · F p σ`,
  `F p σ := (‖E(σ)‖ + ‖H(σ)‖) ‖w'(σ)‖`.
* `hMi`, `hLi`: `∫ F ≤ Cf (‖e‖ + ‖d‖) ≤ 2 Cf r` (`passage_profile_bounds`), so
  `∫ M ≤ 16 Cf bound r / ρ_S ≤ 16 Cf c₀ bound ≤ S.stateRadius / 4` and
  `∫ L ≤ 64 Cf c₀ boundRatio ≤ 1/2`.
* `hball`: `closedBall (y₀ p) (r_S/4) ⊆ Ω` since `‖y₀ p - c‖ < σ ≤ r_S/8`.
Then `output q Q y := u (q, Q, y) 1`, `trajectory := u`; the Volterra identity
`u p τ = y₀ p + ∫₀^τ G p σ (u p σ)` with continuous integrand gives `HasDerivWithinAt` on
`Icc 0 1` (`intervalIntegral.integral_hasDerivWithinAt_right`), and
`‖u p τ - c‖ ≤ ‖u - y₀‖ + ‖y₀ - c‖ < r_S/4 + r_S/8 < r_S/2`. -/
/-- For amplitudes below a fixed fraction of the profile box (depending only on the room data),
input states within an eighth of the state room and parameters within half of the parameter
room, the residual equation along the endpoint path of margin `passageMargin` has a solution
from the input state that stays in half the state room; its endpoint value is holomorphic on
the passage domain. Source: `06-additive.tex:129–163`. -/
theorem exists_passage_trajectory : ∃ c₀ : AdditiveBRoomData → ℝ,
    (∀ D, 0 < c₀ D ∧ c₀ D ≤ 1 / 1024) ∧
    ∀ (S : AdditiveBSpec) {θ s ε r σ ρ : ℝ}, 3 ≤ θ →
      2 * passageMargin (additiveBRoomData S) + 1 ≤ s → 0 < ε → ε ≤ 1 / 512 → 0 < r →
      r ≤ c₀ (additiveBRoomData S) * min 1 S.profileRadius → 0 < σ → σ ≤ S.stateRadius / 8 →
      0 < ρ → ρ ≤ S.parameterRadius / 2 →
      ∃ (output : ℂ → ℂ → AdditiveBBoundedPoint S → ℂ)
        (trajectory : ℂ × ℂ × AdditiveBBoundedPoint S → ℝ → ℂ),
        AnalyticOnNhd ℂ (fun p : ℂ × ℂ × AdditiveBBoundedPoint S => output p.1 p.2.1 p.2.2)
          (additiveBPassageDomain S θ s ε r σ ρ) ∧
        ∀ p ∈ additiveBPassageDomain S θ s ε r σ ρ,
          trajectory p 0 = p.2.2.2.2.2.2.1 ∧ trajectory p 1 = output p.1 p.2.1 p.2.2 ∧
          ∀ τ ∈ Icc (0 : ℝ) 1,
            ‖trajectory p τ - (S.stateCenter : ℂ)‖ < S.stateRadius / 2 ∧
            HasDerivWithinAt (trajectory p)
              (additiveBPassagePathDeriv (passageMargin (additiveBRoomData S)) p.1 p.2.2.1 p.2.1 τ *
                passageEquation S p.1 p.2.1 p.2.2
                  (additiveBPassagePath (passageMargin (additiveBRoomData S)) p.1 p.2.2.1 p.2.1 τ)
                  (trajectory p τ)) (Icc 0 1) τ := by
  obtain ⟨Cs, Cf, hCfpos, hprofile⟩ := passage_profile_bounds
  let c₀ : AdditiveBRoomData → ℝ := fun D =>
    min (1 / 1024) (min (1 / (4 * (Cs D + Cf D)))
      (1 / (512 * (Cf D + 1) * (|D.boundRatio| + 1))))
  refine ⟨c₀, ?_, ?_⟩
  · intro D
    have hCsCf := hCfpos D
    have hCsPositive : 0 < Cs D := hCsCf.1
    have hCfPositive : 0 < Cf D := hCsCf.2
    have hden1 : 0 < 4 * (Cs D + Cf D) := by positivity
    have hden2 : 0 < 512 * (Cf D + 1) * (|D.boundRatio| + 1) := by positivity
    constructor
    · dsimp [c₀]
      positivity
    · dsimp [c₀]
      exact min_le_left _ _
  · intro S θ s ε r σ ρ hθ hs hε0 hε hr hrsmall hσ hσsmall hρ hρsmall
    let D := additiveBRoomData S
    have hCsCf := hCfpos D
    have hCsPositive : 0 < Cs D := hCsCf.1
    have hCfPositive : 0 < Cf D := hCsCf.2
    have hc₀pos : 0 < c₀ D := (by
      have hden1 : 0 < 4 * (Cs D + Cf D) := by positivity
      have hden2 : 0 < 512 * (Cf D + 1) * (|D.boundRatio| + 1) := by positivity
      dsimp [c₀]
      positivity)
    have hc₀bound : c₀ D ≤ 1 / 1024 := by
      dsimp [c₀]
      exact min_le_left _ _
    have hmargin : 1 ≤ passageMargin D := by
      unfold passageMargin
      have hslow : 0 ≤ ∑ j, |((D.leftPower j : ℚ) : ℝ)| := by positivity
      have hfast : 0 ≤ ∑ j, |((D.rightPower j : ℚ) : ℝ)| := by positivity
      linarith
    have hrbox : r ≤ c₀ D * S.profileRadius := by
      calc
        r ≤ c₀ D * min 1 S.profileRadius := hrsmall
        _ ≤ c₀ D * S.profileRadius :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hc₀pos.le
    have hrgeom : r ≤ 1 / 1024 := by
      calc
        r ≤ c₀ D * min 1 S.profileRadius := hrsmall
        _ ≤ c₀ D := by
          calc
            c₀ D * min 1 S.profileRadius ≤ c₀ D * 1 :=
              mul_le_mul_of_nonneg_left (min_le_left 1 S.profileRadius) hc₀pos.le
            _ = c₀ D := by ring
        _ ≤ 1 / 1024 := hc₀bound
    let U : Set (ℂ × ℂ × AdditiveBBoundedPoint S) :=
      additiveBPassageDomain S θ s ε r σ ρ
    let Ω : Set ℂ := Metric.ball (S.stateCenter : ℂ) (S.stateRadius / 2)
    let y₀ : ℂ × ℂ × AdditiveBBoundedPoint S → ℂ :=
      fun p => p.2.2.2.2.2.2.1
    let margin : ℝ := passageMargin D
    let G : (ℂ × ℂ × AdditiveBBoundedPoint S) → ℝ → ℂ → ℂ := fun p τ z =>
      additiveBPassagePathDeriv margin p.1 p.2.2.1 p.2.1 τ *
        passageEquation S p.1 p.2.1 p.2.2
          (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) z
    let F : (ℂ × ℂ × AdditiveBBoundedPoint S) → ℝ → ℝ := fun p τ =>
      (‖passageLeftProfiles S p.1 p.2.2.1
          (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) p.2.2.2.2.1‖ +
        ‖passageRightProfiles S p.1 p.2.1 p.2.2.1
          (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) p.2.2.2.2.2.1‖) *
        ‖additiveBPassagePathDeriv margin p.1 p.2.2.1 p.2.1 τ‖
    let Mfun : (ℂ × ℂ × AdditiveBBoundedPoint S) → ℝ → ℝ := fun p τ =>
      8 * S.field.bound / S.profileRadius * F p τ
    let Lfun : (ℂ × ℂ × AdditiveBBoundedPoint S) → ℝ → ℝ := fun p τ =>
      32 * S.field.bound / (S.profileRadius * S.stateRadius) * F p τ
    have hreg := additiveBPassagePath_regular hθ hmargin hs hε0 hε
    have hdomainEq := passageDomain_eq_pathRoom S (θ := θ) (s := s) (ε := ε)
      (r := r) (σ := σ) (ρ := ρ) hrgeom
    have hUopen : IsOpen U := by
      dsimp [U]
      rw [hdomainEq]
      exact (hreg.1.preimage passagePathParameter_continuous).inter
        ((additiveBBoundedBox_isOpen S r σ ρ).preimage (by fun_prop))
    have hΩopen : IsOpen Ω := by dsimp [Ω]; exact Metric.isOpen_ball
    have hρpositive : 0 < S.stateRadius / 4 := by
      nlinarith [S.stateRadius_positive]
    have hc₀sum : c₀ D * (Cs D + Cf D) ≤ 1 / 4 := by
      have hc₀B : c₀ D ≤ 1 / (4 * (Cs D + Cf D)) := by
        dsimp [c₀]
        exact (min_le_right _ _).trans (min_le_left _ _)
      have hden : 0 < 4 * (Cs D + Cf D) := by positivity
      have hmul := (le_div_iff₀ hden).mp hc₀B
      nlinarith
    have hc₀Cs : Cs D * c₀ D ≤ 1 / 4 := by
      nlinarith [hc₀sum, hCsCf.1, hCsCf.2]
    have hc₀Cf : Cf D * c₀ D ≤ 1 / 4 := by
      nlinarith [hc₀sum, hCsCf.1, hCsCf.2]
    have hc₀ratio : c₀ D ≤
        1 / (512 * (Cf D + 1) * (D.boundRatio + 1)) := by
      have hc₀C : c₀ D ≤
          1 / (512 * (Cf D + 1) * (|D.boundRatio| + 1)) := by
        dsimp [c₀]
        exact (min_le_right _ _).trans (min_le_right _ _)
      have hratioPos : 0 < D.boundRatio := by
        dsimp [D, additiveBRoomData]
        exact div_pos S.field.bound_positive S.stateRadius_positive
      simpa [abs_of_pos hratioPos] using hc₀C
    have hratioBound : r / S.profileRadius ≤ c₀ D :=
      (div_le_iff₀ S.profileRadius_positive).2 hrbox
    have hboundRatio : S.field.bound = S.stateRadius * D.boundRatio := by
      dsimp [D, additiveBRoomData]
      field_simp [ne_of_gt S.stateRadius_positive]
    have hmassConst : 16 * Cf D * D.boundRatio * c₀ D ≤ 1 / 4 := by
      have hbrpos : 0 < D.boundRatio := by
        dsimp [D, additiveBRoomData]
        exact div_pos S.field.bound_positive S.stateRadius_positive
      have hprod : c₀ D * (Cf D + 1) * (D.boundRatio + 1) ≤ 1 / 512 := by
        have hden : 0 < 512 * (Cf D + 1) * (D.boundRatio + 1) := by positivity
        have h := (le_div_iff₀ hden).mp hc₀ratio
        nlinarith
      have hcfbr : Cf D * D.boundRatio ≤ (Cf D + 1) * (D.boundRatio + 1) := by
        have hcfle : Cf D ≤ Cf D + 1 := by linarith [hCsCf.2]
        have hbrle : D.boundRatio ≤ D.boundRatio + 1 := by linarith
        calc
          Cf D * D.boundRatio ≤ (Cf D + 1) * D.boundRatio :=
            mul_le_mul_of_nonneg_right hcfle hbrpos.le
          _ ≤ (Cf D + 1) * (D.boundRatio + 1) :=
            mul_le_mul_of_nonneg_left hbrle (by positivity)
      have hcfbrc₀ := mul_le_mul_of_nonneg_left hcfbr hc₀pos.le
      have hcfbrc₀' : c₀ D * Cf D * D.boundRatio ≤ 1 / 512 := by
        calc
          c₀ D * Cf D * D.boundRatio ≤ c₀ D * ((Cf D + 1) * (D.boundRatio + 1)) := by
            simpa [mul_assoc] using hcfbrc₀
          _ ≤ 1 / 512 := by simpa [mul_assoc] using hprod
      calc
        16 * Cf D * D.boundRatio * c₀ D = 16 * (c₀ D * Cf D * D.boundRatio) := by ring
        _ ≤ 16 * (1 / 512) :=
          mul_le_mul_of_nonneg_left hcfbrc₀' (by norm_num)
        _ ≤ 1 / 4 := by norm_num
    have hlipConst : 64 * Cf D * D.boundRatio * c₀ D ≤ 1 / 2 := by
      have hbrpos : 0 < D.boundRatio := by
        dsimp [D, additiveBRoomData]
        exact div_pos S.field.bound_positive S.stateRadius_positive
      have hprod : c₀ D * (Cf D + 1) * (D.boundRatio + 1) ≤ 1 / 512 := by
        have hden : 0 < 512 * (Cf D + 1) * (D.boundRatio + 1) := by positivity
        have h := (le_div_iff₀ hden).mp hc₀ratio
        nlinarith
      have hcfbr : Cf D * D.boundRatio ≤ (Cf D + 1) * (D.boundRatio + 1) := by
        have hcfle : Cf D ≤ Cf D + 1 := by linarith [hCsCf.2]
        have hbrle : D.boundRatio ≤ D.boundRatio + 1 := by linarith
        calc
          Cf D * D.boundRatio ≤ (Cf D + 1) * D.boundRatio :=
            mul_le_mul_of_nonneg_right hcfle hbrpos.le
          _ ≤ (Cf D + 1) * (D.boundRatio + 1) :=
            mul_le_mul_of_nonneg_left hbrle (by positivity)
      have hcfbrc₀ := mul_le_mul_of_nonneg_left hcfbr hc₀pos.le
      have hcfbrc₀' : c₀ D * Cf D * D.boundRatio ≤ 1 / 512 := by
        calc
          c₀ D * Cf D * D.boundRatio ≤ c₀ D * ((Cf D + 1) * (D.boundRatio + 1)) := by
            simpa [mul_assoc] using hcfbrc₀
          _ ≤ 1 / 512 := by simpa [mul_assoc] using hprod
      calc
        64 * Cf D * D.boundRatio * c₀ D = 64 * (c₀ D * Cf D * D.boundRatio) := by ring
        _ ≤ 64 * (1 / 512) :=
          mul_le_mul_of_nonneg_left hcfbrc₀' (by norm_num)
        _ ≤ 1 / 2 := by norm_num
    have hDomainFacts {p : ℂ × ℂ × AdditiveBBoundedPoint S} (hp : p ∈ U) :
        passagePathParameter p ∈ passagePathRoom θ s ε ∧
          p.2.2 ∈ additiveBBoundedBox S r σ ρ := by
      change p ∈ additiveBPassageDomain S θ s ε r σ ρ at hp
      have heq : (p ∈ additiveBPassageDomain S θ s ε r σ ρ) =
          (passagePathParameter p ∈ passagePathRoom θ s ε ∧
            p.2.2 ∈ additiveBBoundedBox S r σ ρ) :=
        congrArg (fun W : Set (ℂ × ℂ × AdditiveBBoundedPoint S) => p ∈ W) hdomainEq
      exact heq.mp hp
    have hPathMem {p : ℂ × ℂ × AdditiveBBoundedPoint S} (hp : p ∈ U) :
        passagePathParameter p ∈ passagePathRoom θ s ε := (hDomainFacts hp).1
    have hBoxMem {p : ℂ × ℂ × AdditiveBBoundedPoint S} (hp : p ∈ U) :
        p.2.2 ∈ additiveBBoundedBox S r σ ρ := (hDomainFacts hp).2
    have hBoxCoordinates {p : ℂ × ℂ × AdditiveBBoundedPoint S} (hp : p ∈ U) :
        ‖p.2.2.1‖ < r ∧ ‖p.2.2.2.1‖ < r ∧ ‖p.2.2.2.2.1‖ < r ∧
        ‖p.2.2.2.2.2.1‖ < r ∧
        ‖p.2.2.2.2.2.2.1 - (S.stateCenter : ℂ)‖ < σ ∧
        ‖p.2.2.2.2.2.2.2 - complexify S.parameterCenter‖ < ρ := by
      have hb := hBoxMem hp
      simpa [additiveBBoundedBox] using hb
    have hy₀ : AnalyticOnNhd ℂ y₀ U := by
      intro p hp
      dsimp [y₀]
      have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ × AdditiveBBoundedPoint S => q.2) p :=
        analyticAt_snd
      have h2 : AnalyticAt ℂ (fun q => q.2.2) p := analyticAt_snd.comp h1
      have h3 : AnalyticAt ℂ (fun q => q.2.2.2) p := analyticAt_snd.comp h2
      have h4 : AnalyticAt ℂ (fun q => q.2.2.2.2) p := analyticAt_snd.comp h3
      have h5 : AnalyticAt ℂ (fun q => q.2.2.2.2.2) p := analyticAt_snd.comp h4
      have h6 : AnalyticAt ℂ (fun q => q.2.2.2.2.2.2) p := analyticAt_snd.comp h5
      exact analyticAt_fst.comp h6
    have hball : ∀ p ∈ U, Metric.closedBall (y₀ p) (S.stateRadius / 4) ⊆ Ω := by
      intro p hp z hz
      have hb := hBoxCoordinates hp
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      rw [Metric.mem_ball, dist_eq_norm]
      have hstate : ‖y₀ p - (S.stateCenter : ℂ)‖ < σ := by
        simpa [y₀] using hb.2.2.2.2.1
      calc
        ‖z - (S.stateCenter : ℂ)‖ ≤ ‖z - y₀ p‖ + ‖y₀ p - (S.stateCenter : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub z (y₀ p) (S.stateCenter : ℂ)
        _ ≤ S.stateRadius / 4 + ‖y₀ p - (S.stateCenter : ℂ)‖ := add_le_add hz le_rfl
        _ < S.stateRadius / 4 + σ := add_lt_add_right hstate _
        _ ≤ S.stateRadius / 4 + S.stateRadius / 8 := by gcongr
        _ < S.stateRadius / 2 := by linarith [S.stateRadius_positive]
    have hProfileAt {p : ℂ × ℂ × AdditiveBBoundedPoint S} (hp : p ∈ U) :
        (∀ τ ∈ Icc (0 : ℝ) 1,
          ‖passageSlowProfiles S p.1 p.2.1
              (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) p.2.2.2.1‖ ≤
            Cs D * ‖p.2.2.2.1‖ ∧
          ‖passageLeftProfiles S p.1 p.2.2.1
              (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) p.2.2.2.2.1‖ ≤
            Cf D * ‖p.2.2.2.2.1‖ ∧
          ‖passageRightProfiles S p.1 p.2.1 p.2.2.1
              (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) p.2.2.2.2.2.1‖ ≤
            Cf D * ‖p.2.2.2.2.2.1‖) ∧
        IntervalIntegrable (fun τ : ℝ => F p τ) MeasureTheory.volume 0 1 ∧
        ∫ τ in (0 : ℝ)..1, F p τ ≤
          Cf D * (‖p.2.2.2.2.1‖ + ‖p.2.2.2.2.2.1‖) := by
      have hpR := hPathMem hp
      simpa [F, margin, D, passagePathParameter] using
        hprofile S hθ hs hε0 hε (passagePathParameter p) hpR p.2.2
    have hsmallProfiles {p : ℂ × ℂ × AdditiveBBoundedPoint S} (hp : p ∈ U)
        {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
        ‖passageSlowProfiles S p.1 p.2.1
            (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) p.2.2.2.1‖ ≤
          S.profileRadius / 2 ∧
        ‖passageLeftProfiles S p.1 p.2.2.1
            (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) p.2.2.2.2.1‖ ≤
          S.profileRadius / 4 ∧
        ‖passageRightProfiles S p.1 p.2.1 p.2.2.1
            (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) p.2.2.2.2.2.1‖ ≤
          S.profileRadius / 4 := by
      have hb := hBoxCoordinates hp
      have hprof := hProfileAt hp
      have hCsR : Cs D * r ≤ S.profileRadius / 4 := by
        calc
          Cs D * r ≤ Cs D * (c₀ D * S.profileRadius) :=
            mul_le_mul_of_nonneg_left hrbox hCsCf.1.le
          _ = (Cs D * c₀ D) * S.profileRadius := by ring
          _ ≤ (1 / 4) * S.profileRadius :=
            mul_le_mul_of_nonneg_right hc₀Cs S.profileRadius_positive.le
          _ = S.profileRadius / 4 := by ring
      have hCfR : Cf D * r ≤ S.profileRadius / 4 := by
        calc
          Cf D * r ≤ Cf D * (c₀ D * S.profileRadius) :=
            mul_le_mul_of_nonneg_left hrbox hCsCf.2.le
          _ = (Cf D * c₀ D) * S.profileRadius := by ring
          _ ≤ (1 / 4) * S.profileRadius :=
            mul_le_mul_of_nonneg_right hc₀Cf S.profileRadius_positive.le
          _ = S.profileRadius / 4 := by ring
      refine ⟨?_, ?_, ?_⟩
      · calc
          _ ≤ Cs D * ‖p.2.2.2.1‖ := (hprof.1 τ hτ).1
          _ ≤ Cs D * r := mul_le_mul_of_nonneg_left hb.2.1.le hCsCf.1.le
          _ ≤ S.profileRadius / 4 := hCsR
          _ ≤ S.profileRadius / 2 := by nlinarith [S.profileRadius_positive]
      · calc
          _ ≤ Cf D * ‖p.2.2.2.2.1‖ := (hprof.1 τ hτ).2.1
          _ ≤ Cf D * r := mul_le_mul_of_nonneg_left hb.2.2.1.le hCsCf.2.le
          _ ≤ S.profileRadius / 4 := hCfR
      · calc
          _ ≤ Cf D * ‖p.2.2.2.2.2.1‖ := (hprof.1 τ hτ).2.2
          _ ≤ Cf D * r := mul_le_mul_of_nonneg_left hb.2.2.2.1.le hCsCf.2.le
          _ ≤ S.profileRadius / 4 := hCfR
    have hparameterHalf {p : ℂ × ℂ × AdditiveBBoundedPoint S} (hp : p ∈ U) :
        ‖p.2.2.2.2.2.2.2 - complexify S.parameterCenter‖ ≤ S.parameterRadius / 2 := by
      have hb := hBoxCoordinates hp
      exact (hb.2.2.2.2.2.trans_le hρsmall).le
    have hparameterLt {p : ℂ × ℂ × AdditiveBBoundedPoint S} (hp : p ∈ U) :
        ‖p.2.2.2.2.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius := by
      calc
        ‖p.2.2.2.2.2.2.2 - complexify S.parameterCenter‖ ≤ S.parameterRadius / 2 :=
          hparameterHalf hp
        _ < S.parameterRadius := half_lt_self S.parameterRadius_positive
    have hfieldRoom {p : ℂ × ℂ × AdditiveBBoundedPoint S} (hp : p ∈ U)
        {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ Ω) :
        passageArguments S p.1 p.2.1 p.2.2
          (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) z ∈ S.field.domain := by
      have hprof := hsmallProfiles hp hτ
      have hb := hBoxCoordinates hp
      have hη := hparameterLt hp
      have hz' : ‖z - (S.stateCenter : ℂ)‖ < S.stateRadius := by
        have hballz : ‖z - (S.stateCenter : ℂ)‖ < S.stateRadius / 2 := by
          simpa [Ω, Metric.mem_ball, dist_eq_norm] using hz
        linarith [S.stateRadius_positive]
      have hX : ‖passageSlowProfiles S p.1 p.2.1
          (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) p.2.2.2.1‖ < S.profileRadius :=
        lt_of_le_of_lt hprof.1 (half_lt_self S.profileRadius_positive)
      have hE : ‖passageLeftProfiles S p.1 p.2.2.1
          (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) p.2.2.2.2.1‖ < S.profileRadius :=
        lt_of_le_of_lt hprof.2.1 (by linarith [S.profileRadius_positive])
      have hH : ‖passageRightProfiles S p.1 p.2.1 p.2.2.1
          (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) p.2.2.2.2.2.1‖ <
            S.profileRadius :=
        lt_of_le_of_lt hprof.2.2 (by linarith [S.profileRadius_positive])
      exact S.larger_room _ _ _ z _ hX hE hH hz' hη
    have hMbound : ∀ p ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z ∈ Ω,
        ‖G p τ z‖ ≤ Mfun p τ := by
      intro p hp τ hτ z hz
      have hprof := hsmallProfiles hp hτ
      have hη := hparameterHalf hp
      have hz' : ‖z - (S.stateCenter : ℂ)‖ < S.stateRadius := by
        have hballz : ‖z - (S.stateCenter : ℂ)‖ < S.stateRadius / 2 := by
          simpa [Ω, Metric.mem_ball, dist_eq_norm] using hz
        linarith [S.stateRadius_positive]
      have hfield := passage_field_bounds S hprof.1 hprof.2.1 hprof.2.2 hη
      have heqbound :
          ‖passageEquation S p.1 p.2.1 p.2.2
            (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) z‖ ≤
          8 * S.field.bound / S.profileRadius *
            (‖passageLeftProfiles S p.1 p.2.2.1
                (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) p.2.2.2.2.1‖ +
              ‖passageRightProfiles S p.1 p.2.1 p.2.2.1
                (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) p.2.2.2.2.2.1‖) := by
        simpa [passageEquation, passageArguments] using hfield.1 z hz'
      calc
        ‖G p τ z‖ =
            ‖additiveBPassagePathDeriv margin p.1 p.2.2.1 p.2.1 τ‖ *
              ‖passageEquation S p.1 p.2.1 p.2.2
                (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) z‖ := by
          simp [G, norm_mul]
        _ ≤ ‖additiveBPassagePathDeriv margin p.1 p.2.2.1 p.2.1 τ‖ *
              (8 * S.field.bound / S.profileRadius *
                (‖passageLeftProfiles S p.1 p.2.2.1
                    (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) p.2.2.2.2.1‖ +
                  ‖passageRightProfiles S p.1 p.2.1 p.2.2.1
                    (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) p.2.2.2.2.2.1‖)) :=
          mul_le_mul_of_nonneg_left heqbound (norm_nonneg _)
        _ = Mfun p τ := by dsimp [Mfun, F]; ring
    have hLbound : ∀ p ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z ∈ Ω, ∀ z' ∈ Ω,
        ‖G p τ z - G p τ z'‖ ≤ Lfun p τ * ‖z - z'‖ := by
      intro p hp τ hτ z hz z' hz'
      have hprof := hsmallProfiles hp hτ
      have hη := hparameterHalf hp
      have hzle : ‖z - (S.stateCenter : ℂ)‖ ≤ S.stateRadius / 2 := by
        have hzball : ‖z - (S.stateCenter : ℂ)‖ < S.stateRadius / 2 := by
          simpa [Ω, Metric.mem_ball, dist_eq_norm] using hz
        exact hzball.le
      have hz'le : ‖z' - (S.stateCenter : ℂ)‖ ≤ S.stateRadius / 2 := by
        have hz'ball : ‖z' - (S.stateCenter : ℂ)‖ < S.stateRadius / 2 := by
          simpa [Ω, Metric.mem_ball, dist_eq_norm] using hz'
        exact hz'ball.le
      have hfield := passage_field_bounds S hprof.1 hprof.2.1 hprof.2.2 hη
      have heqLip :
          ‖passageEquation S p.1 p.2.1 p.2.2
              (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) z -
            passageEquation S p.1 p.2.1 p.2.2
              (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) z'‖ ≤
          32 * S.field.bound / (S.profileRadius * S.stateRadius) *
            (‖passageLeftProfiles S p.1 p.2.2.1
                (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) p.2.2.2.2.1‖ +
              ‖passageRightProfiles S p.1 p.2.1 p.2.2.1
                (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) p.2.2.2.2.2.1‖) *
            ‖z - z'‖ := by
        simpa [passageEquation, passageArguments] using
          hfield.2 z z' hzle hz'le
      calc
        ‖G p τ z - G p τ z'‖ =
            ‖additiveBPassagePathDeriv margin p.1 p.2.2.1 p.2.1 τ‖ *
              ‖passageEquation S p.1 p.2.1 p.2.2
                  (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) z -
                passageEquation S p.1 p.2.1 p.2.2
                  (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) z'‖ := by
          simp [G, ← mul_sub, norm_mul]
        _ ≤ ‖additiveBPassagePathDeriv margin p.1 p.2.2.1 p.2.1 τ‖ *
              (32 * S.field.bound / (S.profileRadius * S.stateRadius) *
                (‖passageLeftProfiles S p.1 p.2.2.1
                    (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) p.2.2.2.2.1‖ +
                  ‖passageRightProfiles S p.1 p.2.1 p.2.2.1
                    (additiveBPassagePath margin p.1 p.2.2.1 p.2.1 τ) p.2.2.2.2.2.1‖) *
                ‖z - z'‖) := mul_le_mul_of_nonneg_left heqLip (norm_nonneg _)
        _ = Lfun p τ * ‖z - z'‖ := by dsimp [Lfun, F]; ring
    have hMmass : ∀ p ∈ U, IntervalIntegrable (Mfun p) MeasureTheory.volume 0 1 ∧
        ∫ τ in (0 : ℝ)..1, Mfun p τ ≤ S.stateRadius / 4 := by
      intro p hp
      have hprof := hProfileAt hp
      have hb := hBoxCoordinates hp
      have hFint : IntervalIntegrable (F p) MeasureTheory.volume 0 1 := hprof.2.1
      have hFmass : ∫ τ in (0 : ℝ)..1, F p τ ≤ 2 * Cf D * r := by
        calc
          ∫ τ in (0 : ℝ)..1, F p τ ≤
              Cf D * (‖p.2.2.2.2.1‖ + ‖p.2.2.2.2.2.1‖) := hprof.2.2
          _ ≤ Cf D * (r + r) :=
            mul_le_mul_of_nonneg_left
              (add_le_add hb.2.2.1.le hb.2.2.2.1.le) hCsCf.2.le
          _ = 2 * Cf D * r := by ring
      have hMcoef : 0 ≤ 8 * S.field.bound / S.profileRadius :=
        div_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le)
          S.profileRadius_positive.le
      refine ⟨?_, ?_⟩
      · simpa [Mfun] using hFint.const_mul (8 * S.field.bound / S.profileRadius)
      · have hmassEq : (∫ τ in (0 : ℝ)..1, Mfun p τ) =
            (8 * S.field.bound / S.profileRadius) *
              (∫ τ in (0 : ℝ)..1, F p τ) := by
          simp only [Mfun]
          rw [intervalIntegral.integral_const_mul]
        rw [hmassEq]
        calc
          (8 * S.field.bound / S.profileRadius) *
              (∫ τ in (0 : ℝ)..1, F p τ) ≤
              (8 * S.field.bound / S.profileRadius) * (2 * Cf D * r) :=
            mul_le_mul_of_nonneg_left hFmass hMcoef
          _ = 16 * Cf D * S.field.bound * (r / S.profileRadius) := by ring
          _ = S.stateRadius *
                (16 * Cf D * D.boundRatio * (r / S.profileRadius)) := by
            rw [hboundRatio]
            ring
          _ ≤ S.stateRadius * (16 * Cf D * D.boundRatio * c₀ D) := by
            apply mul_le_mul_of_nonneg_left
            · have hbrpos : 0 < D.boundRatio := by
                dsimp [D, additiveBRoomData]
                exact div_pos S.field.bound_positive S.stateRadius_positive
              have hcoef : 0 ≤ 16 * Cf D * D.boundRatio := by positivity
              simpa [mul_assoc] using
                mul_le_mul_of_nonneg_left hratioBound hcoef
            · exact S.stateRadius_positive.le
          _ ≤ S.stateRadius * (1 / 4) :=
            mul_le_mul_of_nonneg_left hmassConst S.stateRadius_positive.le
          _ = S.stateRadius / 4 := by ring
    have hLmass : ∀ p ∈ U, IntervalIntegrable (Lfun p) MeasureTheory.volume 0 1 ∧
        ∫ τ in (0 : ℝ)..1, Lfun p τ ≤ 1 / 2 := by
      intro p hp
      have hprof := hProfileAt hp
      have hb := hBoxCoordinates hp
      have hFint : IntervalIntegrable (F p) MeasureTheory.volume 0 1 := hprof.2.1
      have hFmass : ∫ τ in (0 : ℝ)..1, F p τ ≤ 2 * Cf D * r := by
        calc
          ∫ τ in (0 : ℝ)..1, F p τ ≤
              Cf D * (‖p.2.2.2.2.1‖ + ‖p.2.2.2.2.2.1‖) := hprof.2.2
          _ ≤ Cf D * (r + r) :=
            mul_le_mul_of_nonneg_left
              (add_le_add hb.2.2.1.le hb.2.2.2.1.le) hCsCf.2.le
          _ = 2 * Cf D * r := by ring
      have hLcoef : 0 ≤ 32 * S.field.bound / (S.profileRadius * S.stateRadius) :=
        div_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le)
          (mul_nonneg S.profileRadius_positive.le S.stateRadius_positive.le)
      refine ⟨?_, ?_⟩
      · simpa [Lfun] using hFint.const_mul
          (32 * S.field.bound / (S.profileRadius * S.stateRadius))
      · have hmassEq : (∫ τ in (0 : ℝ)..1, Lfun p τ) =
            (32 * S.field.bound / (S.profileRadius * S.stateRadius)) *
              (∫ τ in (0 : ℝ)..1, F p τ) := by
          simp only [Lfun]
          rw [intervalIntegral.integral_const_mul]
        rw [hmassEq]
        calc
          (32 * S.field.bound / (S.profileRadius * S.stateRadius)) *
              (∫ τ in (0 : ℝ)..1, F p τ) ≤
              (32 * S.field.bound / (S.profileRadius * S.stateRadius)) *
                (2 * Cf D * r) := mul_le_mul_of_nonneg_left hFmass hLcoef
          _ = 64 * Cf D * D.boundRatio * (r / S.profileRadius) := by
            rw [hboundRatio]
            field_simp [ne_of_gt S.profileRadius_positive,
              ne_of_gt S.stateRadius_positive]
            ring
          _ ≤ 64 * Cf D * D.boundRatio * c₀ D := by
            have hbrpos : 0 < D.boundRatio := by
              dsimp [D, additiveBRoomData]
              exact div_pos S.field.bound_positive S.stateRadius_positive
            have hcoef : 0 ≤ 64 * Cf D * D.boundRatio := by positivity
            simpa [mul_assoc] using mul_le_mul_of_nonneg_left hratioBound hcoef
          _ ≤ 1 / 2 := hlipConst
    have hGa : ∀ τ ∈ Icc (0 : ℝ) 1,
        AnalyticOnNhd ℂ
          (fun x : (ℂ × ℂ × AdditiveBBoundedPoint S) × ℂ => G x.1 τ x.2)
          (U ×ˢ Ω) := by
      intro τ hτ x hx
      rcases hx with ⟨hp, hz⟩
      let qf : ((ℂ × ℂ × AdditiveBBoundedPoint S) × ℂ) → ℂ := fun v => v.1.1
      let Qf : ((ℂ × ℂ × AdditiveBBoundedPoint S) × ℂ) → ℂ := fun v => v.1.2.1
      let δf : ((ℂ × ℂ × AdditiveBBoundedPoint S) × ℂ) → ℂ := fun v => v.1.2.2.1
      let yf : ((ℂ × ℂ × AdditiveBBoundedPoint S) × ℂ) → AdditiveBBoundedPoint S :=
        fun v => v.1.2.2
      let χf : ((ℂ × ℂ × AdditiveBBoundedPoint S) × ℂ) → ComplexSpace S.slow.count :=
        fun v => (yf v).2.1
      let ef : ((ℂ × ℂ × AdditiveBBoundedPoint S) × ℂ) → ComplexSpace S.left.count :=
        fun v => (yf v).2.2.1
      let df : ((ℂ × ℂ × AdditiveBBoundedPoint S) × ℂ) → ComplexSpace S.right.count :=
        fun v => (yf v).2.2.2.1
      let ηf : ((ℂ × ℂ × AdditiveBBoundedPoint S) × ℂ) → ComplexSpace S.ordinaryDimension :=
        fun v => (yf v).2.2.2.2.2
      let wf : ((ℂ × ℂ × AdditiveBBoundedPoint S) × ℂ) → ℂ := fun v =>
        additiveBPassagePath margin (qf v) (δf v) (Qf v) τ
      let wpf : ((ℂ × ℂ × AdditiveBBoundedPoint S) × ℂ) → ℂ := fun v =>
        additiveBPassagePathDeriv margin (qf v) (δf v) (Qf v) τ
      have hπ : AnalyticAt ℂ
          (fun v : (ℂ × ℂ × AdditiveBBoundedPoint S) × ℂ =>
            passagePathParameter v.1) x := by
        simpa [Function.comp_def] using
          (passagePathParameter_analyticAt x.1).comp analyticAt_fst
      have hpathMem' : passagePathParameter x.1 ∈ passagePathRoom θ s ε := hPathMem hp
      have hpathAt := (hreg.2.1 τ hτ).1 (passagePathParameter x.1) hpathMem'
      have hwf : AnalyticAt ℂ wf x := by
        simpa [passagePathParameter, wf, qf, δf, Qf, margin, D,
          Function.comp_def] using
            (AnalyticAt.comp
              (g := fun z : ℂ × ℂ × ℂ =>
                additiveBPassagePath (passageMargin D) z.1 z.2.1 z.2.2 τ)
              (f := fun v : (ℂ × ℂ × AdditiveBBoundedPoint S) × ℂ =>
                passagePathParameter v.1) hpathAt hπ)
      have hwpf : AnalyticAt ℂ wpf x := by
        have hderivAt := (hreg.2.1 τ hτ).2 (passagePathParameter x.1) hpathMem'
        simpa [passagePathParameter, wpf, qf, δf, Qf, margin, D,
          Function.comp_def] using
            (AnalyticAt.comp
              (g := fun z : ℂ × ℂ × ℂ =>
                additiveBPassagePathDeriv (passageMargin D) z.1 z.2.1 z.2.2 τ)
              (f := fun v : (ℂ × ℂ × AdditiveBBoundedPoint S) × ℂ =>
                passagePathParameter v.1) hderivAt hπ)
      have hq : AnalyticAt ℂ qf x := by
        simpa [qf, passagePathParameter, Function.comp_def] using
          analyticAt_fst.comp hπ
      have hπSecond : AnalyticAt ℂ (fun v => (passagePathParameter v.1).2) x :=
        analyticAt_snd.comp hπ
      have hδ : AnalyticAt ℂ δf x := by
        simpa [δf, passagePathParameter, Function.comp_def] using
          analyticAt_fst.comp hπSecond
      have hQ : AnalyticAt ℂ Qf x := by
        simpa [Qf, passagePathParameter, Function.comp_def] using
          analyticAt_snd.comp hπSecond
      have hpAt : AnalyticAt ℂ (fun v => v.1) x := analyticAt_fst
      have hpSecond : AnalyticAt ℂ (fun v => v.1.2) x := analyticAt_snd.comp hpAt
      have hy : AnalyticAt ℂ yf x := by
        simpa [yf, Function.comp_def] using analyticAt_snd.comp hpSecond
      have hy2 : AnalyticAt ℂ (fun v => (yf v).2) x := analyticAt_snd.comp hy
      have hχ : AnalyticAt ℂ χf x := by
        simpa [χf, yf, Function.comp_def] using analyticAt_fst.comp hy2
      have hy3 : AnalyticAt ℂ (fun v => (yf v).2.2) x := analyticAt_snd.comp hy2
      have he : AnalyticAt ℂ ef x := by
        simpa [ef, yf, Function.comp_def] using analyticAt_fst.comp hy3
      have hy4 : AnalyticAt ℂ (fun v => (yf v).2.2.2) x := analyticAt_snd.comp hy3
      have hd : AnalyticAt ℂ df x := by
        simpa [df, yf, Function.comp_def] using analyticAt_fst.comp hy4
      have hy5 : AnalyticAt ℂ (fun v => (yf v).2.2.2.2) x := analyticAt_snd.comp hy4
      have hη : AnalyticAt ℂ ηf x := by
        simpa [ηf, yf, Function.comp_def] using analyticAt_snd.comp hy5
      have hgeom := additiveBPassagePath_log_domains hθ hmargin hs hε0 hε hpathMem' hτ
      have hqRe : 0 < (qf x).re := by
        simpa [qf, passagePathParameter] using hgeom.1
      have hQRe : 0 < (Qf x).re := by
        simpa [Qf, passagePathParameter] using hgeom.2.1
      have hwSlitAt : wf x ∈ Complex.slitPlane := by
        simpa [wf, qf, Qf, δf, passagePathParameter, margin, D] using hgeom.2.2.1
      have hratioSlitAt : wf x / qf x ∈ Complex.slitPlane := by
        simpa [wf, qf, Qf, δf, passagePathParameter, margin, D] using hgeom.2.2.2.1
      have hqne : qf x ≠ 0 := by
        intro hzero
        have hRe : (qf x).re = 0 := by simpa using congrArg Complex.re hzero
        linarith [hqRe]
      have hlogq : AnalyticAt ℂ (fun v => Complex.log (qf v)) x :=
        passageTrajectory_analyticAt_clog_comp hq
          (Complex.mem_slitPlane_iff.mpr (Or.inl hqRe))
      have hlogQ : AnalyticAt ℂ (fun v => Complex.log (Qf v)) x :=
        passageTrajectory_analyticAt_clog_comp hQ
          (Complex.mem_slitPlane_iff.mpr (Or.inl hQRe))
      have hlogw : AnalyticAt ℂ (fun v => Complex.log (wf v)) x :=
        passageTrajectory_analyticAt_clog_comp hwf hwSlitAt
      have hratio : AnalyticAt ℂ (fun v => wf v / qf v) x := hwf.div hq hqne
      have hlogratio : AnalyticAt ℂ (fun v => Complex.log (wf v / qf v)) x :=
        passageTrajectory_analyticAt_clog_comp hratio hratioSlitAt
      have haction : AnalyticAt ℂ
          (fun v => Hilbert16.AdditiveA.complexAction (qf v) (δf v) (wf v)) x := by
        change AnalyticAt ℂ
          (fun v => wf v + δf v * qf v * Complex.log (wf v / qf v)) x
        exact hwf.add ((hδ.mul hq).mul hlogratio)
      have hslow : AnalyticAt ℂ
          (fun v => passageSlowProfiles S (qf v) (Qf v) (wf v) (χf v)) x := by
        apply analyticAt_pi_iff.mpr
        intro j
        have hχj := (analyticAt_pi_iff.mp hχ) j
        by_cases hneg : S.slow.exponent j < 0
        · have hterm : AnalyticAt ℂ (fun v => Complex.exp
              (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log (wf v) - Complex.log (qf v)))) x := by
            simpa [Function.comp_def] using
              (analyticAt_const.mul (hlogw.sub hlogq)).cexp
          apply AnalyticAt.congr (hχj.mul hterm)
          apply Filter.EventuallyEq.of_eq
          funext v
          simp [passageSlowProfiles, hneg, χf]
        · have hterm : AnalyticAt ℂ (fun v => Complex.exp
              (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log (wf v) - Complex.log (Qf v)))) x := by
            simpa [Function.comp_def] using
              (analyticAt_const.mul (hlogw.sub hlogQ)).cexp
          apply AnalyticAt.congr (hχj.mul hterm)
          apply Filter.EventuallyEq.of_eq
          funext v
          simp [passageSlowProfiles, hneg, χf]
      have hleft : AnalyticAt ℂ
          (fun v => passageLeftProfiles S (qf v) (δf v) (wf v) (ef v)) x := by
        apply analyticAt_pi_iff.mpr
        intro j
        have hej := (analyticAt_pi_iff.mp he) j
        have hfast : AnalyticAt ℂ (fun v =>
            -(S.left.weight j : ℂ) *
              (Hilbert16.AdditiveA.complexAction (qf v) (δf v) (wf v) - qf v)) x :=
          analyticAt_const.mul (haction.sub hq)
        have hterm1 : AnalyticAt ℂ (fun v => Complex.exp
            (((S.leftPower j : ℚ) : ℂ) * (Complex.log (wf v) - Complex.log (qf v)))) x := by
          simpa [Function.comp_def] using
            (analyticAt_const.mul (hlogw.sub hlogq)).cexp
        have hterm2 : AnalyticAt ℂ (fun v => Complex.exp
            (-(S.left.weight j : ℂ) *
              (Hilbert16.AdditiveA.complexAction (qf v) (δf v) (wf v) - qf v))) x := by
          simpa [Function.comp_def] using hfast.cexp
        apply AnalyticAt.congr ((hej.mul hterm1).mul hterm2)
        apply Filter.EventuallyEq.of_eq
        funext v
        simp [passageLeftProfiles, ef, qf, δf, Qf, yf, wf]
      have hright : AnalyticAt ℂ
          (fun v => passageRightProfiles S (qf v) (Qf v) (δf v) (wf v) (df v)) x := by
        apply analyticAt_pi_iff.mpr
        intro j
        have hdj := (analyticAt_pi_iff.mp hd) j
        have hfast : AnalyticAt ℂ (fun v =>
            -(S.right.weight j : ℂ) *
              (Qf v - Hilbert16.AdditiveA.complexAction (qf v) (δf v) (wf v))) x :=
          analyticAt_const.mul (hQ.sub haction)
        have hterm1 : AnalyticAt ℂ (fun v => Complex.exp
            (((S.rightPower j : ℚ) : ℂ) * (Complex.log (wf v) - Complex.log (Qf v)))) x := by
          simpa [Function.comp_def] using
            (analyticAt_const.mul (hlogw.sub hlogQ)).cexp
        have hterm2 : AnalyticAt ℂ (fun v => Complex.exp
            (-(S.right.weight j : ℂ) *
              (Qf v - Hilbert16.AdditiveA.complexAction (qf v) (δf v) (wf v)))) x := by
          simpa [Function.comp_def] using hfast.cexp
        apply AnalyticAt.congr ((hdj.mul hterm1).mul hterm2)
        apply Filter.EventuallyEq.of_eq
        funext v
        simp [passageRightProfiles, df, qf, Qf, δf, yf, wf]
      have hstateSlot : AnalyticAt ℂ (fun v => fun _ : Fin 1 => v.2) x := by
        apply analyticAt_pi_iff.mpr
        intro i
        fin_cases i
        exact analyticAt_snd
      have hargs0 := passageTrajectory_analyticAt_finAppend hslow hleft
      have hargs1 := passageTrajectory_analyticAt_finAppend hargs0 hright
      have hargs2 := passageTrajectory_analyticAt_finAppend hargs1 hstateSlot
      have hargs := passageTrajectory_analyticAt_finAppend hargs2 hη
      have hargAna : AnalyticAt ℂ (fun v =>
          passageArguments S (qf v) (Qf v) (yf v) (wf v) (v.2)) x := by
        simpa [passageArguments, qf, Qf, yf, wf, χf, ef, df, ηf] using hargs
      have hroom := hfieldRoom hp (τ := τ) hτ (z := x.2) hz
      have hfieldAt : AnalyticAt ℂ S.field.value
          (passageArguments S (qf x) (Qf x) (yf x) (wf x) x.2) :=
        S.field.analytic _ hroom
      have hfieldAna : AnalyticAt ℂ
          (fun v => S.field.value
            (passageArguments S (qf v) (Qf v) (yf v) (wf v) v.2)) x :=
        AnalyticAt.comp (g := S.field.value)
          (f := fun v => passageArguments S (qf v) (Qf v) (yf v) (wf v) v.2)
          hfieldAt hargAna
      change AnalyticAt ℂ (fun v => wpf v * S.field.value
        (passageArguments S (qf v) (Qf v) (yf v) (wf v) v.2)) x
      exact hwpf.mul hfieldAna
    let Vc := (ℂ × ℂ × AdditiveBBoundedPoint S) × (ℝ × ℂ)
    let Xc : Set Vc := U ×ˢ (Icc (0 : ℝ) 1 ×ˢ Ω)
    have hGc : ContinuousOn
        (fun x : Vc => G x.1 x.2.1 x.2.2) Xc := by
      let qf : Vc → ℂ := fun v => v.1.1
      let Qf : Vc → ℂ := fun v => v.1.2.1
      let δf : Vc → ℂ := fun v => v.1.2.2.1
      let yf : Vc → AdditiveBBoundedPoint S := fun v => v.1.2.2
      let χf : Vc → ComplexSpace S.slow.count := fun v => (yf v).2.1
      let ef : Vc → ComplexSpace S.left.count := fun v => (yf v).2.2.1
      let df : Vc → ComplexSpace S.right.count := fun v => (yf v).2.2.2.1
      let ηf : Vc → ComplexSpace S.ordinaryDimension := fun v => (yf v).2.2.2.2.2
      let wf : Vc → ℂ := fun v => additiveBPassagePath margin (qf v) (δf v) (Qf v) v.2.1
      let wpf : Vc → ℂ := fun v =>
        additiveBPassagePathDeriv margin (qf v) (δf v) (Qf v) v.2.1
      have hmap : Continuous (fun v : Vc => (passagePathParameter v.1, v.2.1)) :=
        (passagePathParameter_continuous.comp continuous_fst).prodMk
          (continuous_fst.comp continuous_snd)
      have hmaps : MapsTo (fun v : Vc => (passagePathParameter v.1, v.2.1)) Xc
          (passagePathRoom θ s ε ×ˢ Icc (0 : ℝ) 1) := by
        rintro ⟨p, τ, z⟩ ⟨hp, hτ, hz⟩
        exact ⟨hPathMem hp, hτ⟩
      have hwf : ContinuousOn wf Xc := by
        simpa [wf, qf, Qf, δf, passagePathParameter, margin, D, Function.comp_def] using
          hreg.2.2.1.comp hmap.continuousOn hmaps
      have hwpf : ContinuousOn wpf Xc := by
        simpa [wpf, qf, Qf, δf, passagePathParameter, margin, D, Function.comp_def] using
          hreg.2.2.2.1.comp hmap.continuousOn hmaps
      have hq : ContinuousOn qf Xc := by dsimp [qf]; fun_prop
      have hQ : ContinuousOn Qf Xc := by dsimp [Qf]; fun_prop
      have hδ : ContinuousOn δf Xc := by dsimp [δf]; fun_prop
      have hy : ContinuousOn yf Xc := by dsimp [yf]; fun_prop
      have hχ : ContinuousOn χf Xc := by dsimp [χf, yf]; fun_prop
      have he : ContinuousOn ef Xc := by dsimp [ef, yf]; fun_prop
      have hd : ContinuousOn df Xc := by dsimp [df, yf]; fun_prop
      have hη : ContinuousOn ηf Xc := by dsimp [ηf, yf]; fun_prop
      have hgeom {v : Vc} (hv : v ∈ Xc) := by
        rcases hv with ⟨hp, hτ, hz⟩
        exact additiveBPassagePath_log_domains hθ hmargin hs hε0 hε (hPathMem hp) hτ
      have hqSlit : ∀ v ∈ Xc, qf v ∈ Complex.slitPlane := by
        intro v hv
        exact Complex.mem_slitPlane_iff.mpr (Or.inl (hgeom hv).1)
      have hQSlit : ∀ v ∈ Xc, Qf v ∈ Complex.slitPlane := by
        intro v hv
        exact Complex.mem_slitPlane_iff.mpr (Or.inl (hgeom hv).2.1)
      have hwSlit : ∀ v ∈ Xc, wf v ∈ Complex.slitPlane := by
        intro v hv
        simpa [wf, qf, Qf, δf, passagePathParameter, margin, D] using
          (hgeom hv).2.2.1
      have hratioSlit : ∀ v ∈ Xc, wf v / qf v ∈ Complex.slitPlane := by
        intro v hv
        simpa [wf, qf, Qf, δf, passagePathParameter, margin, D] using
          (hgeom hv).2.2.2.1
      have hlogw : ContinuousOn (fun v => Complex.log (wf v)) Xc := hwf.clog hwSlit
      have hlogq : ContinuousOn (fun v => Complex.log (qf v)) Xc := hq.clog hqSlit
      have hlogQ : ContinuousOn (fun v => Complex.log (Qf v)) Xc := hQ.clog hQSlit
      have hratio : ContinuousOn (fun v => wf v / qf v) Xc :=
        hwf.div hq (fun v hv => Complex.slitPlane_ne_zero (hqSlit v hv))
      have hlogratio : ContinuousOn (fun v => Complex.log (wf v / qf v)) Xc :=
        hratio.clog hratioSlit
      have haction : ContinuousOn
          (fun v => Hilbert16.AdditiveA.complexAction (qf v) (δf v) (wf v)) Xc := by
        change ContinuousOn
          (fun v => wf v + δf v * qf v * Complex.log (wf v / qf v)) Xc
        exact hwf.add ((hδ.mul hq).mul hlogratio)
      have hslow : ContinuousOn
          (fun v => passageSlowProfiles S (qf v) (Qf v) (wf v) (χf v)) Xc := by
        apply continuousOn_pi.mpr
        intro j
        have hχj := (continuousOn_pi.mp hχ) j
        by_cases hneg : S.slow.exponent j < 0
        · have hterm : ContinuousOn (fun v => Complex.exp
              (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log (wf v) - Complex.log (qf v)))) Xc := by
            simpa [Function.comp_def] using
              Complex.continuous_exp.comp_continuousOn
                (continuousOn_const.mul (hlogw.sub hlogq))
          exact (hχj.mul hterm).congr (by
            intro v hv
            simp [passageSlowProfiles, hneg, χf, qf, Qf, wf])
        · have hterm : ContinuousOn (fun v => Complex.exp
              (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log (wf v) - Complex.log (Qf v)))) Xc := by
            simpa [Function.comp_def] using
              Complex.continuous_exp.comp_continuousOn
                (continuousOn_const.mul (hlogw.sub hlogQ))
          exact (hχj.mul hterm).congr (by
            intro v hv
            simp [passageSlowProfiles, hneg, χf, qf, Qf, wf])
      have hleft : ContinuousOn
          (fun v => passageLeftProfiles S (qf v) (δf v) (wf v) (ef v)) Xc := by
        apply continuousOn_pi.mpr
        intro j
        have hej := (continuousOn_pi.mp he) j
        have hfast : ContinuousOn (fun v =>
            -(S.left.weight j : ℂ) *
              (Hilbert16.AdditiveA.complexAction (qf v) (δf v) (wf v) - qf v)) Xc :=
          continuousOn_const.mul (haction.sub hq)
        have hterm1 : ContinuousOn (fun v => Complex.exp
            (((S.leftPower j : ℚ) : ℂ) * (Complex.log (wf v) - Complex.log (qf v)))) Xc := by
          simpa [Function.comp_def] using
            Complex.continuous_exp.comp_continuousOn
              (continuousOn_const.mul (hlogw.sub hlogq))
        have hterm2 : ContinuousOn (fun v => Complex.exp
            (-(S.left.weight j : ℂ) *
              (Hilbert16.AdditiveA.complexAction (qf v) (δf v) (wf v) - qf v))) Xc := by
          simpa [Function.comp_def] using
            Complex.continuous_exp.comp_continuousOn hfast
        exact ((hej.mul hterm1).mul hterm2).congr (by
          intro v hv
          simp [passageLeftProfiles, ef, qf, δf, Qf, wf])
      have hright : ContinuousOn
          (fun v => passageRightProfiles S (qf v) (Qf v) (δf v) (wf v) (df v)) Xc := by
        apply continuousOn_pi.mpr
        intro j
        have hdj := (continuousOn_pi.mp hd) j
        have hfast : ContinuousOn (fun v =>
            -(S.right.weight j : ℂ) *
              (Qf v - Hilbert16.AdditiveA.complexAction (qf v) (δf v) (wf v))) Xc :=
          continuousOn_const.mul (hQ.sub haction)
        have hterm1 : ContinuousOn (fun v => Complex.exp
            (((S.rightPower j : ℚ) : ℂ) * (Complex.log (wf v) - Complex.log (Qf v)))) Xc := by
          simpa [Function.comp_def] using
            Complex.continuous_exp.comp_continuousOn
              (continuousOn_const.mul (hlogw.sub hlogQ))
        have hterm2 : ContinuousOn (fun v => Complex.exp
            (-(S.right.weight j : ℂ) *
              (Qf v - Hilbert16.AdditiveA.complexAction (qf v) (δf v) (wf v)))) Xc := by
          simpa [Function.comp_def] using
            Complex.continuous_exp.comp_continuousOn hfast
        exact ((hdj.mul hterm1).mul hterm2).congr (by
          intro v hv
          simp [passageRightProfiles, df, qf, Qf, δf, wf])
      have hstateSlot : ContinuousOn (fun v => fun _ : Fin 1 => v.2.2) Xc := by
        fun_prop
      have hargs0 := passageTrajectory_continuousOn_finAppend hslow hleft
      have hargs1 := passageTrajectory_continuousOn_finAppend hargs0 hright
      have hargs2 := passageTrajectory_continuousOn_finAppend hargs1 hstateSlot
      have hargs := passageTrajectory_continuousOn_finAppend hargs2 hη
      have harg : ContinuousOn (fun v : Vc =>
          passageArguments S (qf v) (Qf v) (yf v) (wf v) v.2.2) Xc := by
        simpa [passageArguments, qf, Qf, yf, wf, χf, ef, df, ηf] using hargs
      have hargMaps : ∀ v ∈ Xc,
          passageArguments S (qf v) (Qf v) (yf v) (wf v) v.2.2 ∈ S.field.domain := by
        rintro ⟨p, τ, z⟩ ⟨hp, hτ, hz⟩
        exact hfieldRoom hp hτ hz
      have hfield : ContinuousOn
          (fun v : Vc => S.field.value
            (passageArguments S (qf v) (Qf v) (yf v) (wf v) v.2.2)) Xc :=
        S.field.analytic.continuousOn.comp harg hargMaps
      change ContinuousOn (fun v : Vc =>
        wpf v * S.field.value
          (passageArguments S (qf v) (Qf v) (yf v) (wf v) v.2.2)) Xc
      exact hwpf.mul hfield
    obtain ⟨u, huAnalytic, huContinuous, huSolution, _⟩ :=
      Hilbert16.OneRateLayers.exists_analytic_volterra
        (P := ℂ × ℂ × AdditiveBBoundedPoint S)
        (U := U) (Ω := Ω) hUopen hΩopen hy₀ hGa
        (by simpa [Xc, Vc] using hGc) hρpositive hball
        (M := Mfun) (L := Lfun) hMbound hLbound hMmass hLmass
    let output : ℂ → ℂ → AdditiveBBoundedPoint S → ℂ := fun q Q y => u (q, Q, y) 1
    let trajectory : ℂ × ℂ × AdditiveBBoundedPoint S → ℝ → ℂ := u
    refine ⟨output, trajectory, ?_, ?_⟩
    · intro p hp
      have hpU : p ∈ U := by simpa [U] using hp
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
      simpa [output] using huAnalytic 1 h1 p hpU
    · intro p hp
      have hpU : p ∈ U := by simpa [U] using hp
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
      refine ⟨?_, ?_, ?_⟩
      · have heq := (huSolution p hpU 0 h0).2
        change u p 0 = p.2.2.2.2.2.2.1
        calc
          u p 0 = y₀ p + ∫ τ in (0 : ℝ)..0, G p τ (u p τ) := heq
          _ = y₀ p := by simp
          _ = p.2.2.2.2.2.2.1 := by rfl
      · rfl
      · intro τ hτ
        have hsol := huSolution p hpU τ hτ
        have hbox := hBoxCoordinates hpU
        have hstate : ‖y₀ p - (S.stateCenter : ℂ)‖ < σ := by
          simpa [y₀] using hbox.2.2.2.2.1
        have hroom : ‖u p τ - (S.stateCenter : ℂ)‖ < S.stateRadius / 2 := by
          calc
            ‖u p τ - (S.stateCenter : ℂ)‖ ≤
                ‖u p τ - y₀ p‖ + ‖y₀ p - (S.stateCenter : ℂ)‖ :=
              norm_sub_le_norm_sub_add_norm_sub (u p τ) (y₀ p) (S.stateCenter : ℂ)
            _ ≤ S.stateRadius / 4 + ‖y₀ p - (S.stateCenter : ℂ)‖ :=
              add_le_add hsol.1 le_rfl
            _ < S.stateRadius / 4 + σ := by gcongr
            _ ≤ S.stateRadius / 4 + S.stateRadius / 8 := by gcongr
            _ < S.stateRadius / 2 := by linarith [S.stateRadius_positive]
        have huSlice : ContinuousOn (fun t : ℝ => u p t) (Icc (0 : ℝ) 1) := by
          have hmap : Continuous (fun t : ℝ => (p, t)) := by fun_prop
          have hmaps : MapsTo (fun t : ℝ => (p, t)) (Icc (0 : ℝ) 1)
              (U ×ˢ Icc (0 : ℝ) 1) := by
            intro t ht
            exact ⟨hpU, ht⟩
          simpa [Function.comp_def] using huContinuous.comp hmap.continuousOn hmaps
        have huOmega : ∀ t ∈ Icc (0 : ℝ) 1, u p t ∈ Ω := by
          intro t ht
          apply hball p hpU
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact (huSolution p hpU t ht).1
        have hmapG : ContinuousOn (fun t : ℝ => (p, (t, u p t))) (Icc (0 : ℝ) 1) := by
          exact continuousOn_const.prodMk (continuousOn_id.prodMk huSlice)
        have hmapGmaps : MapsTo (fun t : ℝ => (p, (t, u p t)))
            (Icc (0 : ℝ) 1) Xc := by
          intro t ht
          exact ⟨hpU, ht, huOmega t ht⟩
        have hIntegrand : ContinuousOn (fun t : ℝ => G p t (u p t))
            (Icc (0 : ℝ) 1) := by
          have h := hGc.comp hmapG hmapGmaps
          simpa [Function.comp_def] using h
        let f : ℝ → ℂ := fun t => G p t (u p t)
        have hIntegrandτ : ContinuousOn f (Icc (0 : ℝ) τ) := by
          dsimp [f]
          apply hIntegrand.mono
          exact Icc_subset_Icc le_rfl hτ.2
        have hfint : IntervalIntegrable f MeasureTheory.volume 0 τ :=
          hIntegrandτ.intervalIntegrable_of_Icc hτ.1
        letI : Fact (τ ∈ Icc (0 : ℝ) 1) := ⟨hτ⟩
        have hprimitive : HasDerivWithinAt
            (fun t : ℝ => ∫ t' in (0 : ℝ)..t, f t') (f τ) (Icc 0 1) τ :=
          intervalIntegral.integral_hasDerivWithinAt_right hfint
            (hIntegrand.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ)
            (hIntegrand.continuousWithinAt hτ)
        have hderiv : HasDerivWithinAt (fun t : ℝ => u p t) (G p τ (u p τ))
            (Icc (0 : ℝ) 1) τ := by
          have hprim' := hprimitive.const_add (y₀ p)
          have heq : ∀ t ∈ Icc (0 : ℝ) 1,
              u p t = y₀ p + ∫ t' in (0 : ℝ)..t, f t' := by
            intro t ht
            simpa [f] using (huSolution p hpU t ht).2
          exact hprim'.congr (fun t ht => heq t ht) (heq τ hτ)
        refine ⟨hroom, ?_⟩
        simpa [trajectory, G, passageEquation, margin] using hderiv

end Hilbert16.AdditiveB
