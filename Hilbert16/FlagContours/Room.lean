import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.Band
import Hilbert16.FlagContours.MonoRoot
import Hilbert16.FlagContours.PhaseRoot
import Hilbert16.FlagContours.Regime
import Hilbert16.FlagContours.Side
import Hilbert16.FlagContours.SideDeriv
import Hilbert16.FlagContours.Slice
/-!
# The curves of one working room

Under a standing quantitative regime after a start `S0`, each signed band has
four level curves of its own phase (the good contour, the end of the positive
region, the beginning of the vertical zone, and the upper boundary) and a side
curve on which the side barrier vanishes. All are continuous.
-/

noncomputable section

namespace Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}

/-- Standing data and hypotheses of the contour construction for one request. -/
structure Setup (H : PathEstimates P D N width start) where
  C : ℝ
  Pw : ℕ
  w : ℝ
  K : ℝ
  ε : Fin m → ℝ
  εmin : ℝ
  S0 : ℝ
  hC : H.constant ≤ C
  hP : H.polylogPower ≤ Pw
  hw : 4 ≤ width
  hwt : 2 ≤ w
  hK2 : 2 ≤ K
  hK4 : K ≤ 4
  hεmin : 0 < εmin
  hεh : εmin ≤ 1 / 2
  hε : ∀ j, εmin ≤ ε j ∧ ε j ≤ 1 / 2
  hS0 : start ≤ S0
  regime : ∀ u, S0 < u → Regime H C Pw w εmin u

theorem barrier_re_continuousAt₂ (L : BandDetermination P) (σ : Bool) (j : Fin m) (A K : ℝ)
    {u s : ℝ} (hz : atHeight σ u s ∈ L.domain) (hslit : lg L σ j u s ∈ Complex.slitPlane) :
    ContinuousAt (fun p : ℝ × ℝ => (L.barrier j A K (atHeight σ p.1 p.2)).re) (u, s) := by
  have hl : ∀ i, ContinuousAt (fun p : ℝ × ℝ => L.logarithm i (atHeight σ p.1 p.2)) (u, s) :=
    fun i => lg_continuousAt₂ L σ i hz
  have hZ : ∀ i, ContinuousAt (fun p : ℝ × ℝ => L.scale i (atHeight σ p.1 p.2)) (u, s) :=
    fun i => Complex.continuous_exp.continuousAt.comp (hl i)
  have hsum : ContinuousAt (fun p : ℝ × ℝ => ∑ i ∈ Finset.univ.filter (j < ·),
      L.scale i (atHeight σ p.1 p.2)) (u, s) :=
    tendsto_finsetSum _ (fun i _ => hZ i)
  have hlog : ContinuousAt (fun p : ℝ × ℝ => Complex.log (L.logarithm j (atHeight σ p.1 p.2)))
      (u, s) := (hl j).clog hslit
  have hE : ContinuousAt (fun p : ℝ × ℝ =>
      Complex.exp ((K : ℂ) * Complex.log (L.logarithm j (atHeight σ p.1 p.2)))) (u, s) :=
    Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hlog)
  have hB : ContinuousAt (fun p : ℝ × ℝ => L.barrier j A K (atHeight σ p.1 p.2)) (u, s) := by
    unfold BandDetermination.barrier
    exact ((hZ j).sub (continuousAt_const.mul hsum)).sub
      ((hZ j).div hE (Complex.exp_ne_zero _))
  exact Complex.continuous_re.continuousAt.comp hB

theorem refLog_continuous (P : FreePath F) (j : Fin m) : Continuous (P.referenceLog j) :=
  ContDiff.continuous (P.referenceLog_smooth j)

namespace Setup

variable {H : PathEstimates P D N width start} (T : Setup H)

theorem reg {u : ℝ} (hu : T.S0 < u) : Regime H T.C T.Pw T.w T.εmin u := T.regime u hu

theorem start_lt {u : ℝ} (hu : T.S0 < u) : start < u := (T.reg hu).start_lt

theorem ε_pos (j : Fin m) : 0 < T.ε j := lt_of_lt_of_le T.hεmin (T.hε j).1

/-- The four phase levels of a band: good contour, end of the positive region, start
of the vertical zone, upper boundary. -/
def level (j : Fin m) : Fin 4 → ℝ → ℝ
  | 0 => fun u => T.ε j / P.rate j u
  | 1 => fun u => T.ε j / (2 * P.rate j u)
  | 2 => fun u => 1 / (32 * P.referenceLog j u ^ (T.K + 1))
  | 3 => fun u => 1 / (64 * P.referenceLog j u ^ (T.K + 1))

theorem level_continuousOn (j : Fin m) (l : Fin 4) :
    ContinuousOn (T.level j l) (Ioi T.S0) := by
  have hΛ : ∀ u ∈ Ioi T.S0, P.rate j u ≠ 0 := fun u hu => ((T.reg hu).rate_pos' j).ne'
  have hf : ∀ u ∈ Ioi T.S0, 0 < P.referenceLog j u := fun u hu => by
    have := (T.reg hu).f_ge j; linarith
  have hrc := (rate_continuous P j).continuousOn (s := Ioi T.S0)
  have hfc := (refLog_continuous P j).continuousOn (s := Ioi T.S0)
  have hpow : ContinuousOn (fun u => P.referenceLog j u ^ (T.K + 1)) (Ioi T.S0) :=
    hfc.rpow_const (fun u hu => Or.inl (hf u hu).ne')
  fin_cases l
  · exact continuousOn_const.div hrc hΛ
  · exact continuousOn_const.div (continuousOn_const.mul hrc) (fun u hu => by
      have := hΛ u hu; positivity)
  · exact continuousOn_const.div (continuousOn_const.mul hpow) (fun u hu => by
      have := Real.rpow_pos_of_pos (hf u hu) (T.K + 1); positivity)
  · exact continuousOn_const.div (continuousOn_const.mul hpow) (fun u hu => by
      have := Real.rpow_pos_of_pos (hf u hu) (T.K + 1); positivity)

/-- `f^(K+1)` is at least `f^3`. -/
theorem fpow_ge {u : ℝ} (hu : T.S0 < u) (j : Fin m) :
    P.referenceLog j u ^ (3 : ℝ) ≤ P.referenceLog j u ^ (T.K + 1) :=
  Real.rpow_le_rpow_of_exponent_le (by have := (T.reg hu).f_ge j; linarith)
    (by linarith [T.hK2])

theorem fpow_pos {u : ℝ} (hu : T.S0 < u) (j : Fin m) :
    0 < P.referenceLog j u ^ (T.K + 1) :=
  Real.rpow_pos_of_pos (by have := (T.reg hu).f_ge j; linarith) _

/-- The rate is at most `ε f² / 2000`. -/
theorem rate_le_sq {u : ℝ} (hu : T.S0 < u) (j : Fin m) :
    P.rate j u ≤ T.ε j * P.referenceLog j u ^ 2 / 2000 := by
  have hR := T.reg hu
  have hΛ := hR.rate_upper T.hC T.hP j
  have hQ := (hR.big j).2.1
  have hf := hR.f_ge j
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Fin.pos j
  have hpl := one_le_plg (Pw := T.Pw) (show (1 : ℝ) ≤ P.referenceLog j u by linarith)
  have hCp : 0 ≤ T.C * plg T.Pw (P.referenceLog j u) := by
    have := H.constant_positive; have := T.hC; nlinarith
  have hwt := T.hwt
  have h2 : 2000 * (T.C * plg T.Pw (P.referenceLog j u)) ≤
      1000 * (m : ℝ) * T.w * (T.C * plg T.Pw (P.referenceLog j u)) := by
    have : (2000 : ℝ) ≤ 1000 * m * T.w := by nlinarith
    nlinarith
  have h1 : T.C * plg T.Pw (P.referenceLog j u) ≤ T.ε j * P.referenceLog j u / 2000 := by
    have := (T.hε j).1
    nlinarith
  calc P.rate j u ≤ T.C * P.referenceLog j u * plg T.Pw (P.referenceLog j u) := hΛ
    _ = P.referenceLog j u * (T.C * plg T.Pw (P.referenceLog j u)) := by ring
    _ ≤ P.referenceLog j u * (T.ε j * P.referenceLog j u / 2000) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = T.ε j * P.referenceLog j u ^ 2 / 2000 := by ring

theorem rate_ge_50 {u : ℝ} (hu : T.S0 < u) (j : Fin m) : 50 ≤ P.rate j u := by
  have := (T.reg hu).rate_lower j; have := (T.reg hu).f_ge j; linarith

/-- The levels are strictly ordered and lie in `(0, 1/100]`. -/
theorem level_bounds {u : ℝ} (hu : T.S0 < u) (j : Fin m) :
    0 < T.level j 3 u ∧ T.level j 3 u < T.level j 2 u ∧ T.level j 2 u < T.level j 1 u ∧
      T.level j 1 u < T.level j 0 u ∧ T.level j 0 u ≤ 1 / 100 := by
  have hΛ := T.rate_ge_50 hu j
  have hε := T.ε_pos j
  have hεh := (T.hε j).2
  have hp := T.fpow_pos hu j
  have hp3 := T.fpow_ge hu j
  have hf := (T.reg hu).f_ge j
  simp only [level]
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · -- `2Λ < 32 ε f^(K+1)`
    have hsq := T.rate_le_sq hu j
    have hf3 : P.referenceLog j u ^ (3 : ℝ) = P.referenceLog j u ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hf3] at hp3
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : P.referenceLog j u ^ 2 ≤ P.referenceLog j u ^ 3 := by
      have : (0:ℝ) ≤ P.referenceLog j u ^ 2 := by positivity
      nlinarith
    nlinarith
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

theorem level_pos {u : ℝ} (hu : T.S0 < u) (j : Fin m) (l : Fin 4) : 0 < T.level j l u := by
  obtain ⟨h3, h32, h21, h10, -⟩ := T.level_bounds hu j
  fin_cases l <;> simp <;> linarith

theorem level_le {u : ℝ} (hu : T.S0 < u) (j : Fin m) (l : Fin 4) : T.level j l u ≤ 1 / 100 := by
  obtain ⟨h3, h32, h21, h10, h0⟩ := T.level_bounds hu j
  fin_cases l <;> simp <;> linarith

/-- Each phase level is reached on a continuous curve. -/
theorem exists_levelRoot (σ : Bool) (j : Fin m) (l : Fin 4) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Ioi T.S0) ∧ ∀ u, T.S0 < u →
      0 < r u ∧ r u < 2 / P.rate j u ∧
        th (D σ j) σ j u (r u) = Real.arccos (T.level j l u) := by
  apply phase_root H T.hw σ j T.hS0 (fun u hu => by have := (T.reg hu).err; linarith)
    (Real.continuous_arccos.comp_continuousOn (T.level_continuousOn j l))
  intro u hu
  have h0 := T.level_pos hu j l
  have h1 := T.level_le hu j l
  exact ⟨Real.arccos_pos.2 (by linarith), Real.arccos_le_pi_div_two.2 h0.le⟩

/-- The level curves of the band phases. -/
def lroot (σ : Bool) (j : Fin m) (l : Fin 4) : ℝ → ℝ := (T.exists_levelRoot σ j l).choose

theorem lroot_cont (σ : Bool) (j : Fin m) (l : Fin 4) :
    ContinuousOn (T.lroot σ j l) (Ioi T.S0) :=
  (T.exists_levelRoot σ j l).choose_spec.1

theorem lroot_spec (σ : Bool) (j : Fin m) (l : Fin 4) {u : ℝ} (hu : T.S0 < u) :
    0 < T.lroot σ j l u ∧ T.lroot σ j l u < 2 / P.rate j u ∧
      th (D σ j) σ j u (T.lroot σ j l u) = Real.arccos (T.level j l u) :=
  (T.exists_levelRoot σ j l).choose_spec.2 u hu

/-- Heights within `2/Λ` lie in the broad range. -/
theorem mem_Ioo_range {u : ℝ} (hu : T.S0 < u) (j : Fin m) {t : ℝ}
    (ht : |t| ≤ 2 / P.rate j u) :
    t ∈ Ioo (-(width / P.rate j u)) (width / P.rate j u) :=
  abs_lt.1 (in_range (T.reg hu) T.hw ht)

theorem th_lt_iff {u : ℝ} (hu : T.S0 < u) (σ : Bool) {j i : Fin m} (hji : j ≤ i) {a b : ℝ}
    (ha : |a| ≤ 2 / P.rate j u) (hb : |b| ≤ 2 / P.rate j u) :
    th (D σ j) σ i u a < th (D σ j) σ i u b ↔ a < b :=
  (th_strictMonoOn H σ hji (T.start_lt hu) (by linarith [(T.reg hu).err])).lt_iff_lt
    (T.mem_Ioo_range hu j ha) (T.mem_Ioo_range hu j hb)

theorem th_le_iff {u : ℝ} (hu : T.S0 < u) (σ : Bool) {j i : Fin m} (hji : j ≤ i) {a b : ℝ}
    (ha : |a| ≤ 2 / P.rate j u) (hb : |b| ≤ 2 / P.rate j u) :
    th (D σ j) σ i u a ≤ th (D σ j) σ i u b ↔ a ≤ b :=
  (th_strictMonoOn H σ hji (T.start_lt hu) (by linarith [(T.reg hu).err])).le_iff_le
    (T.mem_Ioo_range hu j ha) (T.mem_Ioo_range hu j hb)

theorem abs_lroot_le (σ : Bool) (j : Fin m) (l : Fin 4) {u : ℝ} (hu : T.S0 < u) :
    |T.lroot σ j l u| ≤ 2 / P.rate j u := by
  obtain ⟨h0, h1, -⟩ := T.lroot_spec σ j l hu
  rw [abs_of_pos h0]; exact h1.le

theorem arccos_level_lt {u : ℝ} (hu : T.S0 < u) (j : Fin m) {l l' : Fin 4} (h : l < l') :
    Real.arccos (T.level j l u) < Real.arccos (T.level j l' u) := by
  obtain ⟨h3, h32, h21, h10, h0⟩ := T.level_bounds hu j
  have hlt : T.level j l' u < T.level j l u := by
    fin_cases l <;> fin_cases l' <;> simp at h ⊢ <;> linarith
  exact Real.arccos_lt_arccos (by linarith [T.level_pos hu j l']) hlt
    (by linarith [T.level_le hu j l])

/-- The level curves are ordered. -/
theorem lroot_lt (σ : Bool) (j : Fin m) {l l' : Fin 4} (h : l < l') {u : ℝ} (hu : T.S0 < u) :
    T.lroot σ j l u < T.lroot σ j l' u := by
  have := T.arccos_level_lt hu j h
  rw [← (T.lroot_spec σ j l hu).2.2, ← (T.lroot_spec σ j l' hu).2.2] at this
  exact (T.th_lt_iff hu σ (le_refl j) (T.abs_lroot_le σ j l hu) (T.abs_lroot_le σ j l' hu)).1 this

theorem arccos_level_le_pi_div_two {u : ℝ} (hu : T.S0 < u) (j : Fin m) (l : Fin 4) :
    Real.arccos (T.level j l u) < Real.pi / 2 :=
  Real.arccos_lt_pi_div_two.2 (T.level_pos hu j l)

theorem slit_of_range {u : ℝ} (hu : T.S0 < u) (σ : Bool) (j : Fin m) {t : ℝ}
    (ht : |t| ≤ 2 / P.rate j u) : lg (D σ j) σ j u t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have := rl_ge (T.reg hu) T.hw σ j ht; rw [rl] at this; linarith

/-- On the window between the levels `ε/(2Λ)` and the vertical zone, the phase is near
`π/2` from below. -/
theorem window_props (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) {t : ℝ}
    (ht : t ∈ Icc (T.lroot σ j 1 u) (T.lroot σ j 2 u)) :
    |t| ≤ 2 / P.rate j u ∧ 0 ≤ t ∧ th (D σ j) σ j u t ≤ Real.pi / 2 ∧
      Real.cos (th (D σ j) σ j u t) ≤ T.ε j / (2 * P.rate j u) := by
  obtain ⟨h10, h11, h12⟩ := T.lroot_spec σ j 1 hu
  obtain ⟨h20, h21, h22⟩ := T.lroot_spec σ j 2 hu
  have ht0 : 0 ≤ t := le_trans h10.le ht.1
  have hta : |t| ≤ 2 / P.rate j u := by rw [abs_of_nonneg ht0]; exact le_trans ht.2 h21.le
  have hθ2 : th (D σ j) σ j u t ≤ Real.arccos (T.level j 2 u) := by
    rw [← h22]; exact (T.th_le_iff hu σ (le_refl j) hta (T.abs_lroot_le σ j 2 hu)).2 ht.2
  have hθ1 : Real.arccos (T.level j 1 u) ≤ th (D σ j) σ j u t := by
    rw [← h12]; exact (T.th_le_iff hu σ (le_refl j) (T.abs_lroot_le σ j 1 hu) hta).2 ht.1
  have hpi := T.arccos_level_le_pi_div_two hu j 2
  refine ⟨hta, ht0, by linarith, ?_⟩
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
    (by linarith [Real.pi_pos]) hθ1
  rw [Real.cos_arccos (by linarith [T.level_pos hu j 1]) (by linarith [T.level_le hu j 1])] at hc
  exact hc

/-- The side curve: the zero of the side barrier in the vertical window. -/
theorem exists_side (σ : Bool) (j : Fin m) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Ioi T.S0) ∧ ∀ u, T.S0 < u →
      T.lroot σ j 1 u < r u ∧ r u < T.lroot σ j 2 u ∧
        ((D σ j).barrier j T.w T.K (atHeight σ u (r u))).re = 0 := by
  obtain ⟨r, hr, hrc⟩ := continuous_root (S := T.S0) (lo := T.lroot σ j 1) (hi := T.lroot σ j 2)
    (F := fun u t => -((D σ j).barrier j T.w T.K (atHeight σ u t)).re)
    (fun u hu => T.lroot_lt σ j (by decide) hu) (T.lroot_cont σ j 1) (T.lroot_cont σ j 2)
    (by
      intro u t hu h1 h2
      have hw := T.window_props σ j hu ⟨h1, h2⟩
      have hmem := mem_det H σ j (T.start_lt hu) (in_range (T.reg hu) T.hw hw.1)
      exact (barrier_re_continuousAt₂ (D σ j) σ j T.w T.K hmem (T.slit_of_range hu σ j hw.1)).neg)
    (by
      intro u hu
      have hanti := barrier_strictAntiOn (T.reg hu) T.hC T.hP T.hw T.hwt (T.hε j).2 T.hεh
        (T.ε_pos j).le σ j T.hK2 T.hK4 (fun t ht => T.window_props σ j hu ht)
      intro a ha b hb hab
      simp only
      linarith [hanti ha hb hab])
    (by
      intro u hu
      left
      have hR := T.reg hu
      obtain ⟨h10, h11, h12⟩ := T.lroot_spec σ j 1 hu
      obtain ⟨h20, h21, h22⟩ := T.lroot_spec σ j 2 hu
      constructor
      · have hcos : T.ε j / (2 * P.rate j u) ≤ Real.cos (th (D σ j) σ j u (T.lroot σ j 1 u)) := by
          rw [h12, Real.cos_arccos (by linarith [T.level_pos hu j 1])
            (by linarith [T.level_le hu j 1])]
          simp [level]
        have := barrier_re_pos hR T.hC T.hP T.hw T.hwt (T.hε j).1 (T.hε j).2 T.hεmin σ j T.hK2
          (T.abs_lroot_le σ j 1 hu) hcos
        beta_reduce; linarith
      · have hcos : Real.cos (th (D σ j) σ j u (T.lroot σ j 2 u)) ≤
            1 / (32 * P.referenceLog j u ^ (T.K + 1)) := by
          rw [h22, Real.cos_arccos (by linarith [T.level_pos hu j 2])
            (by linarith [T.level_le hu j 2])]
          simp [level]
        have hθ : th (D σ j) σ j u (T.lroot σ j 2 u) ≤ Real.pi / 2 := by
          rw [h22]; exact (T.arccos_level_le_pi_div_two hu j 2).le
        have := barrier_re_neg hR T.hw σ j T.hK2 T.hK4 (by linarith [T.hwt])
          (T.abs_lroot_le σ j 2 hu) h20.le hθ hcos
        beta_reduce; linarith)
  exact ⟨r, hrc, fun u hu => ⟨(hr u hu).1.1, (hr u hu).1.2, by linarith [(hr u hu).2]⟩⟩

end Setup

end Hilbert16.FlagContours
