import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AnnulusZoneSeed
import Hilbert16.TerminalModels.Pending.HolomorphicRoot
import Hilbert16.TerminalModels.RootChartCover
/-! # Root charts from a small value and a slope

For a bounded analytic field with room around a center: at a real point near
the center where the state slice is small and has slope at least `1/4`, there
is a real zero nearby, a holomorphic root chart of uniform radii through it
with margin `1/16`, and the slice keeps slope `1/32` between the point and the
zero. Source: 09-subdivision.tex:370–378.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision

theorem slice_eq_re {m : ℕ} (E : BoundedAnalyticField (m + 1)) (g : Space m) :
    (fun w : ℝ => E.realValue (Fin.append g (fun _ : Fin 1 => w))) =
      fun t : ℝ => (E.value (jointArgs (complexify g) (t : ℂ))).re := by
  funext t
  show (E.value (complexify (Fin.append g (fun _ : Fin 1 => t)))).re = _
  rw [complexify_jointArgs]

theorem slice_hasDerivAt_of_mem {m : ℕ} (E : BoundedAnalyticField (m + 1)) (g : Space m)
    {w : ℝ} (hw : jointArgs (complexify g) (w : ℂ) ∈ E.domain) :
    DifferentiableAt ℝ (fun w : ℝ => E.realValue (Fin.append g (fun _ : Fin 1 => w))) w := by
  rw [slice_eq_re]
  have hφ : DifferentiableAt ℂ (fun z => E.value (jointArgs (complexify g) z)) (w : ℂ) :=
    ((E.analytic _ hw).comp ((jointArgs_analytic (complexify g, (w : ℂ))).comp
      (analyticAt_const.prod analyticAt_id))).differentiableAt
  exact hφ.hasDerivAt.real_of_complex.differentiableAt

/-- The real root chart of `exists_real_root_chart` with radii chosen before the center. -/
theorem exists_real_root_chart_unif {m : ℕ} (E : BoundedAnalyticField (m + 1))
    {Rad : ℝ} (hRad : 0 < Rad) {c : ℝ} (hc : 0 < c) :
    ∃ δ₁ δ₂ : ℝ, 0 < δ₁ ∧ 0 < δ₂ ∧ δ₁ < Rad / 2 ∧ δ₂ < Rad / 2 ∧
      ∀ (C : ComplexSpace (m + 1)), ball C (2 * Rad) ⊆ E.domain → ∀ (g₀ : Space m) (z₀ : ℝ), jointArgs (complexify g₀) (z₀ : ℂ) ∈ ball C Rad →
        E.realValue (Fin.append g₀ (fun _ : Fin 1 => z₀)) = 0 →
        c ≤ |deriv (fun w : ℝ => E.realValue (Fin.append g₀ (fun _ : Fin 1 => w))) z₀| →
        ∃ Rc : ComplexSpace m → ℂ, AnalyticOnNhd ℂ Rc (ball (complexify g₀) δ₁) ∧
          ∀ β ∈ ball (complexify g₀) δ₁, Rc β ∈ ball (z₀ : ℂ) δ₂ ∧
            E.value (jointArgs β (Rc β)) = 0 ∧
            c / 2 ≤ ‖deriv (fun z => E.value (jointArgs β z)) (Rc β)‖ ∧
            (∀ z ∈ ball (z₀ : ℂ) δ₂, E.value (jointArgs β z) = 0 → z = Rc β) ∧
            jointArgs β (Rc β) ∈ ball C (3 / 2 * Rad) ∧
            (∀ β' : Space m, complexify β' = β → (Rc β).im = 0) := by
  have hR2 : 0 < Rad / 2 := by linarith
  obtain ⟨δ₁, δ₂, hδ₁, hδ₂, hδ₁r, hδ₂r, hroot⟩ :=
    exists_holomorphic_root E.bound (Rad / 2) c E.bound_positive hR2 hc
  refine ⟨δ₁, δ₂, hδ₁, hδ₂, hδ₁r, hδ₂r, ?_⟩
  intro C hroom g₀ z₀ hseed hzero hderiv
  let F : ComplexSpace m → ℂ → ℂ := fun β z => E.value (jointArgs β z)
  have hmem : ∀ β ∈ ball (complexify g₀) (Rad / 2), ∀ z ∈ ball (z₀ : ℂ) (Rad / 2),
      jointArgs β z ∈ ball C (3 / 2 * Rad) := by
    intro β hβ z hz
    have h := jointArgs_mem_ball hseed hR2 hβ hz
    rwa [show Rad + Rad / 2 = 3 / 2 * Rad by ring] at h
  have hdom : ∀ β ∈ ball (complexify g₀) (Rad / 2), ∀ z ∈ ball (z₀ : ℂ) (Rad / 2),
      jointArgs β z ∈ E.domain := fun β hβ z hz =>
    hroom (ball_subset_ball (by linarith) (hmem β hβ z hz))
  have hFan : AnalyticOnNhd ℂ (fun u : ComplexSpace m × ℂ => F u.1 u.2)
      (ball (complexify g₀) (Rad / 2) ×ˢ ball (z₀ : ℂ) (Rad / 2)) := by
    intro u hu
    exact AnalyticAt.comp (f := fun v : ComplexSpace m × ℂ => jointArgs v.1 v.2)
      (E.analytic _ (hdom u.1 hu.1 u.2 hu.2)) (jointArgs_analytic u)
  have hFbd : ∀ β ∈ ball (complexify g₀) (Rad / 2), ∀ z ∈ ball (z₀ : ℂ) (Rad / 2),
      ‖F β z‖ ≤ E.bound := fun β hβ z hz => E.bounded _ (hdom β hβ z hz)
  have hslice : ∀ β ∈ ball (complexify g₀) (Rad / 2),
      AnalyticOnNhd ℂ (F β) (ball (z₀ : ℂ) (Rad / 2)) := by
    intro β hβ z hz
    exact (E.analytic _ (hdom β hβ z hz)).comp
      ((jointArgs_analytic (β, z)).comp (analyticAt_const.prod analyticAt_id))
  have hrealslice : ∀ β' : Space m, complexify β' ∈ ball (complexify g₀) (Rad / 2) →
      ∀ t : ℝ, (t : ℂ) ∈ ball (z₀ : ℂ) (Rad / 2) → (F (complexify β') t).im = 0 := by
    intro β' hβ' t ht
    have h : complexify (Fin.append β' (fun _ : Fin 1 => t)) ∈ E.domain →
        (E.value (complexify (Fin.append β' (fun _ : Fin 1 => t)))).im = 0 :=
      E.real_values (Fin.append β' (fun _ : Fin 1 => t))
    rw [complexify_jointArgs] at h
    exact h (hdom _ hβ' _ ht)
  have hg₀ : complexify g₀ ∈ ball (complexify g₀) (Rad / 2) := mem_ball_self hR2
  have hz₀ : (z₀ : ℂ) ∈ ball (z₀ : ℂ) (Rad / 2) := mem_ball_self hR2
  have hrv : ∀ w : ℝ, E.realValue (Fin.append g₀ (fun _ : Fin 1 => w)) =
      (F (complexify g₀) (w : ℂ)).re := by
    intro w
    show (E.value (complexify (Fin.append g₀ (fun _ : Fin 1 => w)))).re = _
    rw [complexify_jointArgs]
  have hF0 : F (complexify g₀) z₀ = 0 := by
    apply Complex.ext
    · rw [← hrv]; exact hzero
    · exact hrealslice g₀ hg₀ z₀ hz₀
  have hFd : c ≤ ‖deriv (F (complexify g₀)) z₀‖ := by
    have hfun : (fun w : ℝ => E.realValue (Fin.append g₀ (fun _ : Fin 1 => w))) =
        fun t : ℝ => (F (complexify g₀) (t : ℂ)).re := funext hrv
    rw [hfun] at hderiv
    rw [← abs_real_deriv_eq_norm_deriv_local hR2
      ((hslice _ hg₀ _ hz₀).differentiableAt)]
    · exact hderiv
    · intro t ht
      apply hrealslice g₀ hg₀ t
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact ht
  obtain ⟨Rc, hRan, hRspec⟩ := hroot F (complexify g₀) (z₀ : ℂ) hFan hFbd hF0 hFd
  refine ⟨Rc, hRan, fun β hβ => ?_⟩
  obtain ⟨hRb, hRz, hRd, hRu⟩ := hRspec β hβ
  have hβ2 : β ∈ ball (complexify g₀) (Rad / 2) := ball_subset_ball hδ₁r.le hβ
  refine ⟨hRb, hRz, hRd, hRu, hmem β hβ2 _ (ball_subset_ball hδ₂r.le hRb), ?_⟩
  intro β' hβ'
  subst hβ'
  exact holomorphic_root_real_on_reals (hslice _ hβ2) (hrealslice β' hβ2) hRb hδ₂r.le hRz hRu

/-- The root package at a real point with small value and slope `1/4`. -/
theorem box_root_package {m : ℕ} (E : BoundedAnalyticField (m + 1))
    {ρb : ℝ} (hρb : 0 < ρb) :
    ∃ δ₁ δ₂ s₀ : ℝ, 0 < δ₁ ∧ 0 < δ₂ ∧ 0 < s₀ ∧ δ₁ < 2 * ρb ∧ δ₂ < 2 * ρb ∧
      ∀ (C : ComplexSpace (m + 1)), ball C (16 * ρb) ⊆ E.domain → ∀ (g : Space m) (v : ℝ),
      jointArgs (complexify g) (v : ℂ) ∈ ball C ρb →
      1 / 4 ≤ |deriv (fun w : ℝ => E.realValue (Fin.append g (fun _ : Fin 1 => w))) v| →
      |E.realValue (Fin.append g (fun _ : Fin 1 => v))| ≤ s₀ →
      ∃ z₀ : ℝ, |z₀ - v| ≤ 8 * |E.realValue (Fin.append g (fun _ : Fin 1 => v))| ∧
        ∃ Rc : ComplexSpace m → ℂ, AnalyticOnNhd ℂ Rc (ball (complexify g) δ₁) ∧
          (∀ β ∈ ball (complexify g) δ₁, Rc β ∈ ball (z₀ : ℂ) δ₂ ∧
            E.value (jointArgs β (Rc β)) = 0 ∧
            1 / 16 ≤ ‖deriv (fun z => E.value (jointArgs β z)) (Rc β)‖ ∧
            (∀ z ∈ ball (z₀ : ℂ) δ₂, E.value (jointArgs β z) = 0 → z = Rc β) ∧
            jointArgs β (Rc β) ∈ ball C (6 * ρb) ∧
            (∀ β' : Space m, complexify β' = β → (Rc β).im = 0)) ∧
          Rc (complexify g) = (z₀ : ℂ) ∧
          ∀ w : ℝ, |w - z₀| ≤ |v - z₀| →
            jointArgs (complexify g) (w : ℂ) ∈ ball C (8 * ρb) ∧
            1 / 32 ≤ |deriv (fun w : ℝ => E.realValue (Fin.append g (fun _ : Fin 1 => w))) w| := by
  have hB := E.bound_positive
  obtain ⟨δ₁, δ₂, hδ₁, hδ₂, hδ₁r, hδ₂r, hchart0⟩ := exists_real_root_chart_unif E (Rad := 4 * ρb)
    (by positivity) (c := 1 / 8) (by norm_num)
  -- the seed interval
  set s := min ((2 * ρb) / 8) ((1 / 8) / (128 * E.bound / (2 * ρb) ^ 2)) with hsdef
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  set s'' := min ((4 * ρb) / 8) ((1 / 32) / (128 * E.bound / (4 * ρb) ^ 2)) with hs''def
  have hs'' : 0 < s'' := lt_min (by positivity) (by positivity)
  set s₀ := min (s / 16) (s'' / 8) with hs₀def
  have hs₀ : 0 < s₀ := lt_min (by positivity) (by positivity)
  refine ⟨δ₁, δ₂, s₀, hδ₁, hδ₂, hs₀, by linarith, by linarith, fun C hroom g v hv hder hsmall => ?_⟩
  have hchart := hchart0 C (by rw [show 2 * (4 * ρb) = 8 * ρb by ring]; exact
      (ball_subset_ball (by linarith)).trans hroom)
  set f := fun w : ℝ => E.realValue (Fin.append g (fun _ : Fin 1 => w)) with hfdef
  set φ := fun z => E.value (jointArgs (complexify g) z) with hφdef
  have hroom2 : ball C (2 * (2 * ρb)) ⊆ E.domain := (ball_subset_ball (by linarith)).trans hroom
  -- the complex slope at the point
  have hvdom : jointArgs (complexify g) (v : ℂ) ∈ E.domain := hroom (ball_subset_ball (by linarith) hv)
  have hφv : DifferentiableAt ℂ φ (v : ℂ) :=
    ((E.analytic _ hvdom).comp ((jointArgs_analytic (complexify g, (v : ℂ))).comp
      (analyticAt_const.prod analyticAt_id))).differentiableAt
  have hcx : 1 / 4 ≤ ‖deriv φ (v : ℂ)‖ := by
    have h := abs_real_deriv_eq_norm_deriv_local (ρ := ρb) hρb hφv (fun t ht => by
      have htb : jointArgs (complexify g) (t : ℂ) ∈ E.domain := by
        apply hroom
        have := jointArgs_mem_ball hv hρb (mem_ball_self hρb) (by
          rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact ht)
        exact ball_subset_ball (by linarith) this
      have h : complexify (Fin.append g (fun _ : Fin 1 => t)) ∈ E.domain →
          (E.value (complexify (Fin.append g (fun _ : Fin 1 => t)))).im = 0 :=
        E.real_values (Fin.append g (fun _ : Fin 1 => t))
      rw [complexify_jointArgs] at h
      exact h htb)
    rw [← h, ← slice_eq_re]; exact hder
  -- slope on the seed interval
  have hmarg := chart_root_real_deriv_margin E C (Rad := 2 * ρb) (by positivity) hroom2 (c := 1 / 2)
    g v (ball_subset_ball (by linarith) hv) (by linarith) (s := s) (min_le_left _ _) (by
      have h := min_le_right ((2 * ρb) / 8) ((1 / 8) / (128 * E.bound / (2 * ρb) ^ 2))
      rw [le_div_iff₀ (by positivity)] at h
      exact (mul_comm _ _).trans_le (h.trans (by norm_num)))
  have hfs : |f v| < (1 / 8) * s := by
    have : s₀ ≤ s / 16 := min_le_left _ _
    have := hsmall; nlinarith
  obtain ⟨z₀, hz₀, hz₀0, hz₀v⟩ := zero_near_of_margin (f := f) hs (by norm_num : (0 : ℝ) < 1 / 8)
    (fun w hw => slice_hasDerivAt_of_mem E g (hroom2 ((hmarg w (abs_le.mpr ⟨by linarith [hw.1],
      by linarith [hw.2]⟩)).1)))
    (fun w hw => by
      have := (hmarg w (abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩)).2
      linarith) hfs
  have hz₀abs : |z₀ - v| ≤ s := abs_le.mpr ⟨by linarith [hz₀.1], by linarith [hz₀.2]⟩
  have hz₀close : |z₀ - v| ≤ 8 * |f v| := by linarith
  obtain ⟨hz₀mem, hz₀der⟩ := hmarg z₀ hz₀abs
  -- the root chart through the seed
  obtain ⟨Rc, hRcan, hRc⟩ := hchart g z₀ (by
      rw [show 4 * ρb = 2 * (2 * ρb) by ring]; exact hz₀mem)
    (by rw [hfdef] at hz₀0; exact hz₀0) (by linarith)
  have hRc0 : Rc (complexify g) = (z₀ : ℂ) :=
    ((hRc _ (mem_ball_self hδ₁)).2.2.2.1 _ (mem_ball_self hδ₂) (by
      have h := hz₀0
      rw [hfdef, slice_eq_re] at h
      have him : (E.value (jointArgs (complexify g) (z₀ : ℂ))).im = 0 := by
        have h2 : complexify (Fin.append g (fun _ : Fin 1 => z₀)) ∈ E.domain →
            (E.value (complexify (Fin.append g (fun _ : Fin 1 => z₀)))).im = 0 :=
          E.real_values (Fin.append g (fun _ : Fin 1 => z₀))
        rw [complexify_jointArgs] at h2
        exact h2 (hroom2 hz₀mem)
      exact Complex.ext h him)).symm
  refine ⟨z₀, hz₀close, Rc, hRcan, ?_, hRc0, ?_⟩
  · intro β hβ
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hRc β hβ
    refine ⟨h1, h2, by linarith, h4, by
      have : 3 / 2 * (4 * ρb) = 6 * ρb := by ring
      rw [← this]; exact h5, h6⟩
  · -- slope between the point and the zero
    have hm2 := (hRc _ (mem_ball_self hδ₁)).2.2.1
    rw [hRc0] at hm2
    have hmem6 := (hRc _ (mem_ball_self hδ₁)).2.2.2.2.1
    rw [hRc0] at hmem6
    have hm := chart_root_real_deriv_margin E C (Rad := 4 * ρb) (by positivity)
      (by rw [show 2 * (4 * ρb) = 8 * ρb by ring]; exact
        (ball_subset_ball (by linarith)).trans hroom) (c := 1 / 8) g z₀ hmem6 (by linarith)
      (s := s'') (min_le_left _ _) (by
        have h := min_le_right ((4 * ρb) / 8) ((1 / 32) / (128 * E.bound / (4 * ρb) ^ 2))
        rw [le_div_iff₀ (by positivity)] at h
        exact (mul_comm _ _).trans_le (h.trans (by norm_num)))
    intro w hw
    have hvz : |v - z₀| ≤ s'' := by
      have h1 : |v - z₀| = |z₀ - v| := abs_sub_comm _ _
      have h2 : s₀ ≤ s'' / 8 := min_le_right _ _
      rw [h1]; linarith
    obtain ⟨hw1, hw2⟩ := hm w (hw.trans hvz)
    refine ⟨by rw [show 8 * ρb = 2 * (4 * ρb) by ring]; exact hw1, by linarith⟩

#print axioms box_root_package

end Hilbert16.TerminalModels
