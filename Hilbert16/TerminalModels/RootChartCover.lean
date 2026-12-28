import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.LaterFrameRootCore
import Hilbert16.TerminalModels.Pending.HolomorphicRoot
import Hilbert16.TerminalModels.Pending.RootBoxDefinability
import Hilbert16.TerminalModels.RescaledRootFields
import Hilbert16.TerminalModels.RootDerivBounds
import Hilbert16.TerminalModels.RootShellLower
/-! # Holomorphic root charts seeded at realized roots

At a realized point of a prepared simple-root box, the factor vanishes at the
root with the derivative margin, inside the analytic room. The holomorphic
root package gives a root chart in the joint ordinary and profile arguments
on a ball of uniform radius. It is real on real arguments (Schwarz
reflection and uniqueness), and wherever the state is near the chart root,
the chart root is the actual root (Rolle on the monotone state interval).
Source: 09-subdivision.tex:370–378.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision ComplexConjugate
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Conjugation maps a disk about a real center to itself. -/
theorem conj_mem_ball_real {z₀ : ℝ} {R : ℝ} {w : ℂ} (hw : w ∈ ball (z₀ : ℂ) R) :
    conj w ∈ ball (z₀ : ℂ) R := by
  rw [mem_ball, dist_eq_norm] at hw ⊢
  have e : conj w - (z₀ : ℂ) = conj (w - (z₀ : ℂ)) := by
    rw [map_sub, Complex.conj_ofReal]
  rw [e, Complex.norm_conj]
  exact hw

/-- A holomorphic function on a disk about a real center that is real on the
reals commutes with conjugation (Schwarz reflection). -/
theorem holomorphic_conj_symm_of_real_on_reals {F : ℂ → ℂ} {z₀ : ℝ} {R : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball (z₀ : ℂ) R))
    (hreal : ∀ t : ℝ, (t : ℂ) ∈ ball (z₀ : ℂ) R → (F t).im = 0) :
    ∀ w ∈ ball (z₀ : ℂ) R, F (conj w) = conj (F w) := by
  have hg : AnalyticOnNhd ℂ (fun w => conj (F (conj w))) (ball (z₀ : ℂ) R) := by
    have hd : DifferentiableOn ℂ (fun w => conj (F (conj w))) (ball (z₀ : ℂ) R) := by
      intro w hw
      have h1 := (hF _ (conj_mem_ball_real hw)).differentiableAt.hasDerivAt.conj_conj
      rw [Complex.conj_conj] at h1
      exact h1.differentiableAt.differentiableWithinAt
    exact hd.analyticOnNhd isOpen_ball
  intro w hw
  have hR : 0 < R := pos_of_mem_ball hw
  have heq : EqOn F (fun w => conj (F (conj w))) (ball (z₀ : ℂ) R) := by
    apply hF.eqOn_of_preconnected_of_frequently_eq hg (convex_ball _ _).isPreconnected
      (mem_ball_self hR)
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    have hpos : 0 < min ε R / 2 := by positivity
    set t : ℝ := z₀ + min ε R / 2 with ht
    have hdist : dist (t : ℂ) (z₀ : ℂ) = min ε R / 2 := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ht,
        add_sub_cancel_left, abs_of_pos hpos]
    have htR : (t : ℂ) ∈ ball (z₀ : ℂ) R := by
      rw [mem_ball, hdist]
      linarith [min_le_right ε R]
    refine ⟨t, hsub ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, hdist]
      linarith [min_le_left ε R]
    · intro h
      have h' : (t : ℂ) = z₀ := h
      have := congrArg Complex.re h'
      simp only [Complex.ofReal_re] at this
      linarith
    · show F t = conj (F (conj (t : ℂ)))
      rw [Complex.conj_ofReal]
      apply Complex.ext
      · simp
      · simp [hreal t htR]
  have := heq (conj_mem_ball_real hw)
  simp only [Complex.conj_conj] at this
  exact this

/-- A zero that is unique in a disk about a real center, for a holomorphic
function real on the reals, is real: its conjugate is another zero there. -/
theorem holomorphic_root_real_on_reals {F : ℂ → ℂ} {z₀ : ℝ} {R δ₂ : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball (z₀ : ℂ) R))
    (hreal : ∀ t : ℝ, (t : ℂ) ∈ ball (z₀ : ℂ) R → (F t).im = 0)
    {w : ℂ} (hw : w ∈ ball (z₀ : ℂ) δ₂) (hδ : δ₂ ≤ R)
    (hzero : F w = 0) (huniq : ∀ z ∈ ball (z₀ : ℂ) δ₂, F z = 0 → z = w) :
    w.im = 0 := by
  have hcw : conj w ∈ ball (z₀ : ℂ) δ₂ := conj_mem_ball_real hw
  have hsym := holomorphic_conj_symm_of_real_on_reals hF hreal w (ball_subset_ball hδ hw)
  have hzero' : F (conj w) = 0 := by rw [hsym, hzero, map_zero]
  have heq := huniq _ hcw hzero'
  have him := congrArg Complex.im heq
  rw [Complex.conj_im] at him
  linarith

/-- The real slice of a holomorphic function that is real on real points near
`w₀` has real derivative of the same size as the complex derivative. -/
theorem abs_real_deriv_eq_norm_deriv_local {φ : ℂ → ℂ} {w₀ ρ : ℝ} (hρ : 0 < ρ)
    (hφ : DifferentiableAt ℂ φ (w₀ : ℂ))
    (hre : ∀ t : ℝ, |t - w₀| < ρ → (φ (t : ℂ)).im = 0) :
    |deriv (fun t : ℝ => (φ (t : ℂ)).re) w₀| = ‖deriv φ (w₀ : ℂ)‖ := by
  have hD : HasDerivAt φ (deriv φ (w₀ : ℂ)) (w₀ : ℂ) := hφ.hasDerivAt
  have h1 : HasDerivAt (fun y : ℝ => φ (y : ℂ)) (deriv φ (w₀ : ℂ)) w₀ :=
    hD.comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => (φ (y : ℂ)).re) ((deriv φ (w₀ : ℂ)).re) w₀ :=
    hD.real_of_complex
  have h3 : HasDerivAt (fun y : ℝ => (((φ (y : ℂ)).re : ℝ) : ℂ))
      ((deriv φ (w₀ : ℂ)).re) w₀ := h2.ofReal_comp
  have hev : (fun y : ℝ => (((φ (y : ℂ)).re : ℝ) : ℂ)) =ᶠ[nhds w₀]
      (fun y : ℝ => φ (y : ℂ)) := by
    have hball : Metric.ball w₀ ρ ∈ nhds w₀ := Metric.ball_mem_nhds _ hρ
    filter_upwards [hball] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact (hre y hy).symm)
  have h3' := h3.congr_of_eventuallyEq hev.symm
  have huniq := h1.unique h3'
  rw [h2.deriv]
  conv_rhs => rw [huniq]
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- The joint arguments: base arguments followed by the state. -/
def jointArgs {m : ℕ} (β : ComplexSpace m) (z : ℂ) : ComplexSpace (m + 1) :=
  Fin.append β (fun _ : Fin 1 => z)

theorem complexify_jointArgs {m : ℕ} (β : Space m) (z : ℝ) :
    complexify (Fin.append β (fun _ : Fin 1 => z)) = jointArgs (complexify β) (z : ℂ) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [jointArgs, complexify, Fin.append_left]
  · simp [jointArgs, complexify, Fin.append_right]

theorem complexify_append {k n : ℕ} (u : Space k) (v : Space n) :
    complexify (Fin.append u v) = Fin.append (complexify u) (complexify v) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [complexify, Fin.append_left]
  · simp [complexify, Fin.append_right]

theorem jointArgs_sub {m : ℕ} (β β' : ComplexSpace m) (z z' : ℂ) :
    jointArgs β z - jointArgs β' z' = jointArgs (β - β') (z - z') := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [jointArgs, Fin.append_left]
  · simp [jointArgs, Fin.append_right]

theorem norm_jointArgs_lt {m : ℕ} (β : ComplexSpace m) (z : ℂ) {M : ℝ} (hM : 0 < M)
    (hβ : ‖β‖ < M) (hz : ‖z‖ < M) : ‖jointArgs β z‖ < M := by
  refine (pi_norm_lt_iff hM).2 fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa [jointArgs, Fin.append_left] using (norm_le_pi_norm β i).trans_lt hβ
  · simpa [jointArgs, Fin.append_right] using hz

theorem jointArgs_analytic {m : ℕ} (u : ComplexSpace m × ℂ) :
    AnalyticAt ℂ (fun v : ComplexSpace m × ℂ => jointArgs v.1 v.2) u := by
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have h : AnalyticAt ℂ (fun v : ComplexSpace m × ℂ => v.1 i) u :=
      ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt u.1).comp analyticAt_fst
    simpa [jointArgs, Fin.append_left] using h
  · simpa [jointArgs, Fin.append_right] using (analyticAt_snd (𝕜 := ℂ) (p := u))

/-- Joint arguments near a point of the room ball stay in the larger ball. -/
theorem jointArgs_mem_ball {m : ℕ} {C : ComplexSpace (m + 1)} {Rad s : ℝ}
    {β₀ : ComplexSpace m} {z₀ : ℂ} (h₀ : jointArgs β₀ z₀ ∈ ball C Rad) (hs : 0 < s)
    {β : ComplexSpace m} {z : ℂ} (hβ : β ∈ ball β₀ s) (hz : z ∈ ball z₀ s) :
    jointArgs β z ∈ ball C (Rad + s) := by
  rw [mem_ball, dist_eq_norm] at h₀ hβ hz ⊢
  have hd : ‖jointArgs β z - jointArgs β₀ z₀‖ < s := by
    rw [jointArgs_sub]
    exact norm_jointArgs_lt _ _ hs hβ hz
  calc ‖jointArgs β z - C‖ ≤ ‖jointArgs β z - jointArgs β₀ z₀‖ + ‖jointArgs β₀ z₀ - C‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]; exact dist_triangle _ _ _
    _ < s + Rad := add_lt_add hd h₀
    _ = Rad + s := add_comm _ _

/-- A real root chart of a bounded analytic field in the joint base
arguments, seeded at a real zero with derivative margin in the room ball. The
radii depend only on the bound, the room and the margin. -/
theorem exists_real_root_chart {m : ℕ} (E : BoundedAnalyticField (m + 1))
    (C : ComplexSpace (m + 1)) {Rad : ℝ} (hRad : 0 < Rad)
    (hroom : ball C (2 * Rad) ⊆ E.domain) {c : ℝ} (hc : 0 < c) :
    ∃ δ₁ δ₂ : ℝ, 0 < δ₁ ∧ 0 < δ₂ ∧ δ₁ < Rad / 2 ∧ δ₂ < Rad / 2 ∧
      ∀ (g₀ : Space m) (z₀ : ℝ), jointArgs (complexify g₀) (z₀ : ℂ) ∈ ball C Rad →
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
  intro g₀ z₀ hseed hzero hderiv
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

/-- Two zeros of a real function joined through a common point by intervals
on which its derivative never vanishes coincide (Rolle). -/
theorem eq_of_zeros_of_deriv_ne {f : ℝ → ℝ} {ρ ρ' z : ℝ}
    (hcont : ContinuousOn f (uIcc ρ z ∪ uIcc z ρ'))
    (hd : ∀ w ∈ uIcc ρ z ∪ uIcc z ρ', deriv f w ≠ 0)
    (h0 : f ρ = 0) (h0' : f ρ' = 0) : ρ = ρ' := by
  by_contra hne
  have hsub : uIcc ρ ρ' ⊆ uIcc ρ z ∪ uIcc z ρ' := uIcc_subset_uIcc_union_uIcc
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hI : Icc ρ ρ' ⊆ uIcc ρ z ∪ uIcc z ρ' := by
      rw [← uIcc_of_le hlt.le]; exact hsub
    obtain ⟨w, hw, hw0⟩ := exists_deriv_eq_zero hlt (hcont.mono hI) (h0.trans h0'.symm)
    exact hd w (hI (Ioo_subset_Icc_self hw)) hw0
  · have hI : Icc ρ' ρ ⊆ uIcc ρ z ∪ uIcc z ρ' := by
      rw [← uIcc_of_ge hgt.le]; exact hsub
    obtain ⟨w, hw, hw0⟩ := exists_deriv_eq_zero hgt (hcont.mono hI) (h0'.trans h0.symm)
    exact hd w (hI (Ioo_subset_Icc_self hw)) hw0

/-- Near a chart root inside the room, the real slice keeps a quarter of the
complex root margin. -/
theorem chart_root_real_deriv_margin {m : ℕ} (E : BoundedAnalyticField (m + 1))
    (C : ComplexSpace (m + 1)) {Rad : ℝ} (hRad : 0 < Rad)
    (hroom : ball C (2 * Rad) ⊆ E.domain) {c : ℝ} (g : Space m) (ρR : ℝ)
    (hmem : jointArgs (complexify g) (ρR : ℂ) ∈ ball C (3 / 2 * Rad))
    (hm : c / 2 ≤ ‖deriv (fun z => E.value (jointArgs (complexify g) z)) (ρR : ℂ)‖)
    {s : ℝ} (hs : s ≤ Rad / 8) (hsl : 128 * E.bound / Rad ^ 2 * s ≤ c / 4) :
    ∀ w : ℝ, |w - ρR| ≤ s →
      jointArgs (complexify g) (w : ℂ) ∈ ball C (2 * Rad) ∧
      c / 4 ≤ |deriv (fun w : ℝ => E.realValue (Fin.append g (fun _ : Fin 1 => w))) w| := by
  have hR2 : 0 < Rad / 2 := by linarith
  let φ : ℂ → ℂ := fun z => E.value (jointArgs (complexify g) z)
  have hin : ∀ z ∈ ball (ρR : ℂ) (Rad / 2), jointArgs (complexify g) z ∈ ball C (2 * Rad) := by
    intro z hz
    have h := jointArgs_mem_ball hmem hR2 (mem_ball_self hR2) hz
    rwa [show 3 / 2 * Rad + Rad / 2 = 2 * Rad by ring] at h
  have hφan : AnalyticOnNhd ℂ φ (ball (ρR : ℂ) (Rad / 2)) := by
    intro z hz
    exact (E.analytic _ (hroom (hin z hz))).comp
      ((jointArgs_analytic (complexify g, z)).comp (analyticAt_const.prod analyticAt_id))
  have hφbd : ∀ z ∈ ball (ρR : ℂ) (Rad / 2), ‖φ z‖ ≤ E.bound :=
    fun z hz => E.bounded _ (hroom (hin z hz))
  have hlip := deriv_lipschitz_of_bounded hR2 hφan hφbd
  intro w hw
  have hwc : (w : ℂ) ∈ closedBall (ρR : ℂ) (Rad / 2 / 4) := by
    rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    linarith
  have hwb : (w : ℂ) ∈ ball (ρR : ℂ) (Rad / 2) :=
    ball_subset_ball (by linarith) (closedBall_subset_ball (by linarith) hwc)
  refine ⟨hin _ hwb, ?_⟩
  have hρc : (ρR : ℂ) ∈ closedBall (ρR : ℂ) (Rad / 2 / 4) := mem_closedBall_self (by linarith)
  have hl := hlip _ hwc _ hρc
  have hdist : ‖(w : ℂ) - (ρR : ℂ)‖ ≤ s := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hw
  have hcoef : 32 * E.bound / (Rad / 2) ^ 2 = 128 * E.bound / Rad ^ 2 := by
    field_simp; ring
  rw [hcoef] at hl
  have hB : 0 ≤ 128 * E.bound / Rad ^ 2 := by
    have := E.bound_positive; positivity
  have hl' : ‖deriv φ (w : ℂ) - deriv φ (ρR : ℂ)‖ ≤ c / 4 :=
    hl.trans ((mul_le_mul_of_nonneg_left hdist hB).trans hsl)
  have hmarg : c / 4 ≤ ‖deriv φ (w : ℂ)‖ := by
    have := norm_sub_norm_le (deriv φ (ρR : ℂ)) (deriv φ (w : ℂ))
    rw [norm_sub_rev] at hl'
    linarith
  have hfun : (fun w : ℝ => E.realValue (Fin.append g (fun _ : Fin 1 => w))) =
      fun t : ℝ => (φ (t : ℂ)).re := by
    funext t
    show (E.value (complexify (Fin.append g (fun _ : Fin 1 => t)))).re = _
    rw [complexify_jointArgs]
  rw [hfun, abs_real_deriv_eq_norm_deriv_local (ρ := Rad / 4) (by linarith)
    (hφan _ hwb).differentiableAt]
  · exact hmarg
  · intro t ht
    have htb : (t : ℂ) ∈ ball (ρR : ℂ) (Rad / 2) := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have := abs_sub_le t w ρR
      linarith
    have h : complexify (Fin.append g (fun _ : Fin 1 => t)) ∈ E.domain →
        (E.value (complexify (Fin.append g (fun _ : Fin 1 => t)))).im = 0 :=
      E.real_values (Fin.append g (fun _ : Fin 1 => t))
    rw [complexify_jointArgs] at h
    exact h (hroom (hin _ htb))

/-- A bounded set of seeds has a finite subfamily of seeds whose images are
`ε`-dense in the image. -/
theorem exists_finite_seed_cover {ι E : Type*} [PseudoMetricSpace E] (S : Set ι)
    (φ : ι → E) (hS : TotallyBounded (φ '' S)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (s : Fin n → ι), (∀ i, s i ∈ S) ∧ ∀ x ∈ S, ∃ i, dist (φ x) (φ (s i)) < ε := by
  classical
  obtain ⟨t, htS, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded hS ε hε
  letI : Fintype t := htf.fintype
  let e := Fintype.equivFin t
  have hpre : ∀ y : t, ∃ x ∈ S, φ x = y := fun y => htS y.2
  choose pre hpreS hpreφ using hpre
  refine ⟨Fintype.card t, fun i => pre (e.symm i), fun i => hpreS _, fun x hx => ?_⟩
  have hmem := hcov (mem_image_of_mem φ hx)
  rw [mem_iUnion₂] at hmem
  obtain ⟨y, hy, hball⟩ := hmem
  refine ⟨e ⟨y, hy⟩, ?_⟩
  show dist (φ x) (φ (pre (e.symm (e ⟨y, hy⟩)))) < ε
  rw [Equiv.symm_apply_apply, hpreφ]
  exact hball

theorem norm_le_norm_jointArgs {m : ℕ} (β : ComplexSpace m) (z : ℂ) :
    ‖β‖ ≤ ‖jointArgs β z‖ ∧ ‖z‖ ≤ ‖jointArgs β z‖ := by
  constructor
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have h := norm_le_pi_norm (jointArgs β z) (Fin.castAdd 1 i)
    simpa [jointArgs, Fin.append_left] using h
  · have h := norm_le_pi_norm (jointArgs β z) (Fin.natAdd m 0)
    simpa [jointArgs, Fin.append_right] using h

/-- In a prepared root box the factor is at least half the margin times the
distance of the state from the root (mean value bound on the state room). -/
theorem prepared_root_state_dist {P : ScalarIdentityPiece A} {ε : ℝ}
    (R : PreparedRootBox P ε) (x : Space (a + 2)) (hx : x ∈ P.region) :
    R.margin / 2 * |(P.coordinate x).2 - R.root (fun i => x (Fin.castAdd 2 i))
        (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)| ≤
      |R.box.factor.value (fun i => x (Fin.castAdd 2 i))
        (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)
        (P.coordinate x).2| := by
  set p := fun i => x (Fin.castAdd 2 i)
  set X := R.box.profiles.value p (P.coordinate x).1 1
  have hseg := R.stateRoom x hx
  have hmem : ∀ w ∈ uIcc (R.root p X) (P.coordinate x).2,
      complexify (R.box.factor.arguments p X w) ∈ R.box.factor.field.domain := fun w hw =>
    R.box.factor.larger_room
      (ball_subset_ball (by linarith [R.box.factor.radius_positive]) (hseg w hw).1)
  have hcont := factor_value_continuousOn_state R.box.factor.field (R.box.factor.ordinary p) X
    hmem
  have hdiff := (factor_value_differentiableOn_state R.box.factor.field
    (R.box.factor.ordinary p) X hmem).mono interior_subset
  have hb := mvt_abs_lower_bound hcont hdiff (fun w hw => (hseg w (interior_subset hw)).2)
  have hz : R.box.factor.value p X (R.root p X) = 0 := (R.bounds x hx).1
  have hz' : R.box.factor.field.realValue (Fin.append (Fin.append (R.box.factor.ordinary p) X)
      (fun _ : Fin 1 => R.root p X)) = 0 := hz
  rw [hz', sub_zero] at hb
  exact hb

/-- Where the state is within the margin radius of a real chart root of the
factor at the realized base arguments, the actual root is that chart root
(Rolle on the root-to-state interval and the margin interval). -/
theorem prepared_root_eq_chart {P : ScalarIdentityPiece A} {ε : ℝ}
    (R : PreparedRootBox P ε) (x : Space (a + 2)) (hx : x ∈ P.region) (ζ : ℂ)
    (hreal : ζ.im = 0)
    (hzero : R.box.factor.field.value (jointArgs (complexify (boxBaseArgs R.box x)) ζ) = 0)
    (hmem : jointArgs (complexify (boxBaseArgs R.box x)) ζ ∈
      ball R.box.factor.center (3 / 2 * R.box.factor.radius))
    (hm : R.margin / 2 ≤ ‖deriv (fun z => R.box.factor.field.value
      (jointArgs (complexify (boxBaseArgs R.box x)) z)) ζ‖)
    {s : ℝ} (hs : s ≤ R.box.factor.radius / 8)
    (hsl : 128 * R.box.factor.field.bound / R.box.factor.radius ^ 2 * s ≤ R.margin / 4)
    (hclose : |(P.coordinate x).2 - ζ.re| ≤ s) :
    R.root (fun i => x (Fin.castAdd 2 i))
      (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1) = ζ.re := by
  set p := fun i => x (Fin.castAdd 2 i)
  set X := R.box.profiles.value p (P.coordinate x).1 1
  set E := R.box.factor.field
  have hRad := R.box.factor.radius_positive
  have hζ : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im, hreal])
  rw [hζ] at hzero hmem hm
  have hmarg := chart_root_real_deriv_margin E R.box.factor.center hRad
    R.box.factor.larger_room (boxBaseArgs R.box x) ζ.re hmem hm hs hsl
  have hseg := R.stateRoom x hx
  have hdom : ∀ w ∈ uIcc (R.root p X) (P.coordinate x).2 ∪ uIcc (P.coordinate x).2 ζ.re,
      complexify (Fin.append (Fin.append (R.box.factor.ordinary p) X) (fun _ : Fin 1 => w)) ∈
        E.domain := by
    intro w hw
    rcases hw with hw | hw
    · exact R.box.factor.larger_room (ball_subset_ball (by linarith) (hseg w hw).1)
    · have hwd : |w - ζ.re| ≤ s := by
        rw [abs_sub_comm]
        exact (abs_sub_right_of_mem_uIcc hw).trans (by rw [abs_sub_comm]; exact hclose)
      have h := (hmarg w hwd).1
      have e : complexify (Fin.append (Fin.append (R.box.factor.ordinary p) X)
          (fun _ : Fin 1 => w)) = jointArgs (complexify (boxBaseArgs R.box x)) (w : ℂ) :=
        complexify_jointArgs _ w
      rw [e]
      exact R.box.factor.larger_room h
  refine eq_of_zeros_of_deriv_ne (f := R.box.factor.value p X)
    (factor_value_continuousOn_state E (R.box.factor.ordinary p) X hdom) ?_
    (R.bounds x hx).1 ?_
  · intro w hw
    rcases hw with hw | hw
    · have h := (hseg w hw).2
      intro h0
      rw [h0, abs_zero] at h
      linarith [R.margin_positive]
    · have hwd : |w - ζ.re| ≤ s := by
        rw [abs_sub_comm]
        exact (abs_sub_right_of_mem_uIcc hw).trans (by rw [abs_sub_comm]; exact hclose)
      have h := (hmarg w hwd).2
      intro h0
      have h0' : deriv (fun w : ℝ => E.realValue (Fin.append (boxBaseArgs R.box x)
          (fun _ : Fin 1 => w))) w = 0 := h0
      rw [h0', abs_zero] at h
      linarith [R.margin_positive]
  · show (E.value (complexify (Fin.append (boxBaseArgs R.box x)
      (fun _ : Fin 1 => ζ.re)))).re = 0
    rw [complexify_jointArgs, hzero, Complex.zero_re]

end Hilbert16.TerminalModels
