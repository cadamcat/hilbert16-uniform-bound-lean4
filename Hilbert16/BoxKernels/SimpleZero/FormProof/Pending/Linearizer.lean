import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearizer.Defs
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearizer.Pending.LinearizerReal
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearizer.Pending.ScaledIntegralAnalytic
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearizer.Pending.ScaledIntegralDeriv
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearizer.Pending.StateDerivAnalytic
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearizer.Pending.StateDerivBound
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearizer.Pending.TaylorTwo
/-!
# Uniform linearization step: `exists_linearizer`

The linearizer `ψ = (z - c) exp(-G)` of `Linearizer/Defs.lean` on a state
tube whose radius depends only on the bound, the radius and the margin.
Source: 10-terminal.tex:207–218.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric

section Aux

variable {k r : ℕ}

private theorem lin_baseBoxC_isOpen (ω : ComplexSpace k) (ρ : ℝ) :
    IsOpen (baseBoxC (r := r) ω ρ) := by
  have h1 : Continuous (argOrdC : ComplexSpace (k + r + 1) → ComplexSpace k) :=
    continuous_pi fun i => continuous_apply _
  have h2 : Continuous (argProfC : ComplexSpace (k + r + 1) → ComplexSpace r) :=
    continuous_pi fun j => continuous_apply _
  exact (isOpen_lt (continuous_norm.comp (h1.sub continuous_const)) continuous_const).inter
    (isOpen_lt (continuous_norm.comp h2) continuous_const)

private theorem analyticAt_setStateC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ComplexSpace (k + r + 1)} {ζ : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x)
    (hζ : AnalyticAt ℂ ζ x) : AnalyticAt ℂ (fun y => setStateC (f y) (ζ y)) x := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  by_cases hi : i = Fin.last _
  · subst hi
    simpa only [setStateC, Function.update_self] using hζ
  · simp only [setStateC, Function.update_of_ne hi]
    exact (analyticAt_pi_iff.mp hf) i

private theorem analyticAt_fin_init {n : ℕ} (y : ComplexSpace (n + 1)) :
    AnalyticAt ℂ (fun y : ComplexSpace (n + 1) => (Fin.init y : ComplexSpace n)) y :=
  analyticAt_pi_iff.mpr fun i => (ContinuousLinearMap.proj (R := ℂ)
    (φ := fun _ : Fin (n + 1) => ℂ) (Fin.castSucc i)).analyticAt y

private theorem analyticAt_fin_snoc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    {f : E → ComplexSpace n} {v : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (hv : AnalyticAt ℂ v x) :
    AnalyticAt ℂ (fun y => (Fin.snoc (α := fun _ => ℂ) (f y) (v y) : ComplexSpace (n + 1))) x := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using hv
  · simpa only [Fin.snoc_castSucc] using (analyticAt_pi_iff.mp hf) j

end Aux

/-- Step 3: the linearizer `ψ = (z - c) exp(-G)`, `G(u) = u ∫₀¹ (q₁/q)(tu) dt`,
`q(u) = b + u q₁(u)`, `q₁(u) = ∫₀¹ (1 - t) g_zz(c + tu) dt`, on a state tube of
radius `ρc` around the root: `ψ_z g = b ψ`, `|ψ_z - 1| ≤ 1/2`, `|ψ| ≤ C |z - c|`.
Source: 10-terminal.tex:207–218. -/
theorem exists_linearizer (D : ℕ) (M₀ ρ m ρa : ℝ) (hM₀ : 0 < M₀) (hρ : 0 < ρ) (hm : 0 < m)
    (hρa : 0 < ρa) :
    ∃ ρc C : ℝ, 0 < ρc ∧ 1 ≤ C ∧
      ∀ (k r : ℕ), k + r + 1 ≤ D → ∀ (E : BoundedAnalyticField (k + r + 1)), E.bound ≤ M₀ →
      ∀ (ω₀ : Space k) (ζ₀ : ℝ), polyC (complexify ω₀) (ζ₀ : ℂ) ρ ⊆ E.domain →
      ρa ≤ ρ / 8 → ∀ (root : ComplexSpace (k + r + 1) → ℂ),
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → root w = root w') →
        AnalyticOnNhd ℂ root (baseBoxC (complexify ω₀) ρa) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρa, E.value (setStateC w (root w)) = 0) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρa, ‖root w - ζ₀‖ ≤ ρ / 8) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρa, m / 2 ≤ ‖stateDeriv E.value (setStateC w (root w))‖) →
        (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρa →
          (root (complexify x)).im = 0) →
        ∃ lin : ComplexSpace (k + r + 1) → ℂ,
          AnalyticOnNhd ℂ lin {w | w ∈ baseBoxC (complexify ω₀) ρa ∧
            ‖w (Fin.last _) - root w‖ < ρc} ∧
          (∀ w, w ∈ baseBoxC (complexify ω₀) ρa → ‖w (Fin.last _) - root w‖ < ρc →
            stateDeriv lin w * E.value w = stateDeriv E.value (setStateC w (root w)) * lin w ∧
            ‖stateDeriv lin w - 1‖ ≤ 1 / 2 ∧
            ‖lin w‖ ≤ C * ‖w (Fin.last _) - root w‖) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρa, lin (setStateC w (root w)) = 0) ∧
          (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρa →
            ‖complexify x (Fin.last _) - root (complexify x)‖ < ρc →
            (lin (complexify x)).im = 0) := by
  set K₁ : ℝ := 64 * M₀ / ρ ^ 2 with hK₁def
  have hK₁ : 0 < K₁ := by positivity
  set ρc : ℝ := min (ρ / 8) (m / (64 * K₁)) with hρcdef
  have hρc : 0 < ρc := lt_min (by positivity) (by positivity)
  have hρc8 : ρc ≤ ρ / 8 := min_le_left _ _
  have hρcK : ρc * K₁ ≤ m / 64 := by
    have h := min_le_right (ρ / 8) (m / (64 * K₁))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  refine ⟨ρc, 2, hρc, by norm_num, ?_⟩
  intro k r _hk E hE ω₀ ζ₀ hpoly hρa8 c hread han hzero hnear hmarg hreal
  set g := E.value with hg
  set B := baseBoxC (r := r) (complexify ω₀) ρa with hBdef
  have hBo : IsOpen B := lin_baseBoxC_isOpen _ _
  have hcs : ∀ w ζ, c (setStateC w ζ) = c w := fun w ζ =>
    hread _ _ (argOrdC_setStateC w ζ) (argProfC_setStateC w ζ)
  -- points of the state tube lie in three quarters of the polydisc
  have hpt : ∀ w ∈ B, ∀ v : ℂ, ‖v‖ ≤ ρ / 8 →
      setStateC w (c w + v) ∈ polyC (complexify ω₀) (ζ₀ : ℂ) (3 * ρ / 4) := by
    intro w hw v hv
    refine ⟨?_, ?_, ?_⟩
    · rw [argOrdC_setStateC]; linarith [hw.1]
    · rw [argProfC_setStateC]; linarith [hw.2]
    · rw [setStateC_last]
      calc ‖c w + v - ζ₀‖ ≤ ‖c w - ζ₀‖ + ‖v‖ := by
            rw [show c w + v - ζ₀ = (c w - ζ₀) + v by ring]; exact norm_add_le _ _
        _ ≤ ρ / 8 + ρ / 8 := add_le_add (hnear w hw) hv
        _ < 3 * ρ / 4 := by linarith
  have hpoly34 : polyC (r := r) (complexify ω₀) (ζ₀ : ℂ) (3 * ρ / 4) ⊆ E.domain := fun w hw =>
    hpoly ⟨hw.1.trans (by linarith), hw.2.1.trans (by linarith), hw.2.2.trans (by linarith)⟩
  have hdom : ∀ w ∈ B, ∀ v : ℂ, ‖v‖ ≤ ρ / 8 → setStateC w (c w + v) ∈ E.domain :=
    fun w hw v hv => hpoly34 (hpt w hw v hv)
  -- analyticity of the state derivatives
  have hg1 : AnalyticOnNhd ℂ (stateDeriv g) E.domain :=
    analyticOnNhd_stateDeriv E.domain_open E.analytic
  have hg2 : AnalyticOnNhd ℂ (stateDeriv (stateDeriv g)) E.domain :=
    analyticOnNhd_stateDeriv E.domain_open hg1
  -- bounds
  have hg2b : ∀ w ∈ B, ∀ v : ℂ, ‖v‖ ≤ ρ / 8 →
      ‖stateDeriv (stateDeriv g) (setStateC w (c w + v))‖ ≤ K₁ := by
    intro w hw v hv
    refine (stateDeriv_two_bound E ω₀ ζ₀ hρ hpoly (hpt w hw v hv)).trans ?_
    rw [hK₁def]; gcongr
  have hq1b : ∀ w ∈ B, ∀ v : ℂ, ‖v‖ ≤ ρ / 8 → ‖taylorQ1 g c w v‖ ≤ K₁ := by
    intro w hw v hv
    unfold taylorQ1
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := K₁) (f := fun t : ℝ => ((1 - t : ℝ) : ℂ) *
        stateDeriv (stateDeriv g) (setStateC w (c w + (t : ℂ) * v))) ?_
    · simpa using h
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
    have htv : ‖(t : ℂ) * v‖ ≤ ρ / 8 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      nlinarith [norm_nonneg v, ht.2]
    have := hg2b w hw _ htv
    nlinarith [norm_nonneg (stateDeriv (stateDeriv g) (setStateC w (c w + (t : ℂ) * v))), ht.1]
  have hqb : ∀ w ∈ B, ∀ v : ℂ, ‖v‖ < ρc →
      ‖taylorQ g c w v - stateDeriv g (setStateC w (c w))‖ ≤ m / 64 ∧
        m / 4 ≤ ‖taylorQ g c w v‖ := by
    intro w hw v hv
    have h1 : ‖taylorQ g c w v - stateDeriv g (setStateC w (c w))‖ ≤ m / 64 := by
      unfold taylorQ
      rw [add_sub_cancel_left, norm_mul]
      have := hq1b w hw v (hv.le.trans hρc8)
      calc ‖v‖ * ‖taylorQ1 g c w v‖ ≤ ρc * K₁ :=
            mul_le_mul hv.le this (norm_nonneg _) hρc.le
        _ ≤ m / 64 := hρcK
    refine ⟨h1, ?_⟩
    have h2 := hmarg w hw
    have h3 := norm_sub_norm_le (stateDeriv g (setStateC w (c w))) (taylorQ g c w v)
    rw [norm_sub_rev] at h3
    linarith
  -- packed analyticity
  set Ω₈ : Set (ComplexSpace (k + r + 1 + 1)) :=
    {y | Fin.init y ∈ B ∧ ‖y (Fin.last _)‖ < ρ / 8} with hΩ₈
  set Ωc : Set (ComplexSpace (k + r + 1 + 1)) :=
    {y | Fin.init y ∈ B ∧ ‖y (Fin.last _)‖ < ρc} with hΩc
  have hΩc8 : Ωc ⊆ Ω₈ := fun y hy => ⟨hy.1, hy.2.trans_le hρc8⟩
  have hπ : ∀ y ∈ Ω₈, AnalyticAt ℂ (fun y : ComplexSpace (k + r + 1 + 1) =>
      setStateC (Fin.init y) (c (Fin.init y) + y (Fin.last _))) y := by
    intro y hy
    refine analyticAt_setStateC (analyticAt_fin_init y) ?_
    exact ((han _ hy.1).comp (analyticAt_fin_init y)).add
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + r + 1 + 1) => ℂ)
        (Fin.last _)).analyticAt y)
  have hΦ₂ : AnalyticOnNhd ℂ (fun y : ComplexSpace (k + r + 1 + 1) =>
      stateDeriv (stateDeriv g) (setStateC (Fin.init y) (c (Fin.init y) + y (Fin.last _)))) Ω₈ :=
    fun y hy => AnalyticAt.comp (f := fun y : ComplexSpace (k + r + 1 + 1) =>
      setStateC (Fin.init y) (c (Fin.init y) + y (Fin.last _))) (hg2 _ (hdom _ hy.1 _ hy.2.le))
      (hπ y hy)
  have hq1P : AnalyticOnNhd ℂ (fun y : ComplexSpace (k + r + 1 + 1) =>
      taylorQ1 g c (Fin.init y) (y (Fin.last _))) Ω₈ := by
    have h := analyticOnNhd_scaled_integral hBo (R := ρ / 8)
      (κ := fun t : ℝ => ((1 - t : ℝ) : ℂ)) (by fun_prop) hΦ₂
    have e : (fun y : ComplexSpace (k + r + 1 + 1) => taylorQ1 g c (Fin.init y) (y (Fin.last _))) =
        fun y => ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) *
          stateDeriv (stateDeriv g) (setStateC
            (Fin.init (Fin.snoc (α := fun _ => ℂ) (Fin.init y) ((t : ℂ) * y (Fin.last _))))
            (c (Fin.init (Fin.snoc (α := fun _ => ℂ) (Fin.init y) ((t : ℂ) * y (Fin.last _)))) +
              (Fin.snoc (α := fun _ => ℂ) (Fin.init y) ((t : ℂ) * y (Fin.last _)) :
                ComplexSpace (k + r + 1 + 1)) (Fin.last _))) := by
      funext y
      simp only [taylorQ1, Fin.init_snoc, Fin.snoc_last]
    rw [e]; exact h
  have hbP : AnalyticOnNhd ℂ (fun y : ComplexSpace (k + r + 1 + 1) =>
      stateDeriv g (setStateC (Fin.init y) (c (Fin.init y)))) Ω₈ := by
    intro y hy
    have hm : setStateC (Fin.init y) (c (Fin.init y)) ∈ E.domain := by
      simpa using hdom _ hy.1 0 (by simp; linarith)
    exact AnalyticAt.comp (f := fun y : ComplexSpace (k + r + 1 + 1) =>
      setStateC (Fin.init y) (c (Fin.init y))) (hg1 _ hm)
      (analyticAt_setStateC (f := fun y : ComplexSpace (k + r + 1 + 1) => Fin.init y)
        (ζ := fun y => c (Fin.init y)) (analyticAt_fin_init y)
        ((han _ hy.1).comp (analyticAt_fin_init y)))
  have hratioP : AnalyticOnNhd ℂ (fun y : ComplexSpace (k + r + 1 + 1) =>
      taylorRatio g c (Fin.init y) (y (Fin.last _))) Ωc := by
    intro y hy
    have hne : taylorQ g c (Fin.init y) (y (Fin.last _)) ≠ 0 := by
      intro h0
      have := (hqb _ hy.1 _ hy.2).2
      rw [h0, norm_zero] at this
      linarith
    have hq : AnalyticAt ℂ (fun y : ComplexSpace (k + r + 1 + 1) =>
        taylorQ g c (Fin.init y) (y (Fin.last _))) y :=
      (hbP y (hΩc8 hy)).add
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + r + 1 + 1) => ℂ)
          (Fin.last _)).analyticAt y).mul (hq1P y (hΩc8 hy)))
    exact (hq1P y (hΩc8 hy)).div hq hne
  have hpotP : AnalyticOnNhd ℂ (fun y : ComplexSpace (k + r + 1 + 1) =>
      linPotential g c (Fin.init y) (y (Fin.last _))) Ωc := by
    have h := analyticOnNhd_scaled_integral hBo (R := ρc) (κ := fun _ : ℝ => (1 : ℂ))
      continuous_const hratioP
    have e : (fun y : ComplexSpace (k + r + 1 + 1) => linPotential g c (Fin.init y) (y (Fin.last _))) =
        fun y => y (Fin.last _) * ∫ t in (0 : ℝ)..1, (1 : ℂ) * taylorRatio g c
          (Fin.init (Fin.snoc (α := fun _ => ℂ) (Fin.init y) ((t : ℂ) * y (Fin.last _))))
          ((Fin.snoc (α := fun _ => ℂ) (Fin.init y) ((t : ℂ) * y (Fin.last _)) :
            ComplexSpace (k + r + 1 + 1)) (Fin.last _)) := by
      funext y
      simp only [linPotential, one_mul, Fin.init_snoc, Fin.snoc_last]
    rw [e]
    intro y hy
    have hl : AnalyticAt ℂ (fun y : ComplexSpace (k + r + 1 + 1) => y (Fin.last _)) y :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + r + 1 + 1) => ℂ)
        (Fin.last _)).analyticAt y
    exact hl.mul (h y hy)
  -- the state line through a point of the tube
  have hq1s : ∀ w ζ v, taylorQ1 g c (setStateC w ζ) v = taylorQ1 g c w v := by
    intro w ζ v; simp only [taylorQ1, hcs, setStateC_setStateC]
  have hqs : ∀ w ζ v, taylorQ g c (setStateC w ζ) v = taylorQ g c w v := by
    intro w ζ v; simp only [taylorQ, hq1s, hcs, setStateC_setStateC]
  have hpots : ∀ w ζ v, linPotential g c (setStateC w ζ) v = linPotential g c w v := by
    intro w ζ v; simp only [linPotential, taylorRatio, hq1s, hqs]
  -- the tube data at one point
  have hkey : ∀ w ∈ B, ‖w (Fin.last _) - c w‖ < ρc →
      HasDerivAt (fun ζ => linearizerOf g c (setStateC w ζ))
        (Complex.exp (-linPotential g c w (w (Fin.last _) - c w)) *
          (1 - (w (Fin.last _) - c w) * taylorRatio g c w (w (Fin.last _) - c w)))
        (w (Fin.last _)) ∧
      g w = (w (Fin.last _) - c w) * taylorQ g c w (w (Fin.last _) - c w) := by
    intro w hw hu
    set u₀ := w (Fin.last _) - c w with hu₀
    have hsnoc : ∀ v : ℂ, AnalyticAt ℂ (fun v : ℂ =>
        (Fin.snoc (α := fun _ => ℂ) w v : ComplexSpace (k + r + 1 + 1))) v :=
      fun v => analyticAt_fin_snoc analyticAt_const analyticAt_id
    have hφ : AnalyticOnNhd ℂ (fun v => taylorRatio g c w v) (ball 0 ρc) := by
      intro v hv
      have hv' : (Fin.snoc (α := fun _ => ℂ) w v : ComplexSpace (k + r + 1 + 1)) ∈ Ωc := by
        refine ⟨by simpa using hw, ?_⟩
        simpa using mem_ball_zero_iff.mp hv
      have := (hratioP _ hv').comp (hsnoc v)
      simpa [Function.comp_def, Fin.init_snoc, Fin.snoc_last] using this
    have hG : HasDerivAt (fun v => linPotential g c w v) (taylorRatio g c w u₀) u₀ := by
      have := hasDerivAt_scaled_integral hφ (mem_ball_zero_iff.mpr hu)
      simpa only [linPotential] using this
    refine ⟨?_, ?_⟩
    · have hline : (fun ζ => linearizerOf g c (setStateC w ζ)) = fun ζ =>
          (ζ - c w) * Complex.exp (-linPotential g c w (ζ - c w)) := by
        funext ζ
        simp only [linearizerOf, setStateC_last, hcs, hpots]
      rw [hline]
      have hsub : HasDerivAt (fun ζ : ℂ => ζ - c w) 1 (w (Fin.last _)) :=
        (hasDerivAt_id _).sub_const _
      have hGc : HasDerivAt (fun ζ : ℂ => linPotential g c w (ζ - c w))
          (taylorRatio g c w u₀ * 1) (w (Fin.last _)) :=
        HasDerivAt.comp (w (Fin.last _)) (h₂ := fun v => linPotential g c w v) hG hsub
      have hE : HasDerivAt (fun ζ : ℂ => Complex.exp (-linPotential g c w (ζ - c w)))
          (Complex.exp (-linPotential g c w u₀) * -(taylorRatio g c w u₀ * 1))
          (w (Fin.last _)) := hGc.neg.cexp
      have := hsub.mul hE
      convert this using 1
      ring
    · set f : ℂ → ℂ := fun v => g (setStateC w (c w + v)) with hf
      have hfan : AnalyticOnNhd ℂ f (ball 0 (ρ / 8)) := by
        intro v hv
        have hv' : ‖v‖ ≤ ρ / 8 := (mem_ball_zero_iff.mp hv).le
        exact AnalyticAt.comp (f := fun v : ℂ => setStateC w (c w + v)) (E.analytic _ (hdom w hw v hv'))
          (analyticAt_setStateC (f := fun _ : ℂ => w) (ζ := fun v : ℂ => c w + v)
            analyticAt_const (analyticAt_const.add analyticAt_id))
      have hd1 : deriv f = fun v => stateDeriv g (setStateC w (c w + v)) := by
        funext v; rw [stateDeriv_setStateC_add]
      have hd2 : deriv (deriv f) = fun v => stateDeriv (stateDeriv g) (setStateC w (c w + v)) := by
        rw [hd1]; funext v; rw [stateDeriv_setStateC_add]
      have hT := taylor_two_integral hfan (u := u₀)
        (mem_ball_zero_iff.mpr (hu.trans_le hρc8))
      have hw' : setStateC w (c w + u₀) = w := by
        rw [hu₀, add_sub_cancel]; unfold setStateC; exact Function.update_eq_self _ _
      have h0 : f 0 = 0 := by simp only [hf, add_zero]; exact hzero w hw
      rw [hd2, hd1, h0] at hT
      simp only [hf, hw', add_zero] at hT
      rw [hT]
      unfold taylorQ taylorQ1
      ring
  refine ⟨linearizerOf g c, ?_, ?_, ?_, ?_⟩
  · -- analyticity on the tube
    intro w hw
    have hu : AnalyticAt ℂ (fun w : ComplexSpace (k + r + 1) => w (Fin.last _) - c w) w :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + r + 1) => ℂ)
        (Fin.last _)).analyticAt w).sub (han w hw.1)
    have hy : (Fin.snoc (α := fun _ => ℂ) w (w (Fin.last _) - c w) :
        ComplexSpace (k + r + 1 + 1)) ∈ Ωc := ⟨by simpa using hw.1, by simpa using hw.2⟩
    have hcomp := AnalyticAt.comp (f := fun w : ComplexSpace (k + r + 1) =>
      (Fin.snoc (α := fun _ => ℂ) w (w (Fin.last _) - c w) : ComplexSpace (k + r + 1 + 1)))
      (hpotP _ hy) (analyticAt_fin_snoc (f := fun w : ComplexSpace (k + r + 1) => w)
      (v := fun w : ComplexSpace (k + r + 1) => w (Fin.last _) - c w) analyticAt_id hu)
    have hcomp' : AnalyticAt ℂ (fun w : ComplexSpace (k + r + 1) =>
        linPotential g c w (w (Fin.last _) - c w)) w := by
      simpa [Function.comp_def, Fin.init_snoc, Fin.snoc_last] using hcomp
    exact hu.mul hcomp'.neg.cexp
  · intro w hw hu
    obtain ⟨hder, hgw⟩ := hkey w hw hu
    obtain ⟨hqb1, hqb2⟩ := hqb w hw _ hu
    set u₀ := w (Fin.last _) - c w with hu₀
    set b := stateDeriv g (setStateC w (c w)) with hb
    set q := taylorQ g c w u₀ with hq
    set G := linPotential g c w u₀ with hGdef
    have hqne : q ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hqb2; linarith
    have hsd : stateDeriv (linearizerOf g c) w = Complex.exp (-G) * (b / q) := by
      unfold stateDeriv
      rw [hder.deriv]
      have : (1 : ℂ) - u₀ * taylorRatio g c w u₀ = b / q := by
        unfold taylorRatio
        rw [← hq]
        have hq' : q = b + u₀ * taylorQ1 g c w u₀ := rfl
        field_simp
        rw [hq']; ring
      rw [this]
    have hlin : linearizerOf g c w = u₀ * Complex.exp (-G) := rfl
    -- bound on the potential
    have hGb : ‖G‖ ≤ 1 / 16 := by
      have hint : ‖∫ t in (0 : ℝ)..1, taylorRatio g c w ((t : ℂ) * u₀)‖ ≤ 4 * K₁ / m := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := 4 * K₁ / m) (f := fun t : ℝ => taylorRatio g c w ((t : ℂ) * u₀)) ?_
        · simpa using h
        intro t ht
        rw [uIoc_of_le zero_le_one] at ht
        have htu : ‖(t : ℂ) * u₀‖ < ρc := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
          calc t * ‖u₀‖ ≤ 1 * ‖u₀‖ := by gcongr; exact ht.2
            _ < ρc := by rw [one_mul]; exact hu
        unfold taylorRatio
        rw [norm_div]
        have h1 := hq1b w hw _ (htu.le.trans hρc8)
        have h2 := (hqb w hw _ htu).2
        rw [div_le_div_iff₀ (by linarith) hm]
        nlinarith [norm_nonneg (taylorQ1 g c w ((t : ℂ) * u₀))]
      have : ‖G‖ = ‖u₀‖ * ‖∫ t in (0 : ℝ)..1, taylorRatio g c w ((t : ℂ) * u₀)‖ := by
        rw [hGdef, linPotential, norm_mul]
      rw [this]
      calc ‖u₀‖ * ‖∫ t in (0 : ℝ)..1, taylorRatio g c w ((t : ℂ) * u₀)‖
          ≤ ρc * (4 * K₁ / m) := mul_le_mul hu.le hint (norm_nonneg _) hρc.le
        _ = 4 * (ρc * K₁) / m := by ring
        _ ≤ 4 * (m / 64) / m := by gcongr
        _ = 1 / 16 := by field_simp; norm_num
    have hE1 : ‖Complex.exp (-G) - 1‖ ≤ 1 / 8 := by
      have := Complex.norm_exp_sub_one_le (x := -G) (by rw [norm_neg]; linarith)
      rw [norm_neg] at this; linarith
    have hE2 : ‖Complex.exp (-G)‖ ≤ 2 := by
      have := norm_sub_norm_le (Complex.exp (-G)) 1
      rw [norm_one] at this; linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hsd, hlin, hgw]
      field_simp
    · rw [hsd]
      have hbq : ‖b / q - 1‖ ≤ 1 / 16 := by
        rw [div_sub_one hqne, norm_div, ← norm_neg, neg_sub]
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      calc ‖Complex.exp (-G) * (b / q) - 1‖
          = ‖Complex.exp (-G) * (b / q - 1) + (Complex.exp (-G) - 1)‖ := by ring_nf
        _ ≤ ‖Complex.exp (-G)‖ * ‖b / q - 1‖ + ‖Complex.exp (-G) - 1‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
        _ ≤ 2 * (1 / 16) + 1 / 8 := by gcongr
        _ ≤ 1 / 2 := by norm_num
    · rw [hlin, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hE2 (norm_nonneg _)
  · intro w hw
    simp only [linearizerOf, setStateC_last, hcs, sub_self, zero_mul]
  · intro x hx hu
    exact linearizerOf_real E ω₀ ζ₀ hpoly hρa8 hnear hreal hx (hu.trans_le hρc8)

end Hilbert16.BoxKernels
