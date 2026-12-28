import Mathlib.Analysis.Analytic.IsolatedZeros
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

private lemma coeff_germ_zero {n : ℕ} {b : Space n} {c : ComplexOrdinaryGerm b}
    (K : OrdinaryCoefficient n b c) (hzero : c = 0) :
    ∀ᶠ t in 𝓝 b, K.value (fun j => (t j : ℂ)) = 0 := by
  subst hzero
  have h := K.coefficient_germ
  exact Germ.coe_eq.mp h

private lemma analyticAt_update {n : ℕ} (z : ComplexSpace n) (j : Fin n) (w : ℂ) :
    AnalyticAt ℂ (fun u : ℂ => Function.update z j u) w := by
  apply AnalyticAt.pi
  intro i
  by_cases h : i = j
  · subst h
    simp only [Function.update_self]
    exact analyticAt_id
  · simp only [Function.update_of_ne h]
    exact analyticAt_const

private lemma mem_closure_punctured_of_real_zero {g : ℂ → ℂ} {r : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h_real : ∀ x ∈ Metric.ball r δ, g (x : ℂ) = 0) :
    (r : ℂ) ∈ closure ({w : ℂ | g w = 0} \ {(r : ℂ)}) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(r + min (δ / 2) (ε / 2) : ℝ), ?_, ?_⟩
  · constructor
    · exact h_real (r + min (δ / 2) (ε / 2)) (by
        rw [Metric.mem_ball, Real.dist_eq]
        have : 0 < min (δ / 2) (ε / 2) := lt_min (half_pos hδ) (half_pos hε)
        rw [add_sub_cancel_left, abs_of_pos this]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
    · intro h
      have h1 : ((r + min (δ / 2) (ε / 2) : ℝ) : ℂ).re = (r : ℂ).re := by rw [h]
      simp only [Complex.ofReal_re] at h1
      have : 0 < min (δ / 2) (ε / 2) := lt_min (half_pos hδ) (half_pos hε)
      linarith
  · rw [dist_comm, Complex.dist_eq]
    push_cast
    rw [add_sub_cancel_left]
    have : 0 < min (δ / 2) (ε / 2) := lt_min (half_pos hδ) (half_pos hε)
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt this)]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)

private lemma frequently_zero_of_real_zero {g : ℂ → ℂ} {r : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h_real : ∀ x ∈ Metric.ball r δ, g (x : ℂ) = 0) :
    ∃ᶠ w in 𝓝[≠] (r : ℂ), g w = 0 :=
  mem_closure_ne_iff_frequently_within.mp (mem_closure_punctured_of_real_zero hδ h_real)

private lemma mem_ball_pi_iff {n : ℕ} (x : ComplexSpace n) (z : ComplexSpace n) {r : ℝ} (hr : 0 < r) :
    z ∈ Metric.ball x r ↔ ∀ i : Fin n, z i ∈ Metric.ball (x i) r := by
  rw [ball_pi x hr]
  exact Set.mem_univ_pi

private lemma mem_ball_space_pi_iff {n : ℕ} (x : Space n) (t : Space n) {r : ℝ} (hr : 0 < r) :
    t ∈ Metric.ball x r ↔ ∀ i : Fin n, t i ∈ Metric.ball (x i) r := by
  rw [ball_pi x hr]
  exact Set.mem_univ_pi

private def VanishesUpTo {n : ℕ} (b : Space n) (f : ComplexSpace n → ℂ) (δ : ℝ) (k : ℕ) : Prop :=
  ∀ z : ComplexSpace n,
    (∀ i : Fin n, z i ∈ Metric.ball (b i : ℂ) δ) →
    (∀ i : Fin n, k ≤ i.1 → (z i).im = 0) →
    f z = 0

private lemma update_self_eq {n : ℕ} (z : ComplexSpace n) (j : Fin n) :
    Function.update z j (z j) = z := by
  ext i
  by_cases h : i = j
  · subst h; rw [Function.update_self]
  · rw [Function.update_of_ne h]

private lemma vanishesUpTo_zero {n : ℕ} {b : Space n} {f : ComplexSpace n → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h_real : ∀ t ∈ Metric.ball b δ, f (fun j => (t j : ℂ)) = 0) :
    VanishesUpTo b f δ 0 := by
  intro z hz_ball hz_real
  let t : Space n := fun i => (z i).re
  have ht_ball : t ∈ Metric.ball b δ := by
    rw [mem_ball_space_pi_iff b t hδ]
    intro i
    have hzi := hz_ball i
    rw [Metric.mem_ball, Complex.dist_eq] at hzi
    have hzi_im : (z i).im = 0 := hz_real i (Nat.zero_le _)
    have hz_eq : z i = ((t i : ℝ) : ℂ) := by
      apply Complex.ext
      · rfl
      · simp only [t, hzi_im, Complex.ofReal_im]
    rw [Metric.mem_ball, Real.dist_eq]
    have hnorm : ‖z i - (b i : ℂ)‖ = |t i - b i| := by
      rw [hz_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rwa [hnorm] at hzi
  have hz_eq : z = fun j => ((t j : ℝ) : ℂ) := by
    ext i
    apply Complex.ext
    · rfl
    · simp only [t, hz_real i (Nat.zero_le _), Complex.ofReal_im]
  rw [hz_eq]
  exact h_real t ht_ball

private lemma vanishesUpTo_succ {n : ℕ} {b : Space n} {f : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hf : AnalyticOnNhd ℂ f U) {δ : ℝ} (hδ : 0 < δ)
    (hU : Metric.ball (fun j => (b j : ℂ)) δ ⊆ U)
    {k : ℕ} (hk : VanishesUpTo b f δ k) (hk_lt : k < n) :
    VanishesUpTo b f δ (k + 1) := by
  intro z hz_ball hz_real
  let j : Fin n := ⟨k, hk_lt⟩
  let g : ℂ → ℂ := fun w => f (Function.update z j w)
  let D : Set ℂ := Metric.ball (b j : ℂ) δ
  have hg_D : AnalyticOnNhd ℂ g D := by
    intro w hw
    have hz'_ball : Function.update z j w ∈ Metric.ball (fun i => (b i : ℂ)) δ := by
      rw [mem_ball_pi_iff _ _ hδ]
      intro i
      by_cases h : i = j
      · subst h; rw [Function.update_self]; exact hw
      · rw [Function.update_of_ne h]; exact hz_ball i
    have hf_at : AnalyticAt ℂ f (Function.update z j w) := hf (Function.update z j w) (hU hz'_ball)
    exact hf_at.comp (analyticAt_update z j w)
  have hg_real : ∀ x ∈ Metric.ball (b j) δ, g (x : ℂ) = 0 := by
    intro x hx
    change f (Function.update z j (x : ℂ)) = 0
    apply hk (Function.update z j (x : ℂ))
    · intro i
      by_cases h : i = j
      · subst h
        rw [Function.update_self]
        rw [Metric.mem_ball, Real.dist_eq] at hx
        rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
        exact hx
      · rw [Function.update_of_ne h]
        exact hz_ball i
    · intro i hi
      by_cases h : i = j
      · subst h
        rw [Function.update_self]
        exact Complex.ofReal_im x
      · rw [Function.update_of_ne h]
        have hik : k + 1 ≤ i.1 := by
          rcases lt_or_eq_of_le hi with hlt | heq
          · exact hlt
          · exfalso
            have : i = j := Fin.ext heq.symm
            exact h this
        exact hz_real i hik
  have h_freq : ∃ᶠ w in 𝓝[≠] (b j : ℂ), g w = 0 :=
    frequently_zero_of_real_zero hδ hg_real
  have h_eq : EqOn g 0 D :=
    hg_D.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (b j : ℂ) δ).isPreconnected (Metric.mem_ball_self hδ) h_freq
  have hzj : z j ∈ D := hz_ball j
  have hg_zj : g (z j) = 0 := h_eq hzj
  change f (Function.update z j (z j)) = 0 at hg_zj
  rwa [update_self_eq] at hg_zj

private lemma vanishesUpTo_all {n : ℕ} {b : Space n} {f : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hf : AnalyticOnNhd ℂ f U) {δ : ℝ} (hδ : 0 < δ)
    (hU : Metric.ball (fun j => (b j : ℂ)) δ ⊆ U)
    (h_real : ∀ t ∈ Metric.ball b δ, f (fun j => (t j : ℂ)) = 0) :
    VanishesUpTo b f δ n := by
  have h_ind : ∀ k ≤ n, VanishesUpTo b f δ k := by
    intro k
    induction k with
    | zero =>
      intro _
      exact vanishesUpTo_zero hδ h_real
    | succ k ih =>
      intro hk_le
      have hk_lt : k < n := by omega
      exact vanishesUpTo_succ hf hδ hU (ih (by omega)) hk_lt
  exact h_ind n (le_refl n)

private lemma vanishes_ball_of_vanishesUpTo_n {n : ℕ} {b : Space n} {f : ComplexSpace n → ℂ}
    {δ : ℝ} (hδ : 0 < δ) (hn : VanishesUpTo b f δ n) :
    ∀ z ∈ Metric.ball (fun j => (b j : ℂ)) δ, f z = 0 := by
  intro z hz
  rw [mem_ball_pi_iff _ _ hδ] at hz
  apply hn z hz
  intro i hi
  exfalso
  have : i.1 < n := i.isLt
  omega

/-- A complex-analytic ordinary coefficient whose real-slice germ at `b` is
zero vanishes on a full complex neighborhood of the complexified germ point
`(fun j => (b j : ℂ))` in `ComplexSpace n`.
Source: 03-separation.tex:1225–1238; 04-calculus.tex:90–158. -/
theorem OrdinaryCoefficient.eventually_zero_nhds {n : ℕ} {b : Space n}
    {c : ComplexOrdinaryGerm b} (K : OrdinaryCoefficient n b c) (hzero : c = 0) :
    ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)), K.value z = 0 := by
  have hzero_real : ∀ᶠ t in 𝓝 b, K.value (fun j => (t j : ℂ)) = 0 :=
    coeff_germ_zero K hzero
  obtain ⟨δ_real, hδ_real_pos, h_real⟩ := Metric.eventually_nhds_iff.mp hzero_real
  obtain ⟨δ_dom, hδ_dom_pos, h_dom⟩ := Metric.isOpen_iff.mp K.domain_open _ K.contains_germ
  let δ : ℝ := min δ_real δ_dom
  have hδ : 0 < δ := lt_min hδ_real_pos hδ_dom_pos
  have h_real_δ : ∀ t ∈ Metric.ball b δ, K.value (fun j => (t j : ℂ)) = 0 :=
    fun t ht => h_real (Metric.ball_subset_ball (min_le_left _ _) ht)
  have hU_δ : Metric.ball (fun j => (b j : ℂ)) δ ⊆ K.domain :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans h_dom
  have h_up_to : VanishesUpTo b K.value δ n :=
    vanishesUpTo_all K.analytic hδ hU_δ h_real_δ
  have h_ball : ∀ z ∈ Metric.ball (fun j => (b j : ℂ)) δ, K.value z = 0 :=
    vanishes_ball_of_vanishesUpTo_n hδ h_up_to
  exact Metric.eventually_nhds_iff.mpr ⟨δ, hδ, h_ball⟩

#print axioms OrdinaryCoefficient.eventually_zero_nhds

end Hilbert16.Blueprint
