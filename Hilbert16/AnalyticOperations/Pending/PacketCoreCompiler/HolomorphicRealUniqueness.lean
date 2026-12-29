import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWords
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
/-! # Holomorphic ordinary functions determined by their real restrictions -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set Filter Metric
open scoped Topology

private theorem scalar_eq_of_real_ray (f g : ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hreal : ∀ᶠ t : ℝ in 𝓝[>] 0, f (t : ℂ) = g (t : ℂ)) :
    f =ᶠ[𝓝 (0 : ℂ)] g := by
  rcases hf.eventually_eq_or_eventually_ne hg with heq | hne
  · exact heq
  · have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      change (t : ℂ) ≠ 0
      exact_mod_cast ne_of_gt ht
    obtain ⟨t, heq, hnot⟩ := (hreal.and (ht.eventually hne)).exists
    exact (hnot heq).elim

/-- Successive scalar uniqueness retains ONE common complex ball. The
real slice need not be open in the complex ordinary space. -/
theorem holomorphic_eqOn_ball_of_real {n : ℕ} (f g : ComplexSpace n → ℂ)
    {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (hg : AnalyticOnNhd ℂ g (ball 0 r))
    (hreal : ∀ t ∈ ball (0 : Space n) r,
      f (fun i => (t i : ℂ)) = g (fun i => (t i : ℂ))) :
    EqOn f g (ball 0 r) := by
  classical
  have hprop : ∀ l : ℕ, l ≤ n → ∀ x : ComplexSpace n,
      (∀ i, ‖x i‖ < r) → (∀ i, l ≤ i.val → (x i).im = 0) → f x = g x := by
    intro l
    induction l with
    | zero =>
      intro _ x hx htail
      have hre : (fun i => (x i).re) ∈ ball (0 : Space n) r := by
        rw [mem_ball, dist_zero_right]
        apply (pi_norm_lt_iff hr).mpr
        intro i
        have hle : ‖(x i).re‖ ≤ ‖x i‖ := by
          simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm (x i)
        exact hle.trans_lt (hx i)
      have heq : (fun i => (((x i).re : ℝ) : ℂ)) = x := by
        funext i
        apply Complex.ext
        · simp
        · simpa using (htail i (Nat.zero_le _)).symm
      simpa only [heq] using hreal _ hre
    | succ l ih =>
      intro hl x hx htail
      have hln : l < n := by omega
      let a : Fin n := ⟨l, hln⟩
      let line : ℂ → ComplexSpace n := fun z => Function.update x a z
      have hline : ∀ z : ℂ, AnalyticAt ℂ line z := by
        intro z
        apply AnalyticAt.pi
        intro i
        by_cases hi : i = a
        · subst i
          have heq : (fun t : ℂ => line t a) = id :=
            funext fun t => Function.update_self a t x
          change AnalyticAt ℂ (fun t : ℂ => line t a) z
          rw [heq]
          exact analyticAt_id
        · simpa only [line, Function.update_of_ne hi] using
            (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => x i) z)
      have hlineball : ∀ z ∈ ball (0 : ℂ) r, line z ∈ ball (0 : ComplexSpace n) r := by
        intro z hz
        rw [mem_ball, dist_zero_right]
        apply (pi_norm_lt_iff hr).mpr
        intro i
        by_cases hi : i = a
        · subst i
          simpa only [line, Function.update_self, mem_ball, dist_zero_right] using hz
        · simpa only [line, Function.update_of_ne hi] using hx i
      have hfl : AnalyticOnNhd ℂ (fun z => f (line z)) (ball 0 r) :=
        fun z hz => (hf _ (hlineball z hz)).comp (hline z)
      have hgl : AnalyticOnNhd ℂ (fun z => g (line z)) (ball 0 r) :=
        fun z hz => (hg _ (hlineball z hz)).comp (hline z)
      have hrealLine : ∀ᶠ t : ℝ in 𝓝[>] 0, f (line (t : ℂ)) = g (line (t : ℂ)) := by
        have htnear : ∀ᶠ t : ℝ in 𝓝 0, t ∈ ball (0 : ℝ) r :=
          isOpen_ball.mem_nhds (mem_ball_self hr)
        filter_upwards [htnear.filter_mono nhdsWithin_le_nhds] with t ht
        apply ih (by omega) (line (t : ℂ))
        · apply (pi_norm_lt_iff hr).mp
          exact mem_ball_zero_iff.mp (hlineball t (by simpa using ht))
        · intro i hi
          by_cases hia : i = a
          · subst i
            simp only [line, Function.update_self, Complex.ofReal_im]
          · have hne : i.val ≠ l := fun h => hia (Fin.ext h)
            simpa only [line, Function.update_of_ne hia] using htail i (by omega)
      have hlocal := scalar_eq_of_real_ray _ _ (hfl 0 (mem_ball_self hr))
        (hgl 0 (mem_ball_self hr)) hrealLine
      have heq := hfl.eqOn_of_preconnected_of_eventuallyEq hgl isPreconnected_ball
        (mem_ball_self hr) hlocal (by simpa only [mem_ball, dist_zero_right] using hx a)
      simpa only [line, Function.update_eq_self] using heq
  intro x hx
  exact hprop n le_rfl x ((pi_norm_lt_iff hr).mp (mem_ball_zero_iff.mp hx))
    (fun i hi => by omega)

/-- Equality of real restrictions near the origin determines the full
holomorphic germ in any finite ordinary dimension, including dimension zero. -/
theorem holomorphic_eventuallyEq_zero_of_real {n : ℕ} (f g : ComplexSpace n → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hreal : ∀ᶠ t : Space n in 𝓝 0, f (fun i => (t i : ℂ)) = g (fun i => (t i : ℂ))) :
    f =ᶠ[𝓝 (0 : ComplexSpace n)] g := by
  obtain ⟨rA, hrA, hA⟩ := nhds_basis_ball.mem_iff.mp
    (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  obtain ⟨rI, hrI, hI⟩ := nhds_basis_ball.mem_iff.mp hreal
  let r := min rA rI
  have hr : 0 < r := lt_min hrA hrI
  have hball := holomorphic_eqOn_ball_of_real f g hr
    (fun x hx => (hA (ball_subset_ball (min_le_left _ _) hx)).1)
    (fun x hx => (hA (ball_subset_ball (min_le_left _ _) hx)).2)
    (fun t ht => hI (ball_subset_ball (min_le_right _ _) ht))
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with x hx
  exact hball hx

/-- Equality on a real ordinary neighborhood determines equality on an
actual complex neighborhood of the same ordinary base point. -/
theorem holomorphic_eventuallyEq_of_real {n : ℕ} (b : Space n)
    (f g : ComplexSpace n → ℂ)
    (hf : AnalyticAt ℂ f (fun i => (b i : ℂ)))
    (hg : AnalyticAt ℂ g (fun i => (b i : ℂ)))
    (hreal : ∀ᶠ t : Space n in 𝓝 b, f (fun i => (t i : ℂ)) = g (fun i => (t i : ℂ))) :
    f =ᶠ[𝓝 (fun i => (b i : ℂ))] g := by
  let c : ComplexSpace n := fun i => (b i : ℂ)
  have hshift : Tendsto (fun t : Space n => t + b) (𝓝 0) (𝓝 b) := by
    have hcont : Continuous (fun t : Space n => t + b) := continuous_id.add continuous_const
    simpa only [zero_add] using hcont.tendsto (0 : Space n)
  have hreal0 : ∀ᶠ t : Space n in 𝓝 0,
      f ((fun i => (t i : ℂ)) + c) = g ((fun i => (t i : ℂ)) + c) := by
    filter_upwards [hshift.eventually hreal] with t ht
    simpa only [Pi.add_def, Complex.ofReal_add, c] using ht
  have hlocal := holomorphic_eventuallyEq_zero_of_real
    (fun x => f (x + c)) (fun x => g (x + c))
    (hf.comp_of_eq (analyticAt_id.add analyticAt_const) (zero_add c))
    (hg.comp_of_eq (analyticAt_id.add analyticAt_const) (zero_add c)) hreal0
  have hback : Tendsto (fun x : ComplexSpace n => x - c) (𝓝 c) (𝓝 0) := by
    have hcont : Continuous (fun x : ComplexSpace n => x - c) := continuous_id.sub continuous_const
    simpa only [sub_self] using hcont.tendsto c
  filter_upwards [hback.eventually hlocal] with x hx
  simpa only [sub_add_cancel] using hx

end Hilbert16.AnalyticOperations
