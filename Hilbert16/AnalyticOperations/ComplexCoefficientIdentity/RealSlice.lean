import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
/-! # Uniqueness of a holomorphic germ from its real restriction

Complexifying the coordinates one at a time reduces uniqueness on a real
slice to the one-variable identity theorem. All comparisons take place in
one smaller neighborhood of the original germ point.
Source: `04-calculus.tex:636–647`.
-/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set Filter Metric
open scoped Topology

/-- Holomorphic germs with the same real restriction agree near the
complexified real base point. No equality on a whole representative
domain is required or asserted.
Source: `04-calculus.tex:636–647`. -/
theorem analytic_eventuallyEq_of_real_slice {n : ℕ} (b : Space n)
    {f g : ComplexSpace n → ℂ}
    (hf : AnalyticAt ℂ f (fun i => (b i : ℂ)))
    (hg : AnalyticAt ℂ g (fun i => (b i : ℂ)))
    (hreal : (fun t : Space n => f (fun i => (t i : ℂ))) =ᶠ[𝓝 b]
      (fun t : Space n => g (fun i => (t i : ℂ)))) :
    f =ᶠ[𝓝 (fun i => (b i : ℂ))] g := by
  classical
  let c : ComplexSpace n := fun i => (b i : ℂ)
  obtain ⟨ra, hra, ha⟩ := Metric.mem_nhds_iff.mp
    (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  obtain ⟨rr, hrr, heq⟩ := Metric.mem_nhds_iff.mp hreal
  let r := min ra rr
  have hr : 0 < r := lt_min hra hrr
  have hfa : AnalyticOnNhd ℂ f (ball c r) := fun x hx =>
    (ha ((ball_subset_ball (min_le_left ra rr)) hx)).1
  have hga : AnalyticOnNhd ℂ g (ball c r) := fun x hx =>
    (ha ((ball_subset_ball (min_le_left ra rr)) hx)).2
  have hreal' : ∀ t ∈ ball b r,
      f (fun i => (t i : ℂ)) = g (fun i => (t i : ℂ)) :=
    fun _ ht => heq ((ball_subset_ball (min_le_right ra rr)) ht)
  have hcoordinates : ∀ S : Finset (Fin n), ∀ x ∈ ball c r,
      (∀ i, i ∉ S → (x i).im = 0) → f x = g x := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro x hx him
        have hcast : (fun i => ((x i).re : ℂ)) = x := by
          funext i
          apply Complex.ext
          · simp
          · simpa using (him i (by simp)).symm
        have hx' : (fun i => (x i).re) ∈ ball b r := by
          apply (dist_pi_lt_iff hr).mpr
          intro i
          have hi := (dist_pi_lt_iff hr).mp hx i
          rw [← congrFun hcast i] at hi
          simpa only [c, Complex.isometry_ofReal.dist_eq] using hi
        simpa only [hcast] using hreal' (fun i => (x i).re) hx'
    | @insert i S hi ih =>
        intro x hx him
        let v : ℂ → ComplexSpace n := fun z => Function.update x i z
        have hv : ∀ z ∈ ball (c i) r, v z ∈ ball c r := by
          intro z hz
          apply (dist_pi_lt_iff hr).mpr
          intro j
          by_cases hji : j = i
          · subst j
            simpa [v] using hz
          · simpa [v, Function.update_apply, hji] using
              (dist_pi_lt_iff hr).mp hx j
        have hva : ∀ z, AnalyticAt ℂ v z := by
          intro z
          apply analyticAt_pi_iff.mpr
          intro j
          by_cases hji : j = i
          · subst j
            have hid : (fun w : ℂ => Function.update x i w i) = id := by
              funext w
              simp
            change AnalyticAt ℂ (fun w : ℂ => Function.update x i w i) z
            rw [hid]
            exact analyticAt_id
          · simpa [v, Function.update_apply, hji] using
              (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => x j) z)
        have hfd : AnalyticOnNhd ℂ (f ∘ v) (ball (c i) r) :=
          fun z hz => (hfa (v z) (hv z hz)).comp (hva z)
        have hgd : AnalyticOnNhd ℂ (g ∘ v) (ball (c i) r) :=
          fun z hz => (hga (v z) (hv z hz)).comp (hva z)
        have hline : ∀ t : ℝ, dist (t : ℂ) (c i) < r →
            f (v (t : ℂ)) = g (v (t : ℂ)) := by
          intro t ht
          apply ih (v (t : ℂ)) (hv _ ht)
          intro j hj
          by_cases hji : j = i
          · subst j
            simp [v]
          · simpa [v, Function.update_apply, hji] using
              him j (by simp [hji, hj])
        have hclosure : c i ∈ closure
            ({z : ℂ | (f ∘ v) z = (g ∘ v) z} \ {c i}) := by
          apply Metric.mem_closure_iff.mpr
          intro ε hε
          let δ := min r ε / 2
          have hδ : 0 < δ := div_pos (lt_min hr hε) (by norm_num)
          have hδr : δ < r := by
            have := min_le_left r ε
            dsimp [δ]
            linarith
          have hδε : δ < ε := by
            have := min_le_right r ε
            dsimp [δ]
            linarith
          have hd : dist (c i) ((b i + δ : ℝ) : ℂ) = δ := by
            rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq]
            rw [show b i - (b i + δ) = -δ by ring, abs_neg, abs_of_pos hδ]
          refine ⟨((b i + δ : ℝ) : ℂ), ⟨?_, ?_⟩, by rw [hd]; exact hδε⟩
          · exact hline _ (by rw [dist_comm, hd]; exact hδr)
          · change ((b i + δ : ℝ) : ℂ) ≠ c i
            intro he
            exact hδ.ne' (hd.symm.trans (dist_eq_zero.mpr he.symm))
        have hdisk := hfd.eqOn_of_preconnected_of_mem_closure hgd
          Metric.isPreconnected_ball (mem_ball_self hr) hclosure
        have hxi : x i ∈ ball (c i) r := (dist_pi_lt_iff hr).mp hx i
        simpa [Function.comp_apply, v] using hdisk hxi
  exact Filter.mem_of_superset (ball_mem_nhds c hr)
    (fun x hx => hcoordinates Finset.univ x hx (by simp))

end Hilbert16.AnalyticOperations
