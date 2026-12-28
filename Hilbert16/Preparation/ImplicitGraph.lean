import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Hilbert16.Preparation.RealPreparation
import Hilbert16.Preparation.Statements
/-!
# Analytic implicit graphs from order-one preparation

A real analytic scalar equation with distinguished-axis order one has a
unique local analytic root graph. Degree-one Weierstrass preparation gives
the graph as the negative constant coefficient of its monic factor.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- Distinguished-axis order one gives a local analytic implicit graph. -/
theorem AnalyticAt.exists_implicit_graph_of_axis_order_one {n : ℕ}
    {F : Space n × ℝ → ℝ} (hF : AnalyticAt ℝ F 0)
    (horder : analyticOrderAt (fun t : ℝ => F (0, t)) 0 = 1) :
    ∃ g : Space n → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : Space n), F (x, g x) = 0) ∧
      ∀ᶠ z in 𝓝 (0 : Space n × ℝ), F z = 0 ↔ z.2 = g z.1 := by
  let J : Space (n + 1) →L[ℝ] Space n × ℝ :=
    (ContinuousLinearMap.pi (fun j : Fin n =>
      (ContinuousLinearMap.proj j.castSucc : Space (n + 1) →L[ℝ] ℝ))).prod
        (ContinuousLinearMap.proj (Fin.last n))
  have hJ (z : Space (n + 1)) : J z = (Fin.init z, z (Fin.last n)) := rfl
  let G : Space (n + 1) → ℝ := fun z => F (J z)
  have hG : AnalyticAt ℝ G 0 :=
    hF.comp_of_eq (J.analyticAt 0) (map_zero J)
  have hGorder :
      analyticOrderAt (fun t : ℝ => G (Fin.snoc (0 : Space n) t)) 0 = (1 : ℕ∞) := by
    simpa only [G, hJ, Fin.init_snoc, Fin.snoc_last] using horder
  obtain ⟨A, u, hA0, hcoeff, hmonic, _, _, hfactor⟩ :=
    AnalyticAt.exists_real_preparation (d := 1) hG hGorder
  have hfactorF : ∀ᶠ z in 𝓝 (0 : Space n × ℝ),
      u z ≠ 0 ∧ F z = (A z.1).eval z.2 * u z := by
    filter_upwards [hfactor] with z hz
    simpa only [G, hJ, Fin.init_snoc, Fin.snoc_last, Prod.mk.eta] using hz
  let g : Space n → ℝ := fun x => -(A x).coeff 0
  have hg : AnalyticAt ℝ g 0 := (hcoeff 0).neg
  have hg0 : g 0 = 0 := by
    change -((A 0).coeff 0) = 0
    rw [hA0]
    simp
  have hlinear : ∀ᶠ x in 𝓝 (0 : Space n),
      A x = Polynomial.X + Polynomial.C ((A x).coeff 0) :=
    hmonic.mono fun x hx => hx.1.eq_X_add_C hx.2
  have hfstTend : Tendsto (Prod.fst : Space n × ℝ → Space n)
      (𝓝 (0 : Space n × ℝ)) (𝓝 (0 : Space n)) :=
    continuous_fst.continuousAt.tendsto
  have hgraph : ∀ᶠ z in 𝓝 (0 : Space n × ℝ), F z = 0 ↔ z.2 = g z.1 := by
    filter_upwards [hfactorF, hfstTend.eventually hlinear] with z hz hAz
    have heval : (A z.1).eval z.2 = z.2 + (A z.1).coeff 0 := by
      simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] using
        congrArg (fun p : Polynomial ℝ => p.eval z.2) hAz
    rw [hz.2, heval]
    simp only [mul_eq_zero, hz.1, or_false]
    exact eq_neg_iff_add_eq_zero.symm
  have hpairTend : Tendsto (fun x : Space n => (x, g x))
      (𝓝 (0 : Space n)) (𝓝 (0 : Space n × ℝ)) := by
    have hpair0 : ((0 : Space n), g 0) = (0 : Space n × ℝ) := by
      apply Prod.ext
      · rfl
      · exact hg0
    have hcont : ContinuousAt (fun x : Space n => (x, g x)) 0 :=
      continuousAt_id.prodMk hg.continuousAt
    rw [← hpair0]
    exact hcont.tendsto
  refine ⟨g, hg, hg0, ?_, hgraph⟩
  filter_upwards [hpairTend.eventually hgraph] with x hx
  exact hx.mpr rfl

end Hilbert16.Preparation
