import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Preparation.ImplicitGraph
import Hilbert16.Preparation.Statements
/-!
# Analytic graphs near simple roots

Translation reduces a simple root at an arbitrary parameter and scalar
base point to distinguished-axis order one at the origin.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- A simple scalar root of a real analytic equation has a local analytic graph. -/
theorem AnalyticAt.exists_implicit_graph_of_simple_root {n : ℕ}
    {F : Space n × ℝ → ℝ} {a : Space n} {b c : ℝ}
    (hF : AnalyticAt ℝ F (a, b)) (hzero : F (a, b) = 0)
    (hderiv : HasDerivAt (fun t : ℝ => F (a, t)) c b) (hc : c ≠ 0) :
    ∃ g : Space n → ℝ, AnalyticAt ℝ g a ∧ g a = b ∧
      (∀ᶠ x in 𝓝 a, F (x, g x) = 0) ∧
      ∀ᶠ z in 𝓝 (a, b), F z = 0 ↔ z.2 = g z.1 := by
  let G : Space n × ℝ → ℝ := fun z => F ((a, b) + z)
  have hG : AnalyticAt ℝ G 0 :=
    hF.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero (a, b))
  have haxis : AnalyticAt ℝ (fun t : ℝ => G (0, t)) 0 :=
    hG.comp_of_eq ((ContinuousLinearMap.inr ℝ (Space n) ℝ).analyticAt 0)
      rfl
  have haxisDeriv : HasDerivAt (fun t : ℝ => G (0, t)) c 0 := by
    simpa [G, Function.comp_def] using
      hderiv.comp_of_eq 0 ((hasDerivAt_id 0).const_add b) (by simp)
  have haxisZero : G (0, 0) = 0 := by simpa [G] using hzero
  have horder : analyticOrderAt (fun t : ℝ => G (0, t)) 0 = 1 :=
    haxis.analyticOrderAt_eq_one_of_zero_deriv_ne_zero haxisZero
      (by rw [haxisDeriv.deriv]; exact hc)
  obtain ⟨φ, hφ, hφ0, _, hgraph⟩ :=
    AnalyticAt.exists_implicit_graph_of_axis_order_one hG horder
  let g : Space n → ℝ := fun x => b + φ (x - a)
  have hg : AnalyticAt ℝ g a :=
    analyticAt_const.add
      (hφ.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self a))
  have hga : g a = b := by simp [g, hφ0]
  have hback : Tendsto (fun z : Space n × ℝ => z - (a, b))
      (𝓝 (a, b)) (𝓝 (0 : Space n × ℝ)) := by
    have hcont : ContinuousAt (fun z : Space n × ℝ => z - (a, b)) (a, b) :=
      continuousAt_id.sub continuousAt_const
    simpa only [sub_self] using hcont.tendsto
  have hshift (z : Space n × ℝ) : G (z - (a, b)) = F z := by
    dsimp only [G]
    rw [add_comm (a, b), sub_add_cancel]
  have hgraph' : ∀ᶠ z in 𝓝 (a, b), F z = 0 ↔ z.2 = g z.1 := by
    filter_upwards [hback.eventually hgraph] with z hz
    rw [hshift] at hz
    change F z = 0 ↔ z.2 - b = φ (z.1 - a) at hz
    change F z = 0 ↔ z.2 = b + φ (z.1 - a)
    simpa only [sub_eq_iff_eq_add, add_comm (φ (z.1 - a)) b] using hz
  have hpairTend : Tendsto (fun x : Space n => (x, g x))
      (𝓝 a) (𝓝 (a, b)) := by
    have hcont : ContinuousAt (fun x : Space n => (x, g x)) a :=
      continuousAt_id.prodMk hg.continuousAt
    simpa only [hga] using hcont.tendsto
  refine ⟨g, hg, hga, ?_, hgraph'⟩
  filter_upwards [hpairTend.eventually hgraph'] with x hx
  exact hx.mpr rfl

end Hilbert16.Preparation
