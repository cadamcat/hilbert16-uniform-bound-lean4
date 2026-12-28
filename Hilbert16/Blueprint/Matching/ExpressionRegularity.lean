import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Hilbert16.Blueprint.Systems
/-! # Analyticity and open regular domains of finite differential expressions -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

namespace OpenSystem.Expression

variable {a n m extra : ℕ} {S : OpenSystem a n m}

/-- Every independent derivative and declared inverse stays analytic on its
actual regular domain. Source: 11-counting.tex:611–666. -/
theorem analyticAt_eval (e : Expression S extra) (x : Space (a + n + extra))
    (hx : S.original extra x ∈ S.domain) (hr : e.RegularAt x) : AnalyticAt ℝ e.eval x := by
  have hp : AnalyticAt ℝ (S.original extra) x := by
    apply analyticAt_pi_iff.mpr
    intro j
    exact (ContinuousLinearMap.proj (Fin.castAdd extra j) : Space (a + n + extra) →L[ℝ] ℝ).analyticAt x
  induction e with
  | constant c => exact analyticAt_const
  | coordinate j => exact (ContinuousLinearMap.proj j : Space (a + n + extra) →L[ℝ] ℝ).analyticAt x
  | equation j =>
    exact ((ContinuousLinearMap.proj j : Space m →L[ℝ] ℝ).analyticAt _).comp
      ((S.equation_analytic _ hx).comp hp)
  | margin j => exact (S.margin_analytic j _ hx).comp hp
  | add f g hf hg => exact (hf hr.1).add (hg hr.2)
  | mul f g hf hg => exact (hf hr.1).mul (hg hr.2)
  | inv f hf => exact (hf hr.1).inv hr.2
  | differentiate j f hf =>
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).analyticAt _).comp (hf hr).fderiv

/-- Regularity and all original open restrictions persist locally.
Source: 11-counting.tex:611–666. -/
theorem eventually_regular (e : Expression S extra) (x : Space (a + n + extra))
    (hx : S.original extra x ∈ S.domain) (hr : e.RegularAt x) :
    ∀ᶠ y in 𝓝 x, S.original extra y ∈ S.domain ∧ e.RegularAt y := by
  have hp : ContinuousAt (S.original extra) x := by
    apply continuousAt_pi.mpr
    intro j
    exact (ContinuousLinearMap.proj (Fin.castAdd extra j) : Space (a + n + extra) →L[ℝ] ℝ).continuous.continuousAt
  have hbase : ∀ᶠ y in 𝓝 x, S.original extra y ∈ S.domain :=
    hp (S.domain_open.mem_nhds hx)
  induction e with
  | constant c => exact hbase.mono (fun _ h => ⟨h, trivial⟩)
  | coordinate j => exact hbase.mono (fun _ h => ⟨h, trivial⟩)
  | equation j => exact hbase.mono (fun _ h => ⟨h, trivial⟩)
  | margin j => exact hbase.mono (fun _ h => ⟨h, trivial⟩)
  | add f g hf hg =>
    filter_upwards [hf hr.1, hg hr.2] with y hyf hyg
    exact ⟨hyf.1, hyf.2, hyg.2⟩
  | mul f g hf hg =>
    filter_upwards [hf hr.1, hg hr.2] with y hyf hyg
    exact ⟨hyf.1, hyf.2, hyg.2⟩
  | inv f hf =>
    have hn : ∀ᶠ y in 𝓝 x, f.eval y ≠ 0 :=
      (f.analyticAt_eval x hx hr.1).continuousAt (eventually_ne_nhds hr.2)
    filter_upwards [hf hr.1, hn] with y hy hyn
    exact ⟨hy.1, hy.2, hyn⟩
  | differentiate j f hf => exact hf hr

end OpenSystem.Expression

/-- A fixed finite generated system retains an open domain, even when its
divisor and margin values approach zero along a sequence.
Source: 11-counting.tex:611–666. -/
theorem OpenSystem.Generated.isOpen_domain {a n m extra : ℕ} {S : OpenSystem a n m}
    (G : OpenSystem.Generated S extra) : IsOpen G.domain := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have heqs : ∀ L : List (OpenSystem.Expression S extra),
      (∀ e ∈ L, e.RegularAt x) → ∀ᶠ y in 𝓝 x, ∀ e ∈ L, e.RegularAt y := by
    intro L
    induction L with
    | nil => exact fun _ => Filter.Eventually.of_forall (fun _ _ h => False.elim (List.not_mem_nil h))
    | cons e L ih =>
      intro h
      filter_upwards [e.eventually_regular x hx.1 (h e (by simp)),
        ih (fun f hf => h f (by simp [hf]))] with y he hL
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact he.2
      · exact hL f hf
  have hmargins : ∀ L : List (OpenSystem.Expression S extra),
      (∀ e ∈ L, e.RegularAt x ∧ 0 < e.eval x) →
      ∀ᶠ y in 𝓝 x, ∀ e ∈ L, e.RegularAt y ∧ 0 < e.eval y := by
    intro L
    induction L with
    | nil => exact fun _ => Filter.Eventually.of_forall (fun _ _ h => False.elim (List.not_mem_nil h))
    | cons e L ih =>
      intro h
      have he := h e (by simp)
      have hp : ∀ᶠ y in 𝓝 x, 0 < e.eval y :=
        (e.analyticAt_eval x hx.1 he.1).continuousAt (Ioi_mem_nhds he.2)
      filter_upwards [e.eventually_regular x hx.1 he.1, hp,
        ih (fun f hf => h f (by simp [hf]))] with y hey hpy hL
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨hey.2, hpy⟩
      · exact hL f hf
  have hbase : ∀ᶠ y in 𝓝 x, S.original extra y ∈ S.domain := by
    have hp : ContinuousAt (S.original extra) x := by
      apply continuousAt_pi.mpr
      intro j
      exact (ContinuousLinearMap.proj (Fin.castAdd extra j) : Space (a + n + extra) →L[ℝ] ℝ).continuous.continuousAt
    exact hp (S.domain_open.mem_nhds hx.1)
  filter_upwards [hbase, heqs G.equations hx.2.1, hmargins G.margins hx.2.2] with y hy hye hym
  exact ⟨hy, hye, hym⟩

#print axioms OpenSystem.Expression.analyticAt_eval
#print axioms OpenSystem.Expression.eventually_regular
#print axioms OpenSystem.Generated.isOpen_domain

end Hilbert16.Blueprint
