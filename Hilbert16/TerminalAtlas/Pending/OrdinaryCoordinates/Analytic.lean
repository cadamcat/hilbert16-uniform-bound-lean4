import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAtlas.OrdinaryBackgroundScale
noncomputable section

namespace Hilbert16.TerminalAtlas

open Hilbert16.Blueprint Hilbert16.OneRateLayers

/- Compose each input with Complex.ofRealCLM. Induct on the finite
flagLogStep iterate; each coordinate is a fixed free-coordinate selector
or a finite sum of constant multiples of exponentials plus a background.
Finally compose each coordinate with Complex.reCLM and use analyticAt_pi_iff. -/
/-- The finite triangular computation preserves real analyticity.
Source: 02-flags.tex:25–49. -/
private lemma analyticAt_cexp_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} {x₀ : E} (hg : AnalyticAt ℝ g x₀) :
    AnalyticAt ℝ (fun y => Complex.exp (g y)) x₀ :=
  (analyticAt_cexp (z := g x₀)).restrictScalars.comp hg

private lemma analyticAt_ofReal_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x₀ : E} (hg : AnalyticAt ℝ g x₀) :
    AnalyticAt ℝ (fun y => (g y : ℂ)) x₀ :=
  (Complex.ofRealCLM.analyticAt (g x₀)).comp hg

private lemma analyticAt_re_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} {x₀ : E} (hg : AnalyticAt ℝ g x₀) :
    AnalyticAt ℝ (fun y => (g y).re) x₀ :=
  (Complex.reCLM.analyticAt (g x₀)).comp hg

private lemma flagLogStep_free {m k : ℕ} (F : FlagSignature m k) (B : ComplexSpace m) (lam : ComplexSpace k)
    (L : Fin m → ℂ) {i : Fin m} (hi : i ∈ Set.range F.freeNode) :
    flagLogStep F B lam L i = lam (Classical.choose hi) := by
  have hstep : flagLogStep F B lam L i =
      (if h : i ∈ Set.range F.freeNode then lam (Classical.choose h)
        else ∑ j, (F.coefficient i j : ℂ) * Complex.exp (L j) + B i) := by
    classical
    rfl
  rw [hstep, dite_eq_left hi]

private lemma flagLogStep_dep {m k : ℕ} (F : FlagSignature m k) (B : ComplexSpace m) (lam : ComplexSpace k)
    (L : Fin m → ℂ) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagLogStep F B lam L i = ∑ j, (F.coefficient i j : ℂ) * Complex.exp (L j) + B i := by
  have hstep : flagLogStep F B lam L i =
      (if h : i ∈ Set.range F.freeNode then lam (Classical.choose h)
        else ∑ j, (F.coefficient i j : ℂ) * Complex.exp (L j) + B i) := by
    classical
    rfl
  rw [hstep, dite_eq_right hi]

/- Compose each input with Complex.ofRealCLM. Induct on the finite
flagLogStep iterate; each coordinate is a fixed free-coordinate selector
or a finite sum of constant multiples of exponentials plus a background.
Finally compose each coordinate with Complex.reCLM and use analyticAt_pi_iff. -/
/-- The finite triangular computation preserves real analyticity.
Source: 02-flags.tex:25–49. -/
theorem realFlagLogVector_analyticAt {m k d : ℕ} (F : FlagSignature m k)
    {background : Space d → Space m} {freeLog : Space d → Space k} {x : Space d}
    (hbackground : AnalyticAt ℝ background x) (hfreeLog : AnalyticAt ℝ freeLog x) :
    AnalyticAt ℝ (fun y => realFlagLogVector F (background y) (freeLog y)) x := by
  let step : ℕ → Space d → Fin m → ℂ := fun n y =>
    (flagLogStep F (fun j => (background y j : ℂ)) (fun l => (freeLog y l : ℂ)))^[n] 0
  have hstep : ∀ n : ℕ, AnalyticAt ℝ (step n) x := by
    intro n
    induction n with
    | zero =>
        exact analyticAt_const
    | succ n ih =>
        apply analyticAt_pi_iff.mpr
        intro i
        by_cases hi : i ∈ Set.range F.freeNode
        · have heq : (fun y => step (n + 1) y i) =
              (fun y => (freeLog y (Classical.choose hi) : ℂ)) := by
            funext y
            change ((flagLogStep F (fun j => (background y j : ℂ)) (fun l => (freeLog y l : ℂ)))^[n + 1] 0) i = _
            rw [Function.iterate_succ_apply']
            exact flagLogStep_free F _ _ (step n y) hi
          rw [heq]
          exact analyticAt_ofReal_comp ((analyticAt_pi_iff.mp hfreeLog) (Classical.choose hi))
        · have heq : (fun y => step (n + 1) y i) =
              (fun y => (∑ j : Fin m, (F.coefficient i j : ℂ) * Complex.exp (step n y j)) +
                (background y i : ℂ)) := by
            funext y
            change ((flagLogStep F (fun j => (background y j : ℂ)) (fun l => (freeLog y l : ℂ)))^[n + 1] 0) i = _
            rw [Function.iterate_succ_apply']
            exact flagLogStep_dep F _ _ (step n y) hi
          rw [heq]
          have hsum : AnalyticAt ℝ
              (fun y => ∑ j : Fin m, (F.coefficient i j : ℂ) * Complex.exp (step n y j)) x :=
            Finset.analyticAt_fun_sum _ fun j _ =>
              analyticAt_const.mul (analyticAt_cexp_comp ((analyticAt_pi_iff.mp ih) j))
          have hB : AnalyticAt ℝ (fun y => (background y i : ℂ)) x :=
            analyticAt_ofReal_comp ((analyticAt_pi_iff.mp hbackground) i)
          exact hsum.add hB
  apply analyticAt_pi_iff.mpr
  intro i
  exact analyticAt_re_comp ((analyticAt_pi_iff.mp (hstep m)) i)

end Hilbert16.TerminalAtlas
