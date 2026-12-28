import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.DefinableComposition
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ActualScalarDefinability
import Hilbert16.TerminalModels.BoxDataChoice
/-! # Values of an analytic field at zero profiles along definable inputs -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

/- Proof sketch. Let `E₀ : BoundedAnalyticField n` have domain
`{β | Fin.append β (0 : ComplexSpace r) ∈ E.domain}` (open: preimage of
`E.domain_open` under the continuous `β ↦ Fin.append β 0`), value
`β ↦ E.value (Fin.append β 0)` (analytic: composition with a continuous
affine map, `AnalyticAt.comp`), the bound of `E`, real values from
`E.real_values` (`complexify (Fin.append u 0) = Fin.append (complexify u) 0`,
`complexify_append`, `complexify_zero_vec`). Then `E₀.realValue u =
E.realValue (Fin.append u 0)`, `hroom` gives `ball C (2ρ) ⊆ E₀.domain`, and
`realValue_definable_on_ball E₀ C hρ` is definable on
`{u | complexify u ∈ ball C ρ}`. Compose with `g` (`GloballySubanalyticOn.comp`,
`hU`, `hg`, `hgU`). -/

private theorem continuous_append_zero (n r : ℕ) :
    Continuous (fun β : ComplexSpace n =>
      (Fin.append β (0 : ComplexSpace r) : ComplexSpace (n + r))) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.addCases with
  | left i => simpa [Fin.append_left] using continuous_apply i
  | right i => simpa [Fin.append_right] using continuous_const

private theorem append_zero_analytic {n r : ℕ} (β : ComplexSpace n) :
    AnalyticAt ℂ (fun γ : ComplexSpace n => Fin.append γ (0 : ComplexSpace r)) β := by
  have hproj : ∀ j : Fin n, AnalyticAt ℂ (fun v : ComplexSpace n => v j) β :=
    fun j => (ContinuousLinearMap.proj (R := ℂ) j).analyticAt β
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · show AnalyticAt ℂ (fun γ : ComplexSpace n =>
      Fin.append γ (0 : ComplexSpace r) (Fin.castAdd r i)) β
    simp only [Fin.append_left]
    exact hproj i
  · show AnalyticAt ℂ (fun γ : ComplexSpace n =>
      Fin.append γ (0 : ComplexSpace r) (Fin.natAdd n j)) β
    simp only [Fin.append_right, Pi.zero_apply]
    exact analyticAt_const

private theorem complexify_append {n r : ℕ} (u : Space n) (v : Space r) :
    complexify (Fin.append u v) = Fin.append (complexify u) (complexify v) := by
  funext i
  induction i using Fin.addCases with
  | left i => simp [complexify, Fin.append_left]
  | right i => simp [complexify, Fin.append_right]

private theorem complexify_zero_vec (n : ℕ) : complexify (0 : Space n) = 0 := by
  funext i
  simp [complexify]

private theorem cast_append_zero {n r : ℕ} (u : Space n) :
    (fun j => ((Fin.append u (0 : Space r)) j : ℂ)) =
      Fin.append (fun j => (u j : ℂ)) (0 : ComplexSpace r) := by
  have hL : (fun j => ((Fin.append u (0 : Space r)) j : ℂ)) =
      complexify (Fin.append u (0 : Space r)) := rfl
  rw [hL, complexify_append, complexify_zero_vec]
  rfl
/-- The value of an analytic field at zero profile along definable ordinary
inputs that stay in a ball whose double keeps the zero-profile points in the
domain is globally subanalytic. Source: 09-subdivision.tex:50–67,233–254. -/
theorem base_value_definable {N n r : ℕ} (E : BoundedAnalyticField (n + r))
    (C : ComplexSpace n) {ρ : ℝ} (hρ : 0 < ρ)
    (hroom : ∀ β ∈ ball C (2 * ρ), Fin.append β (0 : ComplexSpace r) ∈ E.domain)
    {U : Set (Space N)} (hU : GloballySubanalytic U) (g : Space N → Space n)
    (hg : ∀ k, GloballySubanalyticOn U (fun x => g x k))
    (hgU : ∀ x ∈ U, complexify (g x) ∈ ball C ρ) :
    GloballySubanalyticOn U (fun x => E.realValue (Fin.append (g x) (0 : Space r))) := by
  let ι : ComplexSpace n → ComplexSpace (n + r) :=
    fun β => Fin.append β (0 : ComplexSpace r)
  have hι : Continuous ι := continuous_append_zero n r
  let E₀ : BoundedAnalyticField n :=
    { domain := ι ⁻¹' E.domain
      domain_open := E.domain_open.preimage hι
      value := fun β => E.value (ι β)
      analytic := fun β hβ =>
        AnalyticAt.comp (f := ι) (E.analytic (ι β) hβ) (append_zero_analytic β)
      bound := E.bound
      bound_positive := E.bound_positive
      bounded := fun β hβ => E.bounded (ι β) hβ
      real_values := fun x hx => by
        have hxι : Fin.append (fun j => (x j : ℂ)) (0 : ComplexSpace r) ∈ E.domain := by
          simpa [ι] using hx
        have hmem : (fun j => ((Fin.append x (0 : Space r)) j : ℂ)) ∈ E.domain := by
          rw [cast_append_zero]
          exact hxι
        have him := E.real_values (Fin.append x (0 : Space r)) hmem
        rw [cast_append_zero] at him
        simpa [ι] using him }
  have hroom₀ : ball C (2 * ρ) ⊆ E₀.domain := by
    intro β hβ
    simpa [E₀, ι] using hroom β hβ
  have hval (u : Space n) :
      E₀.realValue u = E.realValue (Fin.append u (0 : Space r)) := by
    unfold BoundedAnalyticField.realValue
    dsimp [E₀, ι]
    rw [cast_append_zero]
  have hdef := realValue_definable_on_ball E₀ C hρ hroom₀
  refine Hilbert16.ScalarSubdivision.globallySubanalyticOn_eqOn
    (hdef.comp hU g hg ?_) ?_
  · intro x hx
    exact hgU x hx
  · intro x _
    exact hval (g x)

end Hilbert16.TerminalModels
