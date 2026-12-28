import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
/-!
# Flag scales are holomorphic
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

/-- A coordinate projection of a complex point is holomorphic. -/
private theorem analyticAt_coordinate {N : ℕ} (l : Fin N) (x : ComplexSpace N) :
    AnalyticAt ℂ (fun y : ComplexSpace N => y l) x :=
  (ContinuousLinearMap.proj l : ComplexSpace N →L[ℂ] ℂ).analyticAt x

/-- The ordinary part of a complex point is holomorphic in the point. -/
private theorem analyticOnNhd_complexOrdinaryPart (s : Set (ComplexSpace (n + k))) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => complexOrdinaryPart x) s :=
  fun x _ => AnalyticAt.pi (fun j => analyticAt_coordinate (Fin.castAdd k j) x)

/-- The free part of a complex point is holomorphic in the point. -/
private theorem analyticOnNhd_complexFreePart (s : Set (ComplexSpace (n + k))) (l : Fin k) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => complexFreePart x l) s :=
  fun x _ => analyticAt_coordinate (Fin.natAdd n l) x

/-- A background coordinate, composed with the ordinary part, is holomorphic on the
preimage of the holomorphic domain of the chart extension. -/
private theorem analyticOnNhd_background_ordinary (E : FlagChartExtension C) (l : Fin m) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => E.background (complexOrdinaryPart x) l)
      {x | complexOrdinaryPart x ∈ E.domain} :=
  (E.background_analytic l).comp (analyticOnNhd_complexOrdinaryPart _) (fun _ hx => hx)

/-- One step of the triangular scale system is holomorphic in the point, provided the
background, the free part and the previous step are holomorphic in the point. A free node
reads a free coordinate; a dependent node is `exp` of a holomorphic sum. -/
private theorem analyticOnNhd_flagScaleStep_apply {S : Set (ComplexSpace (n + k))}
    (B : ComplexSpace (n + k) → ComplexSpace m) (X : ComplexSpace (n + k) → ComplexSpace k)
    (Z : ComplexSpace (n + k) → Fin m → ℂ)
    (hB : ∀ j : Fin m, AnalyticOnNhd ℂ (fun x => B x j) S)
    (hX : ∀ l : Fin k, AnalyticOnNhd ℂ (fun x => X x l) S)
    (hZ : ∀ j : Fin m, AnalyticOnNhd ℂ (fun x => Z x j) S) (i : Fin m) :
    AnalyticOnNhd ℂ (fun x => flagScaleStep F (B x) (X x) (Z x) i) S := by
  by_cases h : i ∈ Set.range F.freeNode
  · have key : ∀ x, flagScaleStep F (B x) (X x) (Z x) i = X x (Classical.choose h) := by
      intro x
      simp only [flagScaleStep, h, ↓reduceDIte]
    simp only [key]
    exact hX _
  · have key : ∀ x, flagScaleStep F (B x) (X x) (Z x) i =
        Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z x j + B x i) := by
      intro x
      simp only [flagScaleStep, h, ↓reduceDIte]
    simp only [key]
    refine AnalyticOnNhd.cexp (AnalyticOnNhd.add ?_ (hB i))
    exact Finset.analyticOnNhd_fun_sum Finset.univ
      (fun j _ => analyticOnNhd_const.mul (hZ j))

/-- Every component of every iterate of the triangular scale system is holomorphic on the
preimage of the holomorphic domain of the chart extension. -/
private theorem analyticOnNhd_flagScaleIterate (E : FlagChartExtension C) (j : ℕ) :
    ∀ i : Fin m, AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) =>
      (flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x))^[j] 0 i)
      {x | complexOrdinaryPart x ∈ E.domain} := by
  induction j with
  | zero =>
    intro i
    simp only [Function.iterate_zero, id_eq, Pi.zero_apply]
    exact analyticOnNhd_const
  | succ j ih =>
    intro i
    simp only [Function.iterate_succ_apply']
    exact analyticOnNhd_flagScaleStep_apply (fun x => E.background (complexOrdinaryPart x))
      (fun x => complexFreePart x)
      (fun x => (flagScaleStep F (E.background (complexOrdinaryPart x))
        (complexFreePart x))^[j] 0)
      (fun l => analyticOnNhd_background_ordinary E l)
      (fun l => analyticOnNhd_complexFreePart _ l) ih i

/- Proof sketch. `flagScales E x = (flagScaleStep F B X)^[m] 0` with `B = E.background (complexOrdinaryPart x)`, `X = complexFreePart x`. Induction on the iterate: each step is, at a node, either a free coordinate (continuous linear in `x`) or `Complex.exp (∑ j, c_ij Z_j + B_i)`, analytic when the previous iterate is (`AnalyticAt.cexp`, `Finset.analyticAt_sum`, `E.background_analytic` composed with the continuous linear `complexOrdinaryPart`, whose preimage of the open `E.domain` is open). -/
/-- Each complex flag scale is holomorphic where the ordinary part lies in the chart domain. -/
theorem analyticOnNhd_flagScales (E : FlagChartExtension C) (i : Fin m) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => flagScales E x i)
      {x | complexOrdinaryPart x ∈ E.domain} := by
  exact analyticOnNhd_flagScaleIterate E m i

end Hilbert16.OneRateLayers
