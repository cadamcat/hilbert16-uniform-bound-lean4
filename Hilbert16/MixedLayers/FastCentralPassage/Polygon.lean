import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastCentralPassage.RealPoint
/-!
# Polygonal paths of the continued passage in complex time

In complex time `t` (fast time `θ = L t`) the polygon of an offset pair `σ = (σ₁, σ₂)` has the vertices
`0, σ₁ / L, 1 - σ₂ / L, 1`. A configuration is admissible when the homogeneous action is monotone on every
side (`Re (c σ₁), Re (c σ₂), Re (W - c (σ₁ + σ₂)) > 0`, `c = W/L`), the short sides are tilted by less than
`arctan (1/2)`, they are long enough for the fast layers to decay (`Re σ_k > (4/f) log (|L| + 2)`) and short
against `Re L`. For a fixed pair of clocks these conditions cut out a convex set of offsets.
Source: `08-mixed.tex:261–303`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The damped mixed field at complex clocks and complex time `t`. Source: `08-mixed.tex:8–39`. -/
def mixedFastFieldC (S : MixedSpec) (L W t z : ℂ) (x : MixedCoefficientPoint S) : ℂ :=
  -W * z + L * S.field.value (Fin.append (Fin.append (Fin.append
    (mixedComplexProfiles S.left L W t x.1) (mixedComplexProfiles S.right L W (1 - t) x.2.1))
      (fun _ : Fin 1 => z)) x.2.2.2)

theorem mixedFastField_eq_fieldC (S : MixedSpec) (L W : ℂ) (t : ℝ) (z : ℂ) (x : MixedCoefficientPoint S) :
    mixedFastField S L W t z x = mixedFastFieldC S L W (t : ℂ) z x := rfl

/-- An admissible side `ta → tb` of complex time: monotone homogeneous action, nonnegative real fast time from
both ends, and integrated layer size at most `64 / fastLower` per amplitude. Source: `08-mixed.tex:261–297`. -/
def MixedFastSideOK (S : MixedSpec) (L W ta tb : ℂ) : Prop :=
  0 ≤ (W * (tb - ta)).re ∧
    (∀ σ ∈ Icc (0 : ℝ) 1, 0 ≤ (L * (ta + (σ : ℂ) * (tb - ta))).re ∧
      0 ≤ (L * (1 - (ta + (σ : ℂ) * (tb - ta)))).re) ∧
    (∫ σ in (0 : ℝ)..1, ‖L * (tb - ta)‖ *
        (Real.exp (-(S.fastLower * (L * (ta + (σ : ℂ) * (tb - ta))).re)) +
          Real.exp (-(S.fastLower * (L * (1 - (ta + (σ : ℂ) * (tb - ta)))).re)))) ≤ 64 / S.fastLower

/-- An admissible offset pair of the polygon at the clocks `L, W`. Source: `08-mixed.tex:261–297`. -/
def MixedFastPolygonOK (S : MixedSpec) (L W : ℂ) (σ : ℂ × ℂ) : Prop :=
  S.fastLower + 1 < ‖L‖ ∧
    0 < (W / L * σ.1).re ∧ 0 < (W / L * σ.2).re ∧ 0 < (W - W / L * (σ.1 + σ.2)).re ∧
    2 * |σ.1.im| < σ.1.re ∧ 2 * |σ.2.im| < σ.2.re ∧
    4 / S.fastLower * Real.log (‖L‖ + 2) < σ.1.re ∧ 4 / S.fastLower * Real.log (‖L‖ + 2) < σ.2.re ∧
    2 * (σ.1.re + σ.2.re) < L.re

/-- The vertices `0, σ₁ / L, 1 - σ₂ / L, 1` of the polygon in complex time. -/
def mixedFastPolygonVertex (L : ℂ) (σ : ℂ × ℂ) : Fin 4 → ℂ := ![0, σ.1 / L, 1 - σ.2 / L, 1]

/-- A solution of the damped equation along the polygon, side by side, from the input state of `x`, staying in
half the state disk. Source: `08-mixed.tex:261–297`. -/
def MixedFastPolygonSolution (S : MixedSpec) (L W : ℂ) (x : MixedCoefficientPoint S) (σ : ℂ × ℂ)
    (z : Fin 3 → ℝ → ℂ) : Prop :=
  z 0 0 = x.2.2.1 ∧ z 1 0 = z 0 1 ∧ z 2 0 = z 1 1 ∧
    ∀ i : Fin 3, ∀ τ ∈ Icc (0 : ℝ) 1, ‖z i τ‖ < S.stateRadius / 2 ∧
      HasDerivWithinAt (z i)
        ((mixedFastPolygonVertex L σ i.succ - mixedFastPolygonVertex L σ i.castSucc) *
          mixedFastFieldC S L W (mixedFastPolygonVertex L σ i.castSucc +
            (τ : ℂ) * (mixedFastPolygonVertex L σ i.succ - mixedFastPolygonVertex L σ i.castSucc)) (z i τ) x)
        (Icc 0 1) τ

end Hilbert16.MixedLayers
