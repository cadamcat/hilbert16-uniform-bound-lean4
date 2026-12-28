import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
/-! # Leading asymptotics of a primary combination -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology BigOperators

variable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

/-- A primary combination divided by its leading scale tends to its positive leading coefficient.
Source: `08-mixed.tex:105–111`; `02-flags.tex:17–49`. -/
theorem primaryCombination_leading_limit (P : PrimaryCombination D) (i : Fin m)
    (hi : 0 < P.coefficient i) (hbefore : ∀ j, j < i → P.coefficient j = 0) :
    Tendsto (fun q => P.eval (D.reference q) / D.scale (D.reference q) i)
      atTop (𝓝 (P.coefficient i)) := by
  have hscale_pos : ∀ q j, 0 < D.scale (D.reference q) j := by
    intro q j
    rw [← congrFun (D.reference_scale q) j]
    exact D.flag.positive q j
  have hdiv : Tendsto (fun q => D.scale (D.reference q) i) atTop atTop := by
    have heq : (fun q => D.scale (D.reference q) i) = fun q => D.flag.scale q i := by
      funext q
      exact (congrFun (D.reference_scale q) i).symm
    rw [heq]
    exact D.flag.diverges i
  have hratio : ∀ j, i < j →
      Tendsto (fun q => D.scale (D.reference q) j / D.scale (D.reference q) i)
        atTop (𝓝 0) := by
    intro j hij
    have heq :
        (fun q => D.scale (D.reference q) j / D.scale (D.reference q) i) =
          fun q => D.flag.scale q j / D.flag.scale q i := by
      funext q
      rw [← congrFun (D.reference_scale q) j, ← congrFun (D.reference_scale q) i]
    rw [heq]
    exact D.flag.hierarchy i j hij
  have hterm : ∀ j : Fin m,
      Tendsto (fun q => P.coefficient j * D.scale (D.reference q) j /
          D.scale (D.reference q) i)
        atTop (𝓝 (if j = i then P.coefficient i else 0)) := by
    intro j
    rcases lt_trichotomy j i with hji | hji | hij
    · simpa [hbefore j hji, ne_of_lt hji] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · subst j
      have heq :
          (fun q => P.coefficient i * D.scale (D.reference q) i /
              D.scale (D.reference q) i) = fun _ : ℕ => P.coefficient i := by
        funext q
        exact mul_div_cancel_right₀ (P.coefficient i) (ne_of_gt (hscale_pos q i))
      simpa [heq] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => P.coefficient i) atTop
          (𝓝 (P.coefficient i)))
    · simpa [ne_of_gt hij, mul_div_assoc] using
        (hratio j hij).const_mul (P.coefficient j)
  have hsum : Tendsto (fun q => ∑ j,
      P.coefficient j * D.scale (D.reference q) j / D.scale (D.reference q) i)
      atTop (𝓝 (∑ j, if j = i then P.coefficient i else 0)) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => hterm j)
  have hprimary : Tendsto
      (fun q => (∑ j, P.coefficient j * D.scale (D.reference q) j) /
        D.scale (D.reference q) i)
      atTop (𝓝 (P.coefficient i)) := by
    have heq :
        (fun q => (∑ j, P.coefficient j * D.scale (D.reference q) j) /
          D.scale (D.reference q) i) =
        fun q => ∑ j, P.coefficient j * D.scale (D.reference q) j /
          D.scale (D.reference q) i := by
      funext q
      calc
        _ = (∑ j, P.coefficient j * D.scale (D.reference q) j) *
            (D.scale (D.reference q) i)⁻¹ := by rw [div_eq_mul_inv]
        _ = ∑ j, (P.coefficient j * D.scale (D.reference q) j) *
            (D.scale (D.reference q) i)⁻¹ := by rw [Finset.sum_mul]
        _ = _ := by simp only [div_eq_mul_inv]
    rw [heq]
    simpa using hsum
  have hordinary_bound : ∀ᶠ q in atTop,
      |P.ordinary.value (fun j => D.reference q (Fin.castAdd k j))| ≤ P.ordinary.bound :=
    Filter.Eventually.of_forall fun q =>
      P.ordinary.bounded _ (D.reference_ordinary q)
  have hordinary : Tendsto
      (fun q => P.ordinary.value (fun j => D.reference q (Fin.castAdd k j)) /
        D.scale (D.reference q) i)
      atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (hordinary_bound.mono fun q hq => (abs_le.mp hq).1)
      (hordinary_bound.mono fun q hq => (abs_le.mp hq).2)
      hdiv
  have heval : (fun q => P.eval (D.reference q) / D.scale (D.reference q) i) =
      fun q =>
        (∑ j, P.coefficient j * D.scale (D.reference q) j) /
            D.scale (D.reference q) i +
          P.ordinary.value (fun j => D.reference q (Fin.castAdd k j)) /
            D.scale (D.reference q) i := by
    funext q
    simp [PrimaryCombination.eval, add_div]
  rw [heval]
  simpa using hprimary.add hordinary

end Hilbert16.MixedLayers
