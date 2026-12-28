import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
/-!
# Bounded combinations of flag scales
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Along the reference, `D.scale (D.reference q) = D.flag.scale q` (`reference_scale`), positive, diverging, and `scale q j / scale q i → 0` for `i < j` (`hierarchy`). If `v ≠ 0` let `i` be its first nonzero index; then `∑ v_j Z_j = Z_i (v_i + ∑_{j > i} v_j Z_j / Z_i)`, the bracket tends to `v_i ≠ 0` and `Z_i → ∞`, so `|∑| → ∞`, contradicting the bound (`Filter.Tendsto.atTop_mul`, `tendsto_abs_atTop_atTop`). -/
/-- A combination of the flag scales that stays bounded along the reference sequence has zero coefficients. Source: `02-flags.tex:17–49`. -/
theorem flag_bounded_combination_eq_zero (D : RealFlagCoordinates F n b) (v : Space m) (M : ℝ)
    (h : ∀ᶠ q in atTop, |∑ i, v i * D.scale (D.reference q) i| ≤ M) : v = 0 := by
  classical
  by_contra hv
  let support : Finset (Fin m) := Finset.univ.filter fun i => v i ≠ 0
  have hsupport : support.Nonempty := by
    by_contra hsupport
    apply hv
    funext i
    by_contra hi
    exact hsupport ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i : Fin m := support.min' hsupport
  have hi : v i ≠ 0 := (Finset.mem_filter.mp (support.min'_mem hsupport)).2
  have hbefore : ∀ j, j < i → v j = 0 := by
    intro j hji
    by_contra hvj
    have hle : i ≤ j := support.min'_le j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩)
    exact (not_le_of_gt hji) hle
  let f : ℕ → ℝ := fun q => ∑ j, v j * D.flag.scale q j
  have hterm : ∀ j : Fin m, Tendsto
      (fun q => v j * D.flag.scale q j / D.flag.scale q i) atTop
      (𝓝 (if j = i then v i else 0)) := by
    intro j
    rcases lt_trichotomy j i with hji | hji | hji
    · simpa [hbefore j hji, ne_of_lt hji] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · subst j
      have heq : (fun q => v i * D.flag.scale q i / D.flag.scale q i) =
          fun _ : ℕ => v i := by
        funext q
        simp [(D.flag.positive q i).ne']
      simpa [heq] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => v i) atTop (𝓝 (v i)))
    · simpa [ne_of_gt hji, mul_div_assoc] using
        (D.flag.hierarchy i j hji).const_mul (v j)
  have hratio : Tendsto (fun q => f q / D.flag.scale q i) atTop (𝓝 (v i)) := by
    simpa [f, div_eq_mul_inv, Finset.sum_mul] using
      tendsto_finsetSum Finset.univ (fun j _ => hterm j)
  have hratioAbs : Tendsto (fun q => |f q / D.flag.scale q i|) atTop (𝓝 |v i|) :=
    hratio.abs
  have hmul : Tendsto (fun q => D.flag.scale q i * |f q / D.flag.scale q i|)
      atTop atTop :=
    (D.flag.diverges i).atTop_mul_pos (abs_pos.mpr hi) hratioAbs
  have hpoint (q : ℕ) : |f q| = D.flag.scale q i * |f q / D.flag.scale q i| := by
    rw [abs_div, abs_of_pos (D.flag.positive q i)]
    field_simp [(D.flag.positive q i).ne']
  have hdiverges : Tendsto (fun q => |f q|) atTop atTop := by
    have heq : (fun q => |f q|) =
        fun q => D.flag.scale q i * |f q / D.flag.scale q i| := by
      funext q
      exact hpoint q
    rw [heq]
    exact hmul
  have hbound : ∀ᶠ q in atTop, |f q| ≤ M := by
    filter_upwards [h] with q hq
    have href : (∑ j, v j * D.scale (D.reference q) j) = f q := by
      dsimp [f]
      apply Finset.sum_congr rfl
      intro j hj
      exact congrArg (fun x : ℝ => v j * x) (congrFun (D.reference_scale q).symm j)
    rw [href] at hq
    exact hq
  obtain ⟨q, hqbound, hqlarge⟩ :=
    (hbound.and (hdiverges.eventually_gt_atTop M)).exists
  exact (not_lt_of_ge hqbound) hqlarge

end Hilbert16.OneRateLayers
