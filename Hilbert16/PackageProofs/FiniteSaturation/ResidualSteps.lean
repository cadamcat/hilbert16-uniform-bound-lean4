import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FiniteSaturation.HeightBounds
/-!
# Height decrease along a selected logarithmic residual step

The reference sequence follows the same increasing subsequence as the
parent. The residual bound then lowers a positive height or gives the
stopping test at height zero.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteSaturation

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- A height-block comparison supplies a finite initial height.
Source: 02-flags.tex:51–71,136–143. -/
theorem heightBound_of_sameHeight {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {i j : Fin m} (h : SameHeight A i j) :
    ∃ N : ℕ, HeightBound (fun q => A.scale q i) (fun q => A.scale q j) N := by
  obtain ⟨N, hN⟩ := h.1
  exact ⟨N, 1, by norm_num, by simpa only [one_mul] using hN⟩

/-- A residual loses one positive height over the same selected reference.
Source: 02-flags.tex:120–148. -/
theorem reindexed_residual_height {f T R : ℕ → ℝ} {N : ℕ}
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (hf : ∀ q, 0 < f q)
    (hT : Tendsto T atTop atTop) (hheight : HeightBound f T (N + 1))
    (hresidual : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ q in atTop, R q ≤ C * Real.log (f (σ q))) :
    HeightBound R (T ∘ σ) N :=
  (hheight.subsequence σ hσ).log_step (fun q => hf (σ q))
    (hT.comp hσ.tendsto_atTop) hresidual

/-- At height zero the residual is bounded by the reference logarithm.
Source: 02-flags.tex:136–148. -/
theorem reindexed_residual_log_bound {f T R : ℕ → ℝ}
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (hf : ∀ q, 0 < f q)
    (hT : Tendsto T atTop atTop) (hheight : HeightBound f T 0)
    (hresidual : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ q in atTop, R q ≤ C * Real.log (f (σ q))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop, R q ≤ C * Real.log (T (σ q)) :=
  (hheight.subsequence σ hσ).log_step_zero (fun q => hf (σ q))
    (hT.comp hσ.tendsto_atTop) hresidual

/-- A divergent residual after height zero passes the stopping test.
Source: 02-flags.tex:141–148. -/
theorem reindexed_residual_smallLog {f T R : ℕ → ℝ}
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (hf : ∀ q, 0 < f q)
    (hR : Tendsto R atTop atTop) (hT : Tendsto T atTop atTop)
    (hheight : HeightBound f T 0)
    (hresidual : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ q in atTop, R q ≤ C * Real.log (f (σ q))) :
    SmallLog R (T ∘ σ) :=
  smallLog_of_log_bound hR (hT.comp hσ.tendsto_atTop)
    (reindexed_residual_log_bound σ hσ hf hT hheight hresidual)

/-- Residual steps preserve a stopping test already met by their parent.
Source: 02-flags.tex:132–148,165–177. -/
theorem reindexed_residual_smallLog_of_parent {f T R : ℕ → ℝ}
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (hf : ∀ q, 0 < f q)
    (hfd : Tendsto f atTop atTop) (hR : Tendsto R atTop atTop)
    (hT : Tendsto T atTop atTop) (hsmall : SmallLog f T)
    (hresidual : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ q in atTop, R q ≤ C * Real.log (f (σ q))) :
    SmallLog R (T ∘ σ) :=
  (hsmall.subsequence σ hσ).log_residual (fun q => hf (σ q))
    (hfd.comp hσ.tendsto_atTop) hR (hT.comp hσ.tendsto_atTop) hresidual

/-- Increasing the size of a finite family by at most one leaves at most
one point outside the retained image.
Source: 02-flags.tex:94–99,120–130,146–148. -/
theorem outside_range_unique {m M : ℕ} (f : Fin m ↪ Fin M)
    (hcount : M ≤ m + 1) {i j : Fin M}
    (hi : i ∉ Set.range f) (hj : j ∉ Set.range f) : i = j := by
  classical
  let old : Finset (Fin M) := Finset.univ.map f
  have hcard : oldᶜ.card ≤ 1 := by
    simp only [old, Finset.card_compl, Finset.card_map,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hmemi : i ∈ oldᶜ := by
    apply Finset.mem_compl.mpr
    intro himem
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp himem
    exact hi ⟨a, ha⟩
  have hmemj : j ∈ oldᶜ := by
    apply Finset.mem_compl.mpr
    intro hjmem
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hjmem
    exact hj ⟨a, ha⟩
  exact (Finset.card_le_one.mp hcard) i hmemi j hmemj

end Hilbert16.PackageProofs.FiniteSaturation
