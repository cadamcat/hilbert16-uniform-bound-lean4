import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
/-! # Reindexing the retained children of the lead by their charges -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The children `c` below the cutoff which are multiples `n A₀` of the leading coefficient are
indexed by their charges `n ≤ Kc`.

Proof sketch: write the right side as a sum over the image of `fun n : ℕ => (n : ℝ) * A₀` restricted
to the filter (`Finset.sum_image`, injective as `A₀ ≠ 0`, `Nat.cast_injective`), with `hnf` giving
`nf ((n : ℝ) * A₀) = n`. On the left drop the zero terms (`Finset.sum_filter`, `Finset.sum_ite`) and
compare the index sets: `c ∈ terms` with `c = nf c * A₀` is `(nf c) * A₀` with
`nf c ≤ Kc` (`hKc`, `hterms`); conversely `n ≤ Kc` with `n A₀ ∈ terms` satisfies the condition by
`hnf`. Source: `03-separation.tex:62–76`. -/
theorem sum_terms_eq_sum_charges {A₀ cut : ℝ} (hA₀ : 0 < A₀) (terms : Finset ℝ) (Kc : ℕ)
    (hKc : ∀ n : ℕ, n ≤ Kc ↔ (n : ℝ) * A₀ < cut) (hterms : ∀ c ∈ terms, c < cut)
    (nf : ℝ → ℕ) (hnf : ∀ n : ℕ, nf ((n : ℝ) * A₀) = n) (g : ℕ → ℂ) :
    ∑ c ∈ terms, (if c = (nf c : ℝ) * A₀ then g (nf c) else 0) =
      ∑ n ∈ (Finset.range (Kc + 1)).filter (fun n : ℕ => ((n : ℝ) * A₀) ∈ terms), g n := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' nf (fun n : ℕ => (n : ℝ) * A₀) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter] at hc
    obtain ⟨hcT, hceq⟩ := hc
    have hlt : (nf c : ℝ) * A₀ < cut := by
      rw [← hceq]
      exact hterms c hcT
    have hle : nf c ≤ Kc := (hKc (nf c)).2 hlt
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [← hceq]
    exact hcT
  · intro n hn
    simp only [Finset.mem_filter] at hn
    obtain ⟨_, haT⟩ := hn
    simp only [Finset.mem_filter]
    rw [hnf n]
    exact ⟨haT, rfl⟩
  · intro c hc
    simp only [Finset.mem_filter] at hc
    exact hc.2.symm
  · intro n _
    exact hnf n
  · intro c _
    rfl

end Hilbert16.AdditiveA
