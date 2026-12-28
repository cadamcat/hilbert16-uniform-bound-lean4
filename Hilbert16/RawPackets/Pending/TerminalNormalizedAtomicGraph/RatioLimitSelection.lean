import Hilbert16.FlagSequences.Directions
/-! # Joint finite selection of nonnegative clock-ratio limits -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter
open scoped Topology

/-- A nonnegative ratio has a selected finite nonnegative limit or tends
to positive infinity. Source: 11-counting.tex:724–750. -/
theorem nonnegative_ratio_limit_subsequence (f : ℕ → ℝ) (nonnegative : ∀ q, 0 ≤ f q) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto (f ∘ σ) atTop (𝓝 r)) ∨
        Tendsto (f ∘ σ) atTop atTop) := by
  rcases Hilbert16.FlagSequences.convergent_or_direction (fun q (_ : Fin 1) => f q) with
    ⟨v, σ, hσ, hlimit⟩ | ⟨v, σ, hσ, hv, hlarge, hlimit⟩
  · have hscalar : Tendsto (f ∘ σ) atTop (𝓝 (v 0)) := by
      simpa only [Function.comp_def] using ((continuous_apply (0 : Fin 1)).tendsto v).comp hlimit
    exact ⟨σ, hσ, Or.inl ⟨v 0, ge_of_tendsto hscalar
      (Eventually.of_forall fun q => nonnegative (σ q)), hscalar⟩⟩
  · have hnorm (q : ℕ) : ‖(fun _ : Fin 1 => f (σ q))‖ = f (σ q) := by
      simp only [pi_norm_const, Real.norm_eq_abs, abs_of_nonneg (nonnegative (σ q))]
    exact ⟨σ, hσ, Or.inr (by simpa only [hnorm, Function.comp_def] using hlarge)⟩

/-- Choose all finitely many ratio regimes on one increasing subsequence.
Every earlier choice survives each later selection.
Source: 11-counting.tex:724–750,838–854. -/
theorem nonnegative_ratios_common_limits {count : ℕ} (f : Fin count → ℕ → ℝ)
    (nonnegative : ∀ i q, 0 ≤ f i q) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i,
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto (f i ∘ σ) atTop (𝓝 r)) ∨
        Tendsto (f i ∘ σ) atTop atTop) := by
  induction count with
  | zero =>
    exact ⟨id, strictMono_id, fun i => Fin.elim0 i⟩
  | succ count ih =>
    obtain ⟨σ, hσ, hprevious⟩ := ih (fun i => f i.castSucc) (fun i => nonnegative i.castSucc)
    obtain ⟨τ, hτ, hlast⟩ := nonnegative_ratio_limit_subsequence
      (f (Fin.last count) ∘ σ) (fun q => nonnegative _ _)
    refine ⟨σ ∘ τ, hσ.comp hτ, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Function.comp_def] using hlast
    · rcases hprevious j with ⟨r, hr, hlimit⟩ | hlarge
      · exact Or.inl ⟨r, hr, hlimit.comp hτ.tendsto_atTop⟩
      · exact Or.inr (hlarge.comp hτ.tendsto_atTop)

end Hilbert16.RawPackets
