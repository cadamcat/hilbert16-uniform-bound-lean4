import Mathlib.Analysis.Calculus.ContDiff.Operations
import Hilbert16.Blueprint.Elimination.Monomials.AnchorBackgroundJets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- A fixed linear pullback keeps bounded background jets near the anchors, one finite request at
a time, about the pulled-back anchors.
Source: `05-elimination.tex:120–135,157–173,276–281`; `04-calculus.tex:227–229`. -/
theorem AnchorBackgroundJets.comp_linear {a b p : ℕ} {f : ℕ → Space b → Space p}
    {domain : ℕ → Set (Space b)} {point : ℕ → Space b}
    (jets : AnchorBackgroundJets f domain point) (open_domain : ∀ q, IsOpen (domain q))
    (L : Space a →L[ℝ] Space b) (point' : ℕ → Space a) (hpoint : ∀ q, L (point' q) = point q) :
    AnchorBackgroundJets (fun q x => f q (L x)) (fun q => L ⁻¹' domain q) point' := by
  have hsmooth : ∀ q, ContDiffOn ℝ ⊤ (fun x => f q (L x)) (L ⁻¹' domain q) := fun q =>
    (jets.smooth q).comp L.contDiff.contDiffOn (fun _ hx => hx)
  have hbounded : ∃ C : ℝ, 0 < C ∧ ∀ q x, x ∈ L ⁻¹' domain q →
      ‖iteratedFDeriv ℝ 0 (fun x => f q (L x)) x‖ ≤ C := by
    obtain ⟨C, hC, hb⟩ := jets.bounded
    exact ⟨C, hC, fun q x hx => by simpa only [norm_iteratedFDeriv_zero] using hb q (L x) hx⟩
  have hbounds : ∀ order : ℕ, ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ᶠ q in atTop, ∀ x,
      x ∈ L ⁻¹' domain q → dist x (point' q) < r → ∀ j, j ≤ order →
        ‖iteratedFDeriv ℝ j (fun x => f q (L x)) x‖ ≤ C := by
    intro order
    obtain ⟨r, C, hr, hC, hev⟩ := jets.bounds order
    refine ⟨r / (1 + ‖L‖), C * max 1 (‖L‖ ^ order), div_pos hr (by positivity),
      mul_nonneg hC (le_trans zero_le_one (le_max_left _ _)), ?_⟩
    filter_upwards [hev] with q hq
    intro x hx hdist j hj
    have hLx : L x ∈ domain q := hx
    have hd0 : 0 ≤ dist x (point' q) := dist_nonneg
    have hdist' : dist x (point' q) * (1 + ‖L‖) < r := (lt_div_iff₀ (by positivity)).1 hdist
    have hLdist : dist (L x) (point q) ≤ ‖L‖ * dist x (point' q) := by
      rw [← hpoint q, dist_eq_norm, dist_eq_norm, ← map_sub L]
      exact L.le_opNorm _
    have hnear : dist (L x) (point q) < r := by
      have hnorm := norm_nonneg L
      have : ‖L‖ * dist x (point' q) ≤ dist x (point' q) * (1 + ‖L‖) := by
        nlinarith
      linarith
    have hGC : ‖iteratedFDeriv ℝ j (f q) (L x)‖ ≤ C := hq (L x) hLx hnear j hj
    have hpow : ‖L‖ ^ j ≤ max 1 (‖L‖ ^ order) := by
      rcases le_total ‖L‖ 1 with h | h
      · exact le_trans (pow_le_one₀ (norm_nonneg L) h) (le_max_left _ _)
      · exact le_trans (pow_le_pow_right₀ h hj) (le_max_right _ _)
    have hW : IsOpen (L ⁻¹' domain q) := (open_domain q).preimage L.continuous
    change ‖iteratedFDeriv ℝ j (f q ∘ L) x‖ ≤ _
    rw [← iteratedFDerivWithin_of_isOpen j hW hx,
      L.iteratedFDerivWithin_comp_right (jets.smooth q) (open_domain q).uniqueDiffOn
        hW.uniqueDiffOn hx (by simp),
      iteratedFDerivWithin_of_isOpen j (open_domain q) hLx]
    have h1 : ‖(iteratedFDeriv ℝ j (f q) (L x)).compContinuousLinearMap (fun _ : Fin j => L)‖ ≤
        ‖iteratedFDeriv ℝ j (f q) (L x)‖ * ‖L‖ ^ j := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (iteratedFDeriv ℝ j (f q) (L x)) (fun _ : Fin j => L))
    have h2 : ‖iteratedFDeriv ℝ j (f q) (L x)‖ * ‖L‖ ^ j ≤ C * max 1 (‖L‖ ^ order) := by
      calc ‖iteratedFDeriv ℝ j (f q) (L x)‖ * ‖L‖ ^ j ≤ C * ‖L‖ ^ j :=
            mul_le_mul_of_nonneg_right hGC (pow_nonneg (norm_nonneg L) j)
        _ ≤ C * max 1 (‖L‖ ^ order) := mul_le_mul_of_nonneg_left hpow hC
    exact h1.trans h2
  exact { smooth := hsmooth, bounded := hbounded, bounds := hbounds }

end Hilbert16.Blueprint.Elimination
