import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryEnvelope
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryTail
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryTerms
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.LaurentMajorant
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.NormalConstructors
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.NormalFamily
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.SeedCoefficientBound
import Hilbert16.MixedLayers.SeparatedRecipe
/-! # Normal convergence of the auxiliary residue array -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def auxiliaryResidueTerm {S : MixedSpec} (c₀ : ℝ) (ν : mixedTreeChargeSet S c₀)
    (p : ℚ × ℕ × ℤ) (q : AuxiliaryPoint S) : ℂ :=
  mixedTreeSeparatedSum c₀ ν p.1 p.2.1 p.2.2 q.2 *
    auxiliaryMonomial q.1 (mixedSeparatedMonomial c₀ (some (ν, p.1, p.2.1, p.2.2)))

theorem auxiliaryResidue_normal_of_bound {S : MixedSpec} (c₀ : ℝ)
    (ν : mixedTreeChargeSet S c₀) (Bs : Finset ℚ) (c : ℕ) (ρ r M : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hrρ : r < ρ) (hM : 0 ≤ M)
    (U : Set (AuxiliaryPoint S)) (hU : IsOpen U)
    (hL : ∀ q ∈ U, q.1 3 ≠ 0) (hH : ∀ q ∈ U, q.1 5 ≠ 0)
    (hratio : ∀ q ∈ U, ‖q.1 4 / q.1 3‖ ≤ r)
    (hcoeff : ∀ B l e q, q ∈ U → ‖mixedTreeSeparatedSum c₀ ν B l e q.2‖ ≤ M / ρ ^ e.toNat)
    (hsupp : ∀ B l e, (B ∉ Bs ∨ c ≤ l ∨ e < -(c : ℤ)) →
      ∀ x : MixedCoefficientPoint S, mixedTreeSeparatedSum c₀ ν B l e x = 0) :
    NormallySummableOn (auxiliaryResidueTerm c₀ ν) U := by
  classical
  let u : ℚ × ℕ × ℤ → ℝ := fun p =>
    if p.1 ∈ Bs ∧ p.2.1 < c then laurentMajorant c ρ r p.2.2 else 0
  have hup : ∀ p, 0 ≤ u p := by
    intro p
    dsimp [u]
    split_ifs
    · exact laurentMajorant_nonneg c hρ.le hr.le _
    · exact le_rfl
  have hu : Summable u := by
    apply summable_real_finite_outer (fun B p => u (B, p)) Bs
      (fun B p => hup (B, p))
    · intro B hB p
      simp [u, hB]
    · intro B
      apply summable_real_finite_outer (fun l e => u (B, l, e)) (Finset.range c)
        (fun l e => hup (B, l, e))
      · intro l hl e
        have hh : ¬l < c := by simpa only [Finset.mem_range] using hl
        simp [u, hh]
      · intro l
        by_cases hh : B ∈ Bs ∧ l < c
        · simpa [u, hh] using laurentMajorant_summable c hρ hr hrρ
        · simp only [u, hh, if_false]
          exact summable_zero
  let g := fun q : AuxiliaryPoint S => M * auxiliaryEnvelope c₀ ν Bs c r q.1
  have hg : ContinuousOn g U := by
    intro q hq
    exact (continuousAt_const.mul
      ((auxiliaryEnvelope_continuousAt c₀ ν Bs c r q.1 (hL q hq) (hH q hq)).comp
        continuousAt_fst)).continuousWithinAt
  apply normallySummableOn_of_continuous_majorant hU hu hup hg
  intro p q hq
  rcases p with ⟨B, l, e⟩
  by_cases hBl : B ∈ Bs ∧ l < c
  · by_cases he : -(c : ℤ) ≤ e
    · change ‖mixedTreeSeparatedSum c₀ ν B l e q.2 *
        auxiliaryMonomial q.1 (mixedSeparatedMonomial c₀ (some (ν, B, l, e)))‖ ≤ _
      simp only [u, hBl, if_true, laurentMajorant, he]
      rw [norm_mul]
      have hpre : ‖mixedTreeSeparatedSum c₀ ν B l e q.2‖ *
          ‖auxiliaryMonomial q.1 (mixedSeparatedMonomial c₀ (some (ν, B, l, e)))‖ ≤
          (M / ρ ^ e.toNat) *
            ‖auxiliaryMonomial q.1 (mixedSeparatedMonomial c₀ (some (ν, B, l, e)))‖ :=
        mul_le_mul_of_nonneg_right (hcoeff B l e q hq) (norm_nonneg _)
      apply hpre.trans
      by_cases hel : (l : ℤ) ≤ e
      · have ht := auxiliaryMonomial_tail_bound c₀ ν B l e hel q.1 (hL q hq) (hratio q hq)
        have heN : (e.toNat : ℤ) = e := by omega
        have hpow : r ^ e.toNat = r ^ e := by rw [← zpow_natCast, heN]
        calc
          _ ≤ (M / ρ ^ e.toNat) *
              (‖auxiliaryExponential c₀ ν B q.1‖ * ‖q.1 3‖ ^ l * r ^ e.toNat) :=
            mul_le_mul_of_nonneg_left ht (by positivity)
          _ = (r ^ e / ρ ^ e.toNat) *
              (M * (‖auxiliaryExponential c₀ ν B q.1‖ * ‖q.1 3‖ ^ l)) := by rw [hpow]; ring
          _ ≤ (r ^ e / ρ ^ e.toNat) * g q :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (auxiliaryEnvelope_tail_le c₀ ν Bs c hr B hBl.1 l hBl.2 q.1) hM) (by positivity)
      · have hef : e ∈ Finset.Icc (-(c : ℤ)) (c : ℤ) := Finset.mem_Icc.mpr ⟨he, by omega⟩
        have hrpow : r ^ e ≠ 0 := (zpow_pos hr e).ne'
        calc
          _ = (r ^ e / ρ ^ e.toNat) *
              (M * (‖auxiliaryMonomial q.1 (mixedSeparatedMonomial c₀ (some (ν, B, l, e)))‖ /
                r ^ e)) := by field_simp
          _ ≤ (r ^ e / ρ ^ e.toNat) * g q :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (auxiliaryEnvelope_head_le c₀ ν Bs c hr B hBl.1 l hBl.2 e hef q.1) hM)
              (by positivity)
    · have hz := hsupp B l e (Or.inr (Or.inr (lt_of_not_ge he))) q.2
      simp only [auxiliaryResidueTerm, hz, zero_mul, norm_zero, u, hBl, if_true,
        laurentMajorant, he, if_false]
      simp
  · have hout : B ∉ Bs ∨ c ≤ l := by
      by_cases hB : B ∈ Bs
      · exact Or.inr (le_of_not_gt (fun hl => hBl ⟨hB, hl⟩))
      · exact Or.inl hB
    have hz := hsupp B l e (hout.elim Or.inl (fun h => Or.inr (Or.inl h))) q.2
    simp only [auxiliaryResidueTerm, hz, zero_mul, norm_zero, u, hBl, if_false, zero_mul]
    exact le_rfl

end Hilbert16.MixedLayers.MixedSepExpansion
