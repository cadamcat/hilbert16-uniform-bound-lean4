import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BinWindowDerivatives
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.SmoothJetNorm
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
/-! # Independent jets of two bin sums -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint

/-- Obtain `Cb ≥ 1` from `exists_binWindow_iteratedFDeriv_bound N`.
For each of the four outer indices apply it to the inner bin coordinate,
giving smoothness on `U` and derivative envelope `(Cb*M)*D^r`.
Apply it again to the outer bin coordinate. Bound the independent jet by
the iterated derivative and use `D ≥ 1`, taking `C := Cb*Cb`.
Source: `06-additive.tex:1279–1384,1436–1450`; `04-calculus.tex:280–313`. -/
theorem exists_doubleBinWindow_independentJet_bound (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (d : ℕ) (U : Set (ComplexSpace d)) (LQ Lq : ComplexSpace d → ℝ)
        (term : ℤ → ℤ → ComplexSpace d → ℂ) (x : ComplexSpace d) (M D : ℝ),
        IsOpen U → x ∈ U → ContDiffOn ℝ (⊤ : ℕ∞) LQ U →
        ContDiffOn ℝ (⊤ : ℕ∞) Lq U → 0 ≤ M → 1 ≤ D →
        (∀ y ∈ U, |LQ y - LQ x| < 1 / 2) →
        (∀ y ∈ U, |Lq y - Lq x| < 1 / 2) →
        (∀ r : ℕ, 1 ≤ r → r ≤ N → ‖iteratedFDeriv ℝ r LQ x‖ ≤ D ^ r) →
        (∀ r : ℕ, 1 ≤ r → r ≤ N → ‖iteratedFDeriv ℝ r Lq x‖ ≤ D ^ r) →
        (∀ p ∈ Finset.Icc (⌊LQ x⌋ - 1) (⌊LQ x⌋ + 2),
          ∀ q ∈ Finset.Icc (⌊Lq x⌋ - 1) (⌊Lq x⌋ + 2),
            ContDiffOn ℝ (⊤ : ℕ∞) (term p q) U ∧
              ∀ r : ℕ, r ≤ N → ‖iteratedFDeriv ℝ r (term p q) x‖ ≤ M * D ^ r) →
        ∀ word : List (ComplexDerivativeSlot d), word.length ≤ N →
          ‖complexIndependentJet word
            (fun y => ∑ᶠ p : ℤ, (binBump (LQ y - p) : ℂ) *
              ∑ᶠ q : ℤ, (binBump (Lq y - q) : ℂ) * term p q y) x‖ ≤ C * M * D ^ N := by
  obtain ⟨Cb, hCb1, hCb⟩ := exists_binWindow_iteratedFDeriv_bound N
  let C : ℝ := Cb * Cb
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    nlinarith [hCb1]
  · intro d U LQ Lq term x M D hU hx hLQ hLq hM hD hcloseQ hcloseq
      hQder hqder hterm word hlen
    let inner : ℤ → ComplexSpace d → ℂ := fun p y =>
      ∑ᶠ q : ℤ, (binBump (Lq y - q) : ℂ) * term p q y
    have hinner (p : ℤ) (hp : p ∈ Finset.Icc (⌊LQ x⌋ - 1) (⌊LQ x⌋ + 2)) :
        ContDiffOn ℝ (⊤ : ℕ∞) (inner p) U ∧
          ∀ r : ℕ, r ≤ N →
            ‖iteratedFDeriv ℝ r (inner p) x‖ ≤ (Cb * M) * D ^ r := by
      have hterms :
          ∀ q ∈ Finset.Icc (⌊Lq x⌋ - 1) (⌊Lq x⌋ + 2),
            ContDiffOn ℝ (⊤ : ℕ∞) (term p q) U ∧
              ∀ r : ℕ, r ≤ N →
                ‖iteratedFDeriv ℝ r (term p q) x‖ ≤ M * D ^ r := by
        intro q hq
        exact hterm p hp q hq
      exact hCb d U Lq (fun q => term p q) x M D hU hx hLq hM hD
        hcloseq hqder hterms
    have hCbM : 0 ≤ Cb * M := mul_nonneg (le_trans (by norm_num) hCb1) hM
    have houter := hCb d U LQ inner x (Cb * M) D hU hx hLQ hCbM hD
      hcloseQ hQder hinner
    have houterSmooth :
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => ∑ᶠ p : ℤ, (binBump (LQ y - p) : ℂ) *
            ∑ᶠ q : ℤ, (binBump (Lq y - q) : ℂ) * term p q y) U := by
      simpa [inner] using houter.1
    have hjet := complexIndependentJet_norm_le_iteratedFDeriv hU houterSmooth hx word
    have hbound :
        ‖iteratedFDeriv ℝ word.length
          (fun y => ∑ᶠ p : ℤ, (binBump (LQ y - p) : ℂ) *
            ∑ᶠ q : ℤ, (binBump (Lq y - q) : ℂ) * term p q y) x‖ ≤
          C * M * D ^ N := by
      have hder := houter.2 word.length hlen
      have hpow : D ^ word.length ≤ D ^ N := pow_le_pow_right₀ hD hlen
      have hCM : 0 ≤ C * M := mul_nonneg (by dsimp [C]; positivity) hM
      calc
        ‖iteratedFDeriv ℝ word.length
            (fun y => ∑ᶠ p : ℤ, (binBump (LQ y - p) : ℂ) * inner p y) x‖ ≤
            Cb * (Cb * M) * D ^ word.length := by
          simpa using hder
        _ = C * M * D ^ word.length := by dsimp [C]; ring
        _ ≤ C * M * D ^ N := mul_le_mul_of_nonneg_left hpow hCM
    exact hjet.trans (by simpa [inner] using hbound)

end Hilbert16.AdditiveA
