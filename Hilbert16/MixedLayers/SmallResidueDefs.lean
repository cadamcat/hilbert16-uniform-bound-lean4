import Mathlib.Algebra.Order.Antidiag.Pi
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionResiduePolynomial
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.MixedLayers.SeparatedRecipe
/-! # Retained rational coefficients of small damping -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The normalized jet of a reciprocal product, written as a finite coefficient sum.
Source: `08-mixed.tex:546–561`. -/
def reciprocalProductJet {I : Type*} [DecidableEq I] (J : Finset I) (d : I → ℂ) (q : ℕ) : ℂ :=
  (-1 : ℂ) ^ q * (∏ j ∈ J, (d j)⁻¹) *
    ∑ u ∈ Finset.piAntidiag J q, ∏ j ∈ J, ((d j)⁻¹) ^ u j

/-- The pole-free room of the unequal-main-charge factors, with the true ratio `h` retained.
Source: `08-mixed.tex:536–553,664–675`. -/
def mixedSmallPoleRoom {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ) (B : ℚ) : Set ℂ :=
  {h | ∀ j ∉ mixedCollisionCluster cost c₀ ν,
    ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + (((cost j).2 - B : ℚ) : ℂ) * h ≠ 0}

/-- A normalized `w` jet of the unequal-main-charge factors, without expanding in `h`.
Source: `08-mixed.tex:529–553`. -/
def mixedSmallOuterJet {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ) (B : ℚ)
    (u : ℕ) (h : ℂ) : ℂ :=
  reciprocalProductJet (Finset.univ \ mixedCollisionCluster cost c₀ ν)
    (fun j => ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + (((cost j).2 - B : ℚ) : ℂ) * h) u

/-- One regular component after the explicit powers of `C=1/h` are extracted.
The index `k` distributes the residue derivative to the equal-main-charge factors.
Source: `08-mixed.tex:529–553,737–746`. -/
def mixedSmallResidueComponent {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ) (B : ℚ)
    (l k : ℕ) (h : ℂ) : ℂ :=
  iteratedDeriv k (mixedInnerFactor cost c₀ ν B) 0 / (k.factorial : ℂ) *
    mixedSmallOuterJet cost c₀ ν B ((mixedSlopeGroup cost c₀ ν B).card - 1 - l - k) h /
      (l.factorial : ℂ)

/-- The actual retained coefficient of `exp(-ν L-B H) L^l`, as a finite Laurent sum in `h`.
The exponential shift is kept outside this function.
Source: `08-mixed.tex:529–553,689–693`. -/
def mixedSmallRetainedCoefficient {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ) (B : ℚ)
    (l : ℕ) (h : ℂ) : ℂ :=
  ∑ k ∈ Finset.range ((mixedSlopeGroup cost c₀ ν B).card - l),
    (h⁻¹) ^ ((mixedCollisionCluster cost c₀ ν \ mixedSlopeGroup cost c₀ ν B).card + k) *
      mixedSmallResidueComponent cost c₀ ν B l k h

/-- The formal Laurent coefficient obtained from the regular components.
Source: `08-mixed.tex:707–768`. -/
def mixedSmallLaurentCoefficient {r : ℕ} (cost : MixedCostList r) (c₀ ν : ℝ) (B : ℚ)
    (l : ℕ) (e : ℤ) : ℂ :=
  ∑ k ∈ Finset.range ((mixedSlopeGroup cost c₀ ν B).card - l),
    if 0 ≤ e + ((mixedCollisionCluster cost c₀ ν \ mixedSlopeGroup cost c₀ ν B).card : ℤ) + k then
      iteratedDeriv (e + ((mixedCollisionCluster cost c₀ ν \ mixedSlopeGroup cost c₀ ν B).card : ℤ) + k).toNat
        (mixedSmallResidueComponent cost c₀ ν B l k) 0 /
        ((e + ((mixedCollisionCluster cost c₀ ν \ mixedSlopeGroup cost c₀ ν B).card : ℤ) + k).toNat.factorial : ℂ)
    else 0

/-- Exact finite residue calculus used before summing the analytic tree weights.
Every ratio-dependent function here is fixed by the original cost list.
Source: `08-mixed.tex:529–565,707–768`. -/
structure MixedSmallResidueCalculus where
  /-- Source: `08-mixed.tex:536–553`. -/
  room_open : ∀ {r : ℕ} (cost : MixedCostList r) c₀ ν B,
    IsOpen (mixedSmallPoleRoom cost c₀ ν B)
  /-- Source: `08-mixed.tex:737–746`. -/
  zero_mem : ∀ {r : ℕ} (cost : MixedCostList r) c₀ ν B,
    (0 : ℂ) ∈ mixedSmallPoleRoom cost c₀ ν B
  /-- Source: `08-mixed.tex:529–553`. -/
  outerJet_eq : ∀ {r : ℕ} (cost : MixedCostList r) c₀ ν B u h,
    h ∈ mixedSmallPoleRoom cost c₀ ν B →
    mixedSmallOuterJet cost c₀ ν B u h =
      iteratedDeriv u (fun w => mixedOuterFactor cost c₀ ν B (w, h)) 0 / (u.factorial : ℂ)
  /-- Source: `08-mixed.tex:546–565`. -/
  outerJet_bound : ∀ {r : ℕ} (cost : MixedCostList r) c₀ ν B u h,
    let J := Finset.univ \ mixedCollisionCluster cost c₀ ν
    let d := fun j => ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + (((cost j).2 - B : ℚ) : ℂ) * h
    ‖mixedSmallOuterJet cost c₀ ν B u h‖ ≤
      (∏ j ∈ J, ‖(d j)⁻¹‖) * (∑ j ∈ J, ‖(d j)⁻¹‖) ^ u
  /-- Source: `08-mixed.tex:529–553,737–746`. -/
  component_analytic : ∀ {r : ℕ} (cost : MixedCostList r) c₀ ν B l k,
    AnalyticOnNhd ℂ (mixedSmallResidueComponent cost c₀ ν B l k)
      (mixedSmallPoleRoom cost c₀ ν B)
  /-- Source: `08-mixed.tex:707–746`. -/
  component_taylor : ∀ {r : ℕ} (cost : MixedCostList r) c₀ ν B l k q,
    iteratedDeriv q (mixedSmallResidueComponent cost c₀ ν B l k) 0 / (q.factorial : ℂ) =
      iteratedDeriv k (mixedInnerFactor cost c₀ ν B) 0 / (k.factorial : ℂ) *
        taylorCoeffTwo (mixedOuterFactor cost c₀ ν B)
          ((mixedSlopeGroup cost c₀ ν B).card - 1 - l - k) q / (l.factorial : ℂ)
  /-- Source: `08-mixed.tex:707–768`. -/
  laurent_eq : ∀ {r : ℕ} (cost : MixedCostList r) c₀ ν B l e,
    mixedSmallLaurentCoefficient cost c₀ ν B l e = mixedSeparatedCoefficient cost c₀ ν B l e
  /-- Source: `08-mixed.tex:529–553`. -/
  residue_eq : ∀ {r : ℕ} (cost : MixedCostList r) c₀ ν B h L,
    h ≠ 0 → h ∈ mixedSmallPoleRoom cost c₀ ν B → (mixedSlopeGroup cost c₀ ν B).Nonempty →
    convolutionResiduePolynomial
      (fun j => (mixedMainCost cost c₀ j : ℂ) + ((cost j).2 : ℂ) * h)
      ((ν : ℂ) + (B : ℂ) * h) L =
      ∑ l ∈ Finset.range (mixedSlopeGroup cost c₀ ν B).card,
        L ^ l * mixedSmallRetainedCoefficient cost c₀ ν B l h

end Hilbert16.MixedLayers
