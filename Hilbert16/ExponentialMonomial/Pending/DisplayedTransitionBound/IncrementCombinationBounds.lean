import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundIncrementValue
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.ScaleJets
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Weighted bounds for the actual increments -/

noncomputable section

open Classical
open scoped BigOperators

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m}

/-- Bound the positive exponent directly from increment jets. -/
theorem positiveRoomExponent_subJetBound_increments
    (hnext : j.val + 1 < m) (τ : TaylorTerm m j.val)
    (s : CurrentRoom C sign j) (S : CurrentRoom C sign ⟨j.val + 1, hnext⟩)
    {x : ComplexSpace (n + k)} (hxs : x ∈ s.domain) (hxS : x ∈ S.domain)
    (word : List (ComplexDerivativeSlot (n + k))) {Ai As : ℝ}
    (hinc : ∀ l, SubJetBound (backgroundRoomIncrement hnext l s S) x word Ai)
    (hdiff : ∀ l, j < l → SubJetBound
      (fun y => s.scaleValue l y - S.scaleValue l y) x word As) :
    SubJetBound (positiveRoomExponent hnext τ s S) x word
      ((2 : ℝ) ^ word.length * ((∑ l, ‖(τ.background l : ℂ)‖) * Ai +
        (∑ l ∈ Finset.univ.filter (j < ·), ‖(τ.rate l : ℂ)‖) * As)) := by
  let U := s.domain ∩ S.domain
  have hU : IsOpen U := s.domain_open.inter S.domain_open
  have hx : x ∈ U := ⟨hxs, hxS⟩
  have hbs : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (backgroundRoomIncrement hnext l s S) U := by
    intro l
    exact ((currentRoom_background_value_smooth s l).mono Set.inter_subset_left).sub
      ((currentRoom_background_value_smooth S l).mono Set.inter_subset_right)
  have hss : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => s.scaleValue l y - S.scaleValue l y) U := by
    intro l
    exact ((s.scale_smooth l).mono Set.inter_subset_left).sub
      ((S.scale_smooth l).mono Set.inter_subset_right)
  have hb := subJetBound_finset_sum Finset.univ hU
    (fun l _ => contDiffOn_const.mul (hbs l)) hx
    (fun l _ => subJetBound_const_mul hU (hbs l) hx (τ.background l : ℂ) (hinc l))
  have hs := subJetBound_finset_sum (Finset.univ.filter (j < ·)) hU
    (fun l _ => contDiffOn_const.mul (hss l)) hx
    (fun l hl => subJetBound_const_mul hU (hss l) hx (τ.rate l : ℂ)
      (hdiff l (Finset.mem_filter.mp hl).2))
  have hsub := subJetBound_sub hU
    (ContDiffOn.sum fun l _ => contDiffOn_const.mul (hbs l))
    (ContDiffOn.sum fun l _ => contDiffOn_const.mul (hss l)) hx hb hs
  apply hsub.mono
  apply le_of_eq
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Bound the exponent value using the actual small increments. -/
theorem positiveRoomExponent_norm_le_increments
    (hnext : j.val + 1 < m) (τ : TaylorTerm m j.val)
    (s : CurrentRoom C sign j) (S : CurrentRoom C sign ⟨j.val + 1, hnext⟩)
    (x : ComplexSpace (n + k)) {Ai As : ℝ}
    (hinc : ∀ l, ‖backgroundRoomIncrement hnext l s S x‖ ≤ Ai)
    (hdiff : ∀ l, j < l → ‖s.scaleValue l x - S.scaleValue l x‖ ≤ As) :
    ‖positiveRoomExponent hnext τ s S x‖ ≤
      (∑ l, ‖(τ.background l : ℂ)‖) * Ai +
        (∑ l ∈ Finset.univ.filter (j < ·), ‖(τ.rate l : ℂ)‖) * As := by
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · calc
      _ ≤ ∑ l, ‖(τ.background l : ℂ) * backgroundRoomIncrement hnext l s S x‖ := norm_sum_le _ _
      _ ≤ ∑ l, ‖(τ.background l : ℂ)‖ * Ai := by
        apply Finset.sum_le_sum
        intro l _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hinc l) (norm_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  · calc
      _ ≤ ∑ l ∈ Finset.univ.filter (j < ·),
          ‖(τ.rate l : ℂ) * (s.scaleValue l x - S.scaleValue l x)‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.univ.filter (j < ·), ‖(τ.rate l : ℂ)‖ * As := by
        apply Finset.sum_le_sum
        intro l hl
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hdiff l (Finset.mem_filter.mp hl).2) (norm_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm

end Hilbert16.ExponentialMonomial
