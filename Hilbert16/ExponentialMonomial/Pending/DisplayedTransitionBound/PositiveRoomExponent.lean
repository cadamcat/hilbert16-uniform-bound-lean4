import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundIncrementValue
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleJetUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.FringeDeterminationClose
import Hilbert16.ExponentialMonomial.ScaleJets
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # The actual positive exponent of a band transition -/

noncomputable section

open Classical
open scoped BigOperators

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m}

/-- The background increments and retained scale differences left after
extracting the current weight and the next-band base term. -/
def positiveRoomExponent (hnext : j.val + 1 < m) (τ : TaylorTerm m j.val)
    (s : CurrentRoom C sign j) (S : CurrentRoom C sign ⟨j.val + 1, hnext⟩)
    (x : ComplexSpace (n + k)) : ℂ :=
  (∑ l, (τ.background l : ℂ) * backgroundRoomIncrement hnext l s S x) -
    ∑ l ∈ Finset.univ.filter (j < ·),
      (τ.rate l : ℂ) * (s.scaleValue l x - S.scaleValue l x)

/-- Background representatives are smooth on their common current room. -/
theorem currentRoom_background_value_smooth (s : CurrentRoom C sign j) (l : Fin m) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((C.background sign j l).value (s.background l)) s.domain :=
  ((C.background sign j l).smooth (s.background l)).mono
    (fun x hx => ((s.mem_domain x).mp hx).2 l)

/-- Smoothness on the actual intersection of the two adjacent rooms. -/
theorem positiveRoomExponent_smooth (hnext : j.val + 1 < m) (τ : TaylorTerm m j.val)
    (s : CurrentRoom C sign j) (S : CurrentRoom C sign ⟨j.val + 1, hnext⟩) :
    ContDiffOn ℝ (⊤ : ℕ∞) (positiveRoomExponent hnext τ s S) (s.domain ∩ S.domain) := by
  apply ContDiffOn.sub
  · apply ContDiffOn.sum
    intro l _
    exact contDiffOn_const.mul (((currentRoom_background_value_smooth s l).mono Set.inter_subset_left).sub
      ((currentRoom_background_value_smooth S l).mono Set.inter_subset_right))
  · apply ContDiffOn.sum
    intro l _
    exact contDiffOn_const.mul (((s.scale_smooth l).mono Set.inter_subset_left).sub
      ((S.scale_smooth l).mono Set.inter_subset_right))

/-- Finite weighted sums of the actual increments and differences keep the
same exponent loss; all other costs enter the fixed prefactor. -/
theorem positiveRoomExponent_subJetBound
    (hnext : j.val + 1 < m) (τ : TaylorTerm m j.val)
    (s : CurrentRoom C sign j) (S : CurrentRoom C sign ⟨j.val + 1, hnext⟩)
    {x : ComplexSpace (n + k)} (hxs : x ∈ s.domain) (hxS : x ∈ S.domain)
    (word : List (ComplexDerivativeSlot (n + k))) {Bb Bs : ℝ}
    (hbg : ∀ l, SubJetBound ((C.background sign j l).value (s.background l)) x word Bb)
    (hbgS : ∀ l, SubJetBound
      ((C.background sign ⟨j.val + 1, hnext⟩ l).value (S.background l)) x word Bb)
    (hscale : ∀ l, j < l → SubJetBound (s.scaleValue l) x word Bs)
    (hscaleS : ∀ l, j < l → SubJetBound (S.scaleValue l) x word Bs) :
    SubJetBound (positiveRoomExponent hnext τ s S) x word
      ((2 : ℝ) ^ word.length *
        ((∑ l, ‖(τ.background l : ℂ)‖) * (Bb + Bb) +
          (∑ l ∈ Finset.univ.filter (j < ·), ‖(τ.rate l : ℂ)‖) * (Bs + Bs))) := by
  let U := s.domain ∩ S.domain
  have hU : IsOpen U := s.domain_open.inter S.domain_open
  have hx : x ∈ U := ⟨hxs, hxS⟩
  have hbsmooth : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (backgroundRoomIncrement hnext l s S) U := by
    intro l
    exact ((currentRoom_background_value_smooth s l).mono Set.inter_subset_left).sub
      ((currentRoom_background_value_smooth S l).mono Set.inter_subset_right)
  have hssmooth : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => s.scaleValue l y - S.scaleValue l y) U := by
    intro l
    exact ((s.scale_smooth l).mono Set.inter_subset_left).sub
      ((S.scale_smooth l).mono Set.inter_subset_right)
  have hb : ∀ l, SubJetBound (backgroundRoomIncrement hnext l s S) x word (Bb + Bb) := by
    intro l
    exact subJetBound_sub hU ((currentRoom_background_value_smooth s l).mono Set.inter_subset_left)
      ((currentRoom_background_value_smooth S l).mono Set.inter_subset_right) hx (hbg l) (hbgS l)
  have hs : ∀ l, j < l → SubJetBound
      (fun y => s.scaleValue l y - S.scaleValue l y) x word (Bs + Bs) := by
    intro l hl
    exact subJetBound_sub hU ((s.scale_smooth l).mono Set.inter_subset_left)
      ((S.scale_smooth l).mono Set.inter_subset_right) hx (hscale l hl) (hscaleS l hl)
  have hsumB := subJetBound_finset_sum Finset.univ hU
    (fun l _ => contDiffOn_const.mul (hbsmooth l)) hx
    (fun l _ => subJetBound_const_mul hU (hbsmooth l) hx (τ.background l : ℂ) (hb l))
  have hsumS := subJetBound_finset_sum (Finset.univ.filter (j < ·)) hU
    (fun l _ => contDiffOn_const.mul (hssmooth l)) hx
    (fun l hl => subJetBound_const_mul hU (hssmooth l) hx (τ.rate l : ℂ)
      (hs l (Finset.mem_filter.mp hl).2))
  have hsub := subJetBound_sub hU
    (ContDiffOn.sum fun l _ => contDiffOn_const.mul (hbsmooth l))
    (ContDiffOn.sum fun l _ => contDiffOn_const.mul (hssmooth l)) hx hsumB hsumS
  apply hsub.mono
  apply le_of_eq
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Value control only uses actual background bounds and closeness of the
adjacent determinations, independently of the derivative estimate. -/
theorem positiveRoomExponent_norm_le
    (hnext : j.val + 1 < m) (τ : TaylorTerm m j.val)
    (s : CurrentRoom C sign j) (S : CurrentRoom C sign ⟨j.val + 1, hnext⟩)
    (x : ComplexSpace (n + k)) {Bb : ℝ} (hBb : 0 ≤ Bb)
    (hbg : ∀ l, ‖(C.background sign j l).value (s.background l) x‖ ≤ Bb)
    (hbgS : ∀ l, ‖(C.background sign ⟨j.val + 1, hnext⟩ l).value (S.background l) x‖ ≤ Bb)
    (hclose : ∀ l, j < l → ‖s.scaleValue l x - S.scaleValue l x‖ ≤ 1) :
    ‖positiveRoomExponent hnext τ s S x‖ ≤
      (∑ l, ‖(τ.background l : ℂ)‖) * (Bb + Bb) +
        ∑ l ∈ Finset.univ.filter (j < ·), ‖(τ.rate l : ℂ)‖ := by
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · calc
      _ ≤ ∑ l, ‖(τ.background l : ℂ) * backgroundRoomIncrement hnext l s S x‖ := norm_sum_le _ _
      _ ≤ ∑ l, ‖(τ.background l : ℂ)‖ * (Bb + Bb) := by
        apply Finset.sum_le_sum
        intro l _
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (norm_sub_le _ _).trans (add_le_add (hbg l) (hbgS l))
      _ = _ := (Finset.sum_mul _ _ _).symm
  · calc
      _ ≤ ∑ l ∈ Finset.univ.filter (j < ·),
          ‖(τ.rate l : ℂ) * (s.scaleValue l x - S.scaleValue l x)‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.univ.filter (j < ·), ‖(τ.rate l : ℂ)‖ := by
        apply Finset.sum_le_sum
        intro l hl
        rw [norm_mul]
        simpa using mul_le_mul_of_nonneg_left (hclose l (Finset.mem_filter.mp hl).2)
          (norm_nonneg (τ.rate l : ℂ))

end Hilbert16.ExponentialMonomial
