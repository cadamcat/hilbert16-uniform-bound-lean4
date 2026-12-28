import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedAdmitted
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.RoomFit
/-!
# Large mixed rooms of logarithmic specs and their reverses

For a logarithmic spec, an amplitude target below a quarter of the profile
radius and below the variation threshold computed with all `r` layers is
reached by rooms of the spec and of its reverse, with prescribed input
radius, parameter slack and maximal slope.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {nL nR r k : ℕ}

theorem fast_cards_le (D : LogSpecData nL nR r k) :
    ((D.spec.left.fast.card : ℕ) : ℝ) + ((D.spec.right.fast.card : ℕ) : ℝ) ≤ r := by
  have h := Fintype.card_congr D.σ
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  have h1 : D.fastL.card ≤ nL := by
    have := Finset.card_le_univ D.fastL; simpa using this
  have h2 : D.fastR.card ≤ nR := by
    have := Finset.card_le_univ D.fastR; simpa using this
  show ((D.fastL.card : ℕ) : ℝ) + ((D.fastR.card : ℕ) : ℝ) ≤ r
  have : D.fastL.card + D.fastR.card ≤ r := by omega
  exact_mod_cast this

/-- The variation threshold of a logarithmic spec computed with all layers. -/
def bigTarget (D : LogSpecData nL nR r k) (i : ℝ) : ℝ :=
  ((D.stateRadius - i) / 4) /
    ((2 * (D.Amax * (2 * D.factor.bound)) / D.profileRadius * ((r : ℝ) * (2 / D.lower))) + 1)

theorem bigTarget_le (S : MixedSpec) (D : LogSpecData nL nR r k) (hS : S = D.spec)
    (hcards : ((S.left.fast.card : ℕ) : ℝ) + ((S.right.fast.card : ℕ) : ℝ) ≤ r)
    (i : ℝ) (hi : i < D.stateRadius) :
    bigTarget D i ≤ ((S.stateRadius - i) / 4) /
      ((2 * S.field.bound / S.profileRadius *
        ((S.left.fast.card + S.right.fast.card) * (2 / S.fastLower))) + 1) := by
  subst hS
  unfold bigTarget
  have hB := D.factor.bound_positive
  have hA := D.Amax_pos
  have hρ := D.profileRadius_pos
  have hl := D.lower_pos
  set c : ℝ := ((D.spec.left.fast.card : ℕ) : ℝ) + ((D.spec.right.fast.card : ℕ) : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hK : 0 ≤ 2 * (D.Amax * (2 * D.factor.bound)) / D.profileRadius := by positivity
  show ((D.stateRadius - i) / 4) /
      (2 * (D.Amax * (2 * D.factor.bound)) / D.profileRadius * ((r : ℝ) * (2 / D.lower)) + 1) ≤
    ((D.stateRadius - i) / 4) /
      (2 * (D.Amax * (2 * D.factor.bound)) / D.profileRadius * (c * (2 / D.lower)) + 1)
  have h2 : 0 ≤ 2 / D.lower := by positivity
  apply div_le_div_of_nonneg_left (by linarith) (by positivity)
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcards h2) hK
  linarith

/-- The variation threshold decreases with the input radius. -/
theorem bigTarget_anti (D : LogSpecData nL nR r k) {i i' : ℝ} (h : i' ≤ i) :
    bigTarget D i ≤ bigTarget D i' := by
  unfold bigTarget
  have hB := D.factor.bound_positive
  have hA := D.Amax_pos
  have hρ := D.profileRadius_pos
  have hl := D.lower_pos
  have hden : 0 < 2 * (D.Amax * (2 * D.factor.bound)) / D.profileRadius *
      ((r : ℝ) * (2 / D.lower)) + 1 := by positivity
  apply div_le_div_of_nonneg_right _ hden.le
  linarith

/-- Large rooms of a logarithmic spec and of its reverse. -/
theorem big_rooms (D : LogSpecData nL nR r k) (b i p m : ℝ) (hb : 0 < b)
    (hb2 : b ≤ D.profileRadius / 4) (hb3 : b ≤ bigTarget D i)
    (hi : 0 < i) (hiR : i < D.stateRadius) (hp : 0 < p) (hpR : p < D.parameterRadius)
    (hm : D.slope + 1 < m) (hiF : i < D.stateRadius / 3) (hpF : 2 * p ≤ D.parameterRadius) :
    ∃ M1 : MixedRoom D.spec, ∃ M2 : MixedRoom D.reverse.spec,
      b ≤ M1.amp ∧ M1.pSlack = p ∧ M1.maxSlope = m ∧
      b ≤ M2.amp ∧ M2.pSlack = p ∧ M2.maxSlope = m ∧ RoomFit M1 ∧ RoomFit M2 := by
  obtain ⟨M1, h1, _, hi1, hp1, hm1⟩ := MixedRoom.exists_amp_between D.spec (2 * b) b i p m
    (by linarith) hb (by linarith) hb2
    (hb3.trans (bigTarget_le _ D rfl (fast_cards_le D) i hiR)) hi hiR hp hpR hm
  have hrev : bigTarget D i = bigTarget D.reverse i := rfl
  obtain ⟨M2, h2, _, hi2, hp2, hm2⟩ := MixedRoom.exists_amp_between D.reverse.spec (2 * b) b i p m
    (by linarith) hb (by linarith) hb2
    ((hb3.trans_eq hrev).trans (bigTarget_le _ D.reverse rfl (fast_cards_le D.reverse) i hiR))
    hi hiR hp hpR hm
  refine ⟨M1, M2, h1, hp1, hm1, h2, hp2, hm2, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hi1]; exact hiF
  · rw [hp1]; exact hpF
  · rw [hi2]; exact hiF
  · rw [hp2]; exact hpF

#print axioms big_rooms

end Hilbert16.TerminalAnnuli
