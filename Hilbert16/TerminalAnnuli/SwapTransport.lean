import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitAtlasEq
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLitAssembly
import Hilbert16.TerminalAnnuli.SwapData
import Hilbert16.TerminalAnnuli.SwapPiece
/-!
# Swapped witnesses reuse the original literal presentation

The exchanged piece has the same region as the original piece, with clock
and state exchanged. A literal chart presentation of the original piece
therefore serves the exchanged piece with the two chart slots exchanged.
The exchanged chart atlas is the literal atlas of that swapped witness,
and likewise for the reversed clock.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The swapped tie witness reusing the original presentation. -/
def swapWitness (L0 : LiteralChartPresentation P) {ε : ℝ}
    (ND : AnnulusData P ε) (hm : ND.statePower = 1) (hc : ND.clockPower = 0)
    (hε : ε ≤ 1 / 2) (s : ℚ) (hs : s = 1 ∨ s = -1) :
    LitWitness L0 (swapPiece ND hm hc hε) where
  T := ⟨s, 1, hs, Or.inl rfl, true⟩
  identity := by
    intro V hV j z hz hd
    have hzP : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region := hz
    have h1 := L0.slot_clock V hV j z hzP hd.1
    have h2 := L0.slot_state V hV j z hzP hd.1
    have eA : L0.slotA ⟨s, 1, hs, Or.inl rfl, true⟩ j = L0.stateSlot j := rfl
    have eB : L0.slotB ⟨s, 1, hs, Or.inl rfl, true⟩ j = L0.clockSlot j := rfl
    rw [eA, eB]
    simp only [Rat.cast_one, one_mul]
    constructor
    · rw [h2]
      rfl
    · rw [h1]
      rfl
  covered := by
    intro V hV z hz
    have hzP : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region := hz
    exact L0.covered_pos ND.positive_state V hV z hzP

#print axioms swapWitness

/-- The exchanged atlas is the literal atlas of the swapped witness. -/
theorem swapAtlas_eq (L0 : LiteralChartPresentation P) {ε : ℝ}
    (N : AnnulusForm P ε) (hε : ε < N.factor.radius / 4) (hε0 : 0 ≤ ε)
    (hm : (formData N hε hε0).statePower = 1)
    (hc : (formData N hε hε0).clockPower = 0) (hε2 : ε ≤ 1 / 2) :
    swapAtlas (hm := hm) (hc := hc) (hε := hε2) (presAtlas L0 N) 1 (Or.inl rfl) =
      litAtlas L0 (swapWitness L0 (formData N hε hε0) hm hc hε2 1 (Or.inl rfl)) := by
  have eBaseA : ∀ j : Fin L0.count,
      L0.slotA ⟨(1 : ℚ), 1, Or.inl rfl, Or.inl rfl, false⟩ j = L0.clockSlot j := fun _ => rfl
  have eBaseB : ∀ j : Fin L0.count,
      L0.slotB ⟨(1 : ℚ), 1, Or.inl rfl, Or.inl rfl, false⟩ j = L0.stateSlot j := fun _ => rfl
  have eSwapA : ∀ j : Fin L0.count,
      L0.slotA ⟨(1 : ℚ), 1, Or.inl rfl, Or.inl rfl, true⟩ j = L0.stateSlot j := fun _ => rfl
  have eSwapB : ∀ j : Fin L0.count,
      L0.slotB ⟨(1 : ℚ), 1, Or.inl rfl, Or.inl rfl, true⟩ j = L0.clockSlot j := fun _ => rfl
  unfold swapAtlas presAtlas litAtlas baseWitness swapWitness
  congr 1
  · funext j x
    simp only [Rat.cast_one, one_mul, eBaseB, eSwapA]
  · funext j x
    simp only [Rat.cast_one, one_mul, eBaseA, eSwapB]

#print axioms swapAtlas_eq

/-- The reversed exchanged atlas is the literal atlas of the negated swapped witness. -/
theorem swapAtlas_neg_eq (L0 : LiteralChartPresentation P) {ε : ℝ}
    (N : AnnulusForm P ε) (hε : ε < N.factor.radius / 4) (hε0 : 0 ≤ ε)
    (hm : (formData N hε hε0).statePower = 1)
    (hc : (formData N hε hε0).clockPower = 0) (hε2 : ε ≤ 1 / 2) :
    (swapAtlas (hm := hm) (hc := hc) (hε := hε2) (presAtlas L0 N) 1 (Or.inl rfl)).neg =
      litAtlas L0 (swapWitness L0 (formData N hε hε0) hm hc hε2 (-1) (Or.inr rfl)) := by
  have eBaseA : ∀ j : Fin L0.count,
      L0.slotA ⟨(1 : ℚ), 1, Or.inl rfl, Or.inl rfl, false⟩ j = L0.clockSlot j := fun _ => rfl
  have eBaseB : ∀ j : Fin L0.count,
      L0.slotB ⟨(1 : ℚ), 1, Or.inl rfl, Or.inl rfl, false⟩ j = L0.stateSlot j := fun _ => rfl
  have eSwapA : ∀ j : Fin L0.count,
      L0.slotA ⟨(-1 : ℚ), 1, Or.inr rfl, Or.inl rfl, true⟩ j = L0.stateSlot j := fun _ => rfl
  have eSwapB : ∀ j : Fin L0.count,
      L0.slotB ⟨(-1 : ℚ), 1, Or.inr rfl, Or.inl rfl, true⟩ j = L0.clockSlot j := fun _ => rfl
  unfold LogChartAtlas.neg swapAtlas presAtlas litAtlas baseWitness swapWitness
  congr 1
  · funext j x
    simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_mul, eBaseB, eSwapA]
  · funext j x
    simp only [Rat.cast_one, one_mul, eBaseA, eSwapB]

#print axioms swapAtlas_neg_eq

end Hilbert16.TerminalAnnuli
