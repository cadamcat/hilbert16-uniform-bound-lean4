import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.CleanRoom.ExponentialAtoms
/-! # Evaluation of displayed coefficients at the interpolated points -/

noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Exponential

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} (γ : Space m) {D : PacketData C}
  {Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b (D.plan Q).working ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}
  {items : List (PacketAtom C)} {points : ι → ℂ} {cost : ComplexPathLiftControl}
  (L : ComplexPacketLiftFamily A E items points cost) (q : ι)

theorem label_target (held : LiftedPrefix L) (s : Bool) (a : PacketLabel m)
    (old : points q ∈ displayedLabelRoom (A.test q) s a) :
    points q ∈ displayedLabelRoom (L.family.test q) s a ∧
    ∃ j, points q ∈ ((L.family.test q).geometry.room s j).domain := by
  by_cases h : a.1.val < m
  · simp only [displayedLabelRoom,dite_eq_left h] at old ⊢
    have next := held.bands q s _ old
    exact ⟨next,_,next⟩
  · simp only [displayedLabelRoom,dite_eq_right h,mem_iUnion] at old ⊢
    obtain ⟨j,hj⟩ := old
    exact ⟨⟨j,held.bands q s j hj⟩,j,held.bands q s j hj⟩

variable {R S : PacketRequest m n k b}
  (h : (displayedSourceRequest F C γ (coeff C) (rep C) R).Refines (D.plan Q).working)
  (h' : (displayedSourceRequest F C γ (coeff C) (rep C) S).Refines (D.plan L.request).working)

end Hilbert16.CleanRoom.Calculation.Exponential
