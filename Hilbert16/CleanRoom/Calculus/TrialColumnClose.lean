import Hilbert16.CleanRoom.Calculus.SolvedGeometry
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.TrialReadiness
import Hilbert16.CleanRoom.Calculus.ColumnTaylorClose
/-! # The column of a trial point

A curve over a trial, with the real background of the chart near the point, has the real jets of the reference
member at the point up to the order of the trials. Its Taylor determination is then close, on the column of the
point, to the determinations of the member, to the power of the height after that order. A determination which
agrees with the Taylor determination off a region, and is closer to it there than a determination whose gap is a
high power of the height, is close to the member's determinations as well.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–77,663–694,795–855`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A determination which agrees with a regular one off a region, and on the region is closer to it than one whose
gap is a high power of the height, is as close as the regular one to any determination, up to that power. -/
theorem closeOff_columnClose {P : FreePath F} {D₀ S D : BandDetermination P} {U : Set ℂ} {p : Fin m}
    (close : CloseOff D₀ S U p D) {Cg : ℝ} {T : ℕ} (Cg0 : 0 ≤ Cg) (deep : 9 ≤ T)
    (gap : ∀ x ∈ U, ∀ i, p ≤ i → ‖S.background x i - D₀.background x i‖ ≤ Cg * |x.im| ^ (T - 1))
    {E : ℂ → ComplexSpace m} {x : ℂ} {i : Fin m} {L₀ : ℝ} (unit : |x.im| ≤ 1)
    (near : ‖D₀.background x i - E x i‖ ≤ L₀ * |x.im| ^ 8) :
    ‖D.background x i - E x i‖ ≤ (Cg + L₀) * |x.im| ^ 8 := by
  have h := close.background_close (f := fun y => Cg * |y.im| ^ (T - 1)) (fun y => by positivity) gap near
  have pw : |x.im| ^ (T - 1) ≤ |x.im| ^ 8 := pow_le_pow_of_le_one (abs_nonneg _) unit (by omega)
  calc _ ≤ Cg * |x.im| ^ (T - 1) + L₀ * |x.im| ^ 8 := h
    _ ≤ Cg * |x.im| ^ 8 + L₀ * |x.im| ^ 8 := add_le_add (mul_le_mul_of_nonneg_left pw Cg0) le_rfl
    _ = _ := by ring

variable {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
  {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι}

end Hilbert16.CleanRoom
