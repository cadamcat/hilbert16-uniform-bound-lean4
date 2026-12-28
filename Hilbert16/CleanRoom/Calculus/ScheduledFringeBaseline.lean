import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledFringeDisc
import Hilbert16.CleanRoom.Calculus.ScheduledFringePhase
import Hilbert16.CleanRoom.Calculus.ScheduledFringeRoom
import Hilbert16.OwningSymbols.Pending.JoinCostThreshold
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.RawLogarithms
/-! # The source baseline outside the entering collar

No earlier join is active above this edge. The cosine of every
retained index has the additional margin needed to pay for a
secondary cutoff on the short extension.
Source: `03-separation.tex:174–205,959–1004`, `04-calculus.tex:455–489`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTest F n b R} {E : PacketEvaluation C T} {j q : Fin m}
  {s : Bool} {z : ℂ} {M L : ℝ}

theorem fringeBaseline (h : FringePhase T.geometry s j q z.re M)
    (above : fringeFloor T.geometry s j q z.re < signedHeight s z)
    (width : signedHeight s z ≤ (T.geometry.room s j).good z.re + 256 / T.path.rate j z.re ^ 2)
    (logs : ∀ r, r < q → r ∉ Set.range F.freeNode → (∀ l, l < q → F.coefficient r l = 0) →
      T.path.referenceLog j z.re - L ≤ ((T.geometry.determination s q).logarithm r z).re)
    (a : SourceMechanism C q) (hit : z ∈ a.region E s) :
    Real.exp (-L) * M * T.path.joinCost j z.re ≤ a.baseline s T z := by
  let G := T.geometry
  rw [fringeFloor_eq _ _ h.next h.past] at above
  have room := (G.room s j).collar_positive _ (h.started _)
  have low := (le_add_of_nonneg_right room.le).trans above.le
  cases a with
  | join p before =>
    change z ∈ (G.room s p).collar at hit
    have le : p ≤ j := Fin.le_def.mpr (by have := h.next; have := Fin.lt_def.mp before; omega)
    have upper := (abs_lt.mp hit.2).2
    exfalso
    rcases le.eq_or_lt with rfl | lt
    · linarith
    linarith [collar_edges_separated G s h.past lt]
  | cutoff rule r before dep clean opt later =>
    have speed := h.positive j
    have margin := div_nonneg h.nonnegative speed.le
    have common : Real.exp (-L) * M * T.path.joinCost j z.re ≤
        Real.exp (((G.determination s q).logarithm r z).re) * (M / T.path.rate j z.re) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (logs r before dep clean)) margin)
      rw [sub_eq_add_neg, Real.exp_add, FreePath.joinCost, FreePath.scale]
      exact le_of_eq (by ring)
    cases opt with
    | none =>
      have le : M / T.path.rate j z.re ≤ 1 := by
        rw [div_le_iff₀ speed]
        linarith [h.gap, h.speed, h.nonnegative]
      exact common.trans (mul_le_of_le_one_right (Real.exp_pos _).le le)
    | some l =>
      have angle := h.cosineHigh (later l rfl) low (h.belowGood width).le width
      unfold phaseCos at angle
      rw [atHeight_signedHeight] at angle
      exact common.trans (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_left (one_div_pos.mpr (h.positive q)).le).trans angle.le) (Real.exp_pos _).le)

#print axioms fringeBaseline

end Hilbert16.CleanRoom.Route
