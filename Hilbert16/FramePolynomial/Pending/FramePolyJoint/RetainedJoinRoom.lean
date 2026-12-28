import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
/-! # A common join weight after retaining source precision

Source: 03-separation.tex:187–204; 04-calculus.tex:407–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint

/-- Finitely many reserves below one have one larger reserve and one retained precision
fraction. The common join weight is still paid at every original source with that fraction
of its precision. -/
theorem common_join_room_retained {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {T : ControlledPacketTests F b R ι} {s : ℕ} {Y : Fin s → FrameAtom C}
    {seed : ∀ e i, PacketEvaluation (Y e).core (T.test i)}
    {Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin s),
      PacketEvaluation (Y e).core T → Prop}
    (B : FrameEstimates T s Y seed Good) :
    ∃ w lam reserve : ℝ, 0 ≤ w ∧ 0 < lam ∧ lam < 1 ∧ 0 < reserve ∧ reserve < 1 ∧
      (∀ e e', B.crossJoinWeight e e' ≤ w) ∧
      (∀ e, (B.bounds e).joinReserve ≤ reserve * lam) ∧
      ∀ e (src : PacketSourceIndex (B.bounds e).toUniformPacketBounds) j,
        src.term.mechanism.joinIndex = some j →
        w * (T.test src.member).geometry.constant * (T.test src.member).geometry.epsilon j ≤
          reserve * ((lam * src.term.precision) * src.term.costLower) := by
  classical
  obtain ⟨w, hw, hdom, hroom⟩ := B.common_join_room
  let reserves : Finset ℝ := insert 0 (Finset.univ.image fun e : Fin s => (B.bounds e).joinReserve)
  have hne : reserves.Nonempty := Finset.insert_nonempty _ _
  let r : ℝ := reserves.sup' hne id
  have hr0 : 0 ≤ r := Finset.le_sup' (s := reserves) id (Finset.mem_insert_self _ _)
  have hr : ∀ e, (B.bounds e).joinReserve ≤ r := fun e =>
    Finset.le_sup' (s := reserves) id
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  have hr1 : r < 1 := by
    dsimp only [r]
    rw [Finset.sup'_lt_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · subst x
      norm_num
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
      exact (B.bounds e).joinReserve_lt_one
  let a : ℝ := (1 + r) / 2
  have ha0 : 0 < a := by dsimp only [a]; linarith
  have ha1 : a < 1 := by dsimp only [a]; linarith
  have hra : r ≤ a * a := by
    have hsq : 0 ≤ ((1 - r) / 2) ^ 2 := sq_nonneg _
    dsimp only [a]
    nlinarith
  refine ⟨w, a, a, hw, ha0, ha1, ha0, ha1, hdom, fun e => (hr e).trans hra, ?_⟩
  intro e src j hj
  calc
    w * (T.test src.member).geometry.constant * (T.test src.member).geometry.epsilon j ≤
        (B.bounds e).joinReserve * (src.term.precision * src.term.costLower) :=
      hroom e src j hj
    _ ≤ (a * a) * (src.term.precision * src.term.costLower) :=
      mul_le_mul_of_nonneg_right ((hr e).trans hra)
        (mul_pos src.term.precision_positive src.term.costLower_positive).le
    _ = a * ((a * src.term.precision) * src.term.costLower) := by ring

end Hilbert16.FramePolynomial
