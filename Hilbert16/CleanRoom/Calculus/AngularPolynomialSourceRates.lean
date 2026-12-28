import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawPolynomialBlocks
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CompleteSourceData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.InheritedSources
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawSources
/-! # Source rates of polynomial formation

The retained fraction in the joint source estimate can be at least one
half. The precision of every product and inherited term then has a
lower bound in terms of the original operands' numerical rates.
Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,407–452.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint

/-- Finitely many reserves below one have one larger reserve and one retained precision
fraction. The common join weight is still paid at every original source with that fraction
of its precision. -/
theorem common_join_room_retained_half {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {T : ControlledPacketTests F b R ι} {s : ℕ} {Y : Fin s → FrameAtom C}
    {seed : ∀ e i, PacketEvaluation (Y e).core (T.test i)}
    {Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin s),
      PacketEvaluation (Y e).core T → Prop}
    (B : FrameEstimates T s Y seed Good) :
    ∃ w lam reserve : ℝ, 0 ≤ w ∧ 1 / 2 ≤ lam ∧ 0 < lam ∧ lam < 1 ∧ 0 < reserve ∧ reserve < 1 ∧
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
  have half : (1 / 2 : ℝ) ≤ a := by dsimp only [a]; linarith
  have ha0 : 0 < a := (by norm_num : (0 : ℝ) < 1 / 2).trans_le half
  have ha1 : a < 1 := by dsimp only [a]; linarith
  have hra : r ≤ a * a := by
    have hsq : 0 ≤ ((1 - r) / 2) ^ 2 := sq_nonneg _
    dsimp only [a]
    nlinarith
  refine ⟨w, a, a, hw, half, ha0, ha1, ha0, ha1, hdom, fun e => (hr e).trans hra, ?_⟩
  intro e src j hj
  calc
    w * (T.test src.member).geometry.constant * (T.test src.member).geometry.epsilon j ≤
        (B.bounds e).joinReserve * (src.term.precision * src.term.costLower) :=
      hroom e src j hj
    _ ≤ (a * a) * (src.term.precision * src.term.costLower) :=
      mul_le_mul_of_nonneg_right ((hr e).trans hra)
        (mul_pos src.term.precision_positive src.term.costLower_positive).le
    _ = a * ((a * src.term.precision) * src.term.costLower) := by ring

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {p : PacketPolynomial s}
  {Rin Rout : PacketRequest m n k b} {ι : Type}
  {Tin : ControlledPacketTests F b Rin ι} {Tout : ControlledPacketTests F b Rout ι}
  {Ectx : ∀ i, PacketEvaluation C (Tin.test i)}
  {Ein : ∀ e i, PacketEvaluation (A.core e) (Tin.test i)}
  {Bctx : DifferentiatedPacketBounds Tin Ectx}
  {Bin : ∀ e, DifferentiatedPacketBounds Tin (Ein e)}
  {Eout : ∀ i, PacketEvaluation (framePolyCore A p) (Tout.test i)}
  {H : RateThreshold m} {lam c : ℝ}

/-- Use a common rate of the operands in the very same source contract.
The product and inherited terms keep their values and their costs. -/
def FrameSourceContract.withPrecision
    (D : FrameSourceContract A p Bctx Bin Eout H lam c)
    {r : ℝ} (positive : 0 < r) (half : (1 / 2 : ℝ) ≤ lam)
    (context : r ≤ Bctx.sourcePrecision) (inputs : ∀ e, r ≤ (Bin e).sourcePrecision) :
    FrameSourceContract A p Bctx Bin Eout H lam c where
  sourcePrecision := r / 2
  sourcePrecision_positive := half_pos positive
  source_precision := by
    intro i sign j a ha word hw direction q
    rcases D.origin i sign j a ha word hw direction q with ⟨prod, same⟩ | ⟨inherited, same⟩
    · rw [← same, prod.precision_eq]
      let src := prod.origin
      have above := (inputs prod.inputIdx).trans
        ((Bin prod.inputIdx).source_precision src.member src.sign src.band src.atom src.requested
          src.word src.word_requested src.direction src.index)
      calc
        r / 2 = r * (1 / 2) := by ring
        _ ≤ src.term.precision * (1 / 2) :=
          mul_le_mul_of_nonneg_right above (by norm_num)
        _ ≤ src.term.precision * lam := mul_le_mul_of_nonneg_left half src.term.precision_positive.le
        _ = lam * src.term.precision := mul_comm _ _
    · rw [← same, inherited.precision_eq]
      let src := inherited.origin
      exact (half_le_self positive.le).trans (context.trans
        (Bctx.source_precision src.member src.sign src.band src.atom src.requested
          src.word src.word_requested src.direction src.index))
  source_cost_lower := by
    intro i sign j a ha word hw direction q
    rcases D.origin i sign j a ha word hw direction q with ⟨prod, same⟩ | ⟨inherited, same⟩
    · rw [← same, prod.costLower_eq]
      let src := prod.origin
      exact (half_le_self positive.le).trans ((inputs prod.inputIdx).trans
        ((Bin prod.inputIdx).source_cost_lower src.member src.sign src.band src.atom src.requested
          src.word src.word_requested src.direction src.index))
    · rw [← same, inherited.costLower_eq]
      let src := inherited.origin
      exact (half_le_self positive.le).trans (context.trans
        (Bctx.source_cost_lower src.member src.sign src.band src.atom src.requested
          src.word src.word_requested src.direction src.index))
  __ := D

#print axioms common_join_room_retained_half
#print axioms FrameSourceContract.withPrecision

end Hilbert16.FramePolynomial
