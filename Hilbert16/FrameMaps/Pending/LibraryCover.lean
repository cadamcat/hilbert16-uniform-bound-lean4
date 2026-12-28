import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FrameMaps.Pending.ExtendContextMaps
/-! # Finitely many packets, each a library packet or with a full map, in one frame library

Source: 03-separation.tex:93–103,149–204; 04-calculus.tex:95–127,245–313,407–429.
-/

noncomputable section

namespace Hilbert16.FrameMaps

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A sum that is not a right injection is a left injection. -/
private lemma sum_isLeft_of_not_isRight {α β : Type*} (s : α ⊕ β) (h : ¬ s.isRight) :
    s.isLeft := by
  cases s with
  | inl a => rfl
  | inr b => exact absurd rfl h

/- Proof sketch. Let `K := {e : Fin s // (hY e).isRight}` and `enum : Fin (Fintype.card K) ≃ K`
(`(Fintype.equivFin K).symm`). For `x : Fin (Fintype.card K)` the member `(enum x).1` has a map
`Mx := (hY (enum x).1).getRight _` with its sidecar. `frameLibraryData_extend_context_maps L
(fun x => Y (enum x).1) (fun x => (Mx x).1) (fun x => (Mx x).2)` gives `prepare'` and a library over
`Sum.elim W (fun x => Y (enum x).1)`. Take `ι' := ι ⊕ Fin (Fintype.card K)`, that `W'`, and
`index e := match hY e with | .inl c => .inl c.1 | .inr _ => .inr (enum.symm ⟨e, rfl⟩)` (by cases on `hY e`
with an equation, as `Sum.isRight` is decidable); the core equation is `c.2` on the left and `rfl` (up to
`enum.apply_symm_apply`) on the right.
Source: 03-separation.tex:93–103,149–204; 04-calculus.tex:245–313,407–429. -/
/-- **One library for finitely many frame packets.** If each of finitely many packets on the frame is
a packet of a frame library or has a full map from the context with the factor-transport sidecar,
then all of them are packets of one frame library over the same base packets, at a preparation
containing the old one.
Source: 03-separation.tex:93–103,149–204; 04-calculus.tex:95–127,245–313,407–429. -/
theorem frameLibraryData_cover {C : PacketCore Tag F n b} {D : PacketData C}
    {β : Type} {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {ι : Type} {W : ι → FrameAtom C} (L : FrameLibraryData D Src prepare refines W)
    {s : ℕ} (Y : Fin s → FrameAtom C)
    (hY : ∀ e, {c : ι // (W c).core = (Y e).core} ⊕
      {M : PreparedPacketEvaluationMap C (Y e).core // PreparedScaleLossTransport M})
    (hYcutoff : ∀ e c r s, ((Y e).core.cutoff c).value r = ((Y e).core.cutoff c).value s) :
    ∃ (prepare' : PacketRequest m n k b → PacketRequest m n k b)
      (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R)),
      (∀ R : PacketRequest m n k b, (prepare R).Refines (prepare' R)) ∧
      ∃ (ι' : Type) (W' : ι' → FrameAtom C) (index : Fin s → ι'),
        (∀ e, (W' (index e)).core = (Y e).core) ∧
          Nonempty (FrameLibraryData D Src prepare' refines' W') := by
  classical
  let K := {e : Fin s // (hY e).isRight}
  haveI : Fintype K := Fintype.ofFinite K
  let enum : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
  obtain ⟨prepare', refines', hmono, hlib⟩ :=
    frameLibraryData_extend_context_maps (s := Fintype.card K) L
      (fun x => Y (enum x).1)
      (fun x => ((hY (enum x).1).getRight (enum x).2).1)
      (fun x => ((hY (enum x).1).getRight (enum x).2).2)
      (fun x => hYcutoff (enum x).1)
  let index : Fin s → ι ⊕ Fin (Fintype.card K) := fun e =>
    if h : (hY e).isRight then Sum.inr (enum.symm (⟨e, h⟩ : K))
    else Sum.inl (((hY e).getLeft (sum_isLeft_of_not_isRight (hY e) h)).1)
  have hcore : ∀ e, (Sum.elim W (fun x => Y (enum x).1) (index e)).core = (Y e).core := by
    intro e
    by_cases h : (hY e).isRight
    · have hidx : index e = Sum.inr (enum.symm (⟨e, h⟩ : K)) := by
        simp only [index]
        exact dite_eq_left h
      rw [hidx]
      show (Y (enum (enum.symm (⟨e, h⟩ : K))).1).core = (Y e).core
      rw [Equiv.apply_symm_apply]
    · have hidx : index e =
          Sum.inl (((hY e).getLeft (sum_isLeft_of_not_isRight (hY e) h)).1) := by
        simp only [index]
        exact dite_eq_right h
      rw [hidx]
      exact ((hY e).getLeft (sum_isLeft_of_not_isRight (hY e) h)).2
  exact ⟨prepare', refines', hmono, ι ⊕ Fin (Fintype.card K),
    Sum.elim W (fun x => Y (enum x).1), index, hcore, hlib⟩

end Hilbert16.FrameMaps
