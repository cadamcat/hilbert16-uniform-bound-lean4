import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawListRecut
/-! # Members listed over a chart with an appended member

The operations of the calculus keep the chart of the frame: a rule of the law of a finite list appends a member to a
list over a served chart of the frame and keeps the chart, its neighbourhood and its order. So distinct members listed
over a chart, followed by an appended member, all recut to the rooms of the appended member, are distinct members listed
over the recut of the chart (`JointGrowth.ListedOn.append_recut`).
Source: `04-calculus.tex:34–77,223–241,407–432,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The last index after the old indices, shifted by one, is an embedding. -/
private def snocEmbedding {t : ℕ} (index : Fin (s + 1) ↪ Fin t) : Fin (s + 1 + 1) ↪ Fin (t + 1) where
  toFun := Fin.snoc (α := fun _ => Fin (t + 1)) (fun e => (index e).castSucc) (Fin.last t)
  inj' := by
    intro a c hac
    induction a using Fin.lastCases with
    | last =>
      induction c using Fin.lastCases with
      | last => rfl
      | cast c =>
        rw [Fin.snoc_last (α := fun _ => Fin (t + 1)), Fin.snoc_castSucc (α := fun _ => Fin (t + 1))] at hac
        exact absurd hac.symm (Fin.castSucc_lt_last _).ne
    | cast a =>
      induction c using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last (α := fun _ => Fin (t + 1)), Fin.snoc_castSucc (α := fun _ => Fin (t + 1))] at hac
        exact absurd hac (Fin.castSucc_lt_last _).ne
      | cast c =>
        rw [Fin.snoc_castSucc (α := fun _ => Fin (t + 1)), Fin.snoc_castSucc (α := fun _ => Fin (t + 1))] at hac
        exact congrArg Fin.castSucc (index.injective (Fin.castSucc_injective _ hac))

/-- Distinct members listed over a chart of the frame, followed by a member with a given core which a rule of the law of
a finite list appends at the same chart, neighbourhood and order, all recut to the rooms of the new member, are distinct
members listed over the recut chart. Source: `04-calculus.tex:223–241,407–432,623–652`. -/
theorem ListedOn.append_recut {X : Fin (s + 1) → PacketCore Tag F n b} {V : ServedChart (X 0)}
    {near : Set (ComplexSpace n)} {order : ℕ} (h : ListedOn V near order X) (K : PacketCore Tag F n b)
    (rule : ∀ {t : ℕ} (Y : Fin t → FrameAtom (X 0)) (index : Fin (s + 1) ↪ Fin t), (∀ e, (Y (index e)).core = X e) →
      FiniteListLaw V near order Y → ∃ out : FrameAtom (X 0), out.core = K ∧
        FiniteListLaw V near order (Fin.snoc (α := fun _ => FrameAtom (X 0)) Y out))
    (inside : ∀ i, Inside (X i) K.ordinaryDomain K.freeDomain) (nonempty : K.freeDomain.Nonempty) :
    ListedOn (V.recut (inside 0)) near order
      (Fin.snoc (fun i => recut (X i) K.ordinaryDomain K.freeDomain (inside i)) K :
        Fin (s + 1 + 1) → PacketCore Tag F n b) := by
  obtain ⟨t, Y, index, same, room, law⟩ := h
  obtain ⟨out, core, appended⟩ := rule Y index same law
  subst core
  let Z : Fin (t + 1) → FrameAtom (X 0) := Fin.snoc Y out
  let U := out.core.ordinaryDomain
  let W := out.core.freeDomain
  have above (e : Fin t) : (Z e.castSucc).core = (Y e).core :=
    congrArg FrameAtom.core (Fin.snoc_castSucc (α := fun _ => FrameAtom (X 0)) out Y e)
  have last : (Z (Fin.last t)).core = out.core :=
    congrArg FrameAtom.core (Fin.snoc_last (α := fun _ => FrameAtom (X 0)) out Y)
  have own : Inside out.core U W :=
    ⟨out.core.ordinaryDomain_open, out.core.ordinary_contains, out.core.freeDomain_open,
      fun x hx => (out.core.real_domain_product x).mpr hx⟩
  have cut (i : Fin (t + 1)) : Inside (Z i).core U W := by
    induction i using Fin.lastCases with
    | last => exact last.symm ▸ own
    | cast e =>
      exact (above e).symm ▸ ⟨own.1, own.2.1, own.2.2.1, (inside 0).2.2.2.trans (room e)⟩
  have recutLaw := appended.recut (inside 0) cut nonempty
  refine ⟨t + 1, _, snocEmbedding index, ?_, fun _ => Subset.rfl, recutLaw⟩
  intro i
  show recut (Z (snocEmbedding index i)).core U W (cut (snocEmbedding index i)) = _
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last (α := fun _ => PacketCore Tag F n b)]
    have hv : snocEmbedding index (Fin.last (s + 1)) = Fin.last t := by
      change Fin.snoc (α := fun _ => Fin (t + 1)) (fun e => (index e).castSucc) (Fin.last t) (Fin.last (s + 1)) = _
      exact Fin.snoc_last _ _
    generalize snocEmbedding index (Fin.last (s + 1)) = a at hv ⊢
    subst hv
    exact (recut_congr last (cut _)).trans (recut_self _ _)
  | cast e =>
    rw [Fin.snoc_castSucc (α := fun _ => PacketCore Tag F n b)]
    have hv : snocEmbedding index e.castSucc = (index e).castSucc := by
      change Fin.snoc (α := fun _ => Fin (t + 1)) (fun e => (index e).castSucc) (Fin.last t) e.castSucc = _
      exact Fin.snoc_castSucc _ _ _
    generalize snocEmbedding index e.castSucc = a at hv ⊢
    subst hv
    exact recut_congr ((above (index e)).trans (same e)) (cut _)

#print axioms ListedOn.append_recut

end Hilbert16.CleanRoom.JointGrowth
