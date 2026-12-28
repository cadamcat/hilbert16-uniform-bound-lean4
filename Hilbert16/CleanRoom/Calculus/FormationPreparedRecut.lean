import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedJoint
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
/-! # Record the formed list on the selected common recut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft (PreparedJointLaw)

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {LaterAsk : PacketRequest m n k b → PacketRequest m n k b → Prop}

/-- Record the original selected occurrences and the new final member on
its actual common recut. Source: `04-calculus.tex:223–241,409–429`. -/
theorem preparedRecorded_of_append_selected {t : ℕ} {X : Fin (s + 1) → PacketCore Tag F n b}
    {Z₀ : Fin t → FrameAtom (X 0)}
    (out : FrameAtom (X 0)) (index : Fin (s + 1) → Fin t) (same : ∀ i, (Z₀ (index i)).core = X i)
    (rooms : ∀ i, (X 0).realDomain ⊆ (Z₀ i).core.realDomain)
    (inside : ∀ i, Inside (X i) out.core.ordinaryDomain out.core.freeDomain)
    (regime : PacketRegimeWitness
      (recut (X 0) out.core.ordinaryDomain out.core.freeDomain (inside 0)))
    (law : PreparedListedLaw LaterAsk (X 0) (Fin.snoc Z₀ out))
    (joint : PreparedJointLaw (X 0) (Fin.snoc Z₀ out)) :
    PreparedRecorded LaterAsk (recut (X 0) out.core.ordinaryDomain out.core.freeDomain (inside 0))
      (Fin.snoc (fun i => recut (X i) out.core.ordinaryDomain out.core.freeDomain (inside i)) out.core :
        Fin (s + 1 + 1) → PacketCore Tag F n b) := by
  let Z : Fin (t + 1) → FrameAtom (X 0) := Fin.snoc Z₀ out
  let U := out.core.ordinaryDomain
  let V := out.core.freeDomain
  have above (e : Fin t) : (Z e.castSucc).core = (Z₀ e).core :=
    congrArg FrameAtom.core (Fin.snoc_castSucc (α := fun _ => FrameAtom (X 0)) out Z₀ e)
  have last : (Z (Fin.last t)).core = out.core :=
    congrArg FrameAtom.core (Fin.snoc_last (α := fun _ => FrameAtom (X 0)) out Z₀)
  have own : Inside out.core U V :=
    ⟨out.core.ordinaryDomain_open, out.core.ordinary_contains, out.core.freeDomain_open,
      fun x hx => (out.core.real_domain_product x).mpr hx⟩
  have cut (i : Fin (t + 1)) : Inside (Z i).core U V := by
    induction i using Fin.lastCases with
    | last => exact last.symm ▸ own
    | cast e =>
      exact (above e).symm ▸ ⟨own.1, own.2.1, own.2.2.1, (inside 0).2.2.2.trans (rooms e)⟩
  have recutLaw := law.recuts U V (inside 0) cut ⟨_, (regime.admissible 0).2⟩ ⟨regime⟩
  have recutJoint := PreparedJointLaw.recut_all (inside 0) cut regime joint
  let visible : Fin (s + 1 + 1) → Fin (t + 1) :=
    Fin.snoc (fun e => (index e).castSucc) (Fin.last t)
  refine ⟨t + 1, _, visible, ?_, fun _ => Subset.rfl, recutLaw, recutLaw.recuts, recutJoint⟩
  intro i
  show recut (Z (visible i)).core U V (cut (visible i)) = _
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last (α := fun _ => PacketCore Tag F n b)]
    have hv : visible (Fin.last (s + 1)) = Fin.last t := Fin.snoc_last _ _
    generalize visible (Fin.last (s + 1)) = a at hv ⊢
    subst hv
    exact (recut_congr last (cut _)).trans (recut_self _ _)
  | cast e =>
    rw [Fin.snoc_castSucc (α := fun _ => PacketCore Tag F n b)]
    have hv : visible e.castSucc = (index e).castSucc := Fin.snoc_castSucc _ _ _
    generalize visible e.castSucc = a at hv ⊢
    subst hv
    exact recut_congr ((above (index e)).trans (same e)) (cut _)

/-- Put the formed record on the actual recut, using joint response on
its selected common datum plans. Source: `04-calculus.tex:42–77,223–241,409–429`. -/
theorem preparedRecorded_of_formation_plans {t : ℕ} {X : Fin (s + 1) → PacketCore Tag F n b}
    {Z₀ : Fin t → FrameAtom (X 0)} {V : ServedChart (X 0)}
    {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
    (out : FrameAtom (X 0)) (index : Fin (s + 1) → Fin t) (same : ∀ i, (Z₀ (index i)).core = X i)
    (rooms : ∀ i, (X 0).realDomain ⊆ (Z₀ i).core.realDomain)
    (inside : ∀ i, Inside (X i) out.core.ordinaryDomain out.core.freeDomain)
    (frameRegime : PacketRegimeWitness (X 0))
    (regime : PacketRegimeWitness (recut (X 0) out.core.ordinaryDomain out.core.freeDomain (inside 0)))
    (formed : PreparedFiniteListLaw LaterAsk V near order (Fin.snoc Z₀ out))
    {G : Fin (t + 1) → PacketRequest m n k b → ℝ}
    (answer : PreparedListAnswers V (Fin.snoc Z₀ out) G LaterAsk)
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
    (plans : PreparedMemberDatumPlans answer (index 0).castSucc) :
    PreparedRecorded LaterAsk (recut (X 0) out.core.ordinaryDomain out.core.freeDomain (inside 0))
      (Fin.snoc (fun i => recut (X i) out.core.ordinaryDomain out.core.freeDomain (inside i)) out.core :
        Fin (s + 1 + 1) → PacketCore Tag F n b) := by
  have atFrame : (Fin.snoc (α := fun _ => FrameAtom (X 0)) Z₀ out (index 0).castSucc).core = X 0 := by
    rw [Fin.snoc_castSucc, same]
  exact preparedRecorded_of_append_selected out index same rooms inside regime
    ⟨V, near, order, formed, ⟨frameRegime⟩, (index 0).castSucc, atFrame⟩
    (answer.jointLaw_of_memberDatumPlans shape (index 0).castSucc plans)

#print axioms preparedRecorded_of_append_selected
#print axioms preparedRecorded_of_formation_plans

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
