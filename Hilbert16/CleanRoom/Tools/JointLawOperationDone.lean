import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawFreeRecut
import Hilbert16.CleanRoom.Tools.JointLawGrowthReaders
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
/-! # Storing an operation on its retained joint product room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {X : Fin (s + 1) → PacketCore Tag F n b}
  {Y : Fin (s + 1) → FrameAtom (X 0)} {A : PacketRegimeWitness (X 0)}
  {v : Space (n + k) → ℝ} {spec : PacketCore Tag F n b → Prop}

/-- Append to the entire retained list and expose the old selection followed by the new member. -/
theorem listed_of_append_selected {Z₀ : Fin t → FrameAtom (X 0)} (out : FrameAtom (X 0))
    (index : Fin (s + 1) → Fin t) (same : ∀ i, (Z₀ (index i)).core = X i)
    (rooms : ∀ i, (X 0).realDomain ⊆ (Z₀ i).core.realDomain)
    (inside : ∀ i, Inside (X i) out.core.ordinaryDomain out.core.freeDomain)
    (regime : PacketRegimeWitness
      (recut (X 0) out.core.ordinaryDomain out.core.freeDomain (inside 0)))
    (law : JointLaw (X 0) (Fin.snoc Z₀ out)) :
    Listed (recut (X 0) out.core.ordinaryDomain out.core.freeDomain (inside 0))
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
  have recutLaw := jointLaw_recut_all (inside 0) cut regime law
  let visible : Fin (s + 1 + 1) → Fin (t + 1) :=
    Fin.snoc (fun e => (index e).castSucc) (Fin.last t)
  refine ⟨t + 1, _, visible, ?_, fun _ => Subset.rfl, recutLaw⟩
  intro i
  induction i using Fin.lastCases with
  | last =>
    rw [show visible (Fin.last (s + 1)) = Fin.last t from Fin.snoc_last _ _, Fin.snoc_last]
    exact (recut_congr last (cut _)).trans (recut_self _ _)
  | cast e =>
    rw [show visible e.castSucc = (index e).castSucc from Fin.snoc_castSucc _ _ _, Fin.snoc_castSucc]
    exact recut_congr ((above (index e)).trans (same e)) (cut _)

#print axioms listed_of_append_selected

end Hilbert16.CleanRoom.JointGrowth
