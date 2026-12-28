import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
import Hilbert16.CleanRoom.Calculus.ScheduledSweptMember
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOperations
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
/-! # The common measured library on a native chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers JointGrowth

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The list on one actual primitive chart, with its finite coherence
order, common ordinary room and marked window service. -/
def MeasuredLibrary (L : PacketCore Tag F n b) (T : Fin v → FrameAtom L) : Prop :=
  ∃ (V : ServedChart L) (near : Set (ComplexSpace n)) (order : ℕ), MeasuredSweptList V near order T

theorem MeasuredLibrary.listed {L : PacketCore Tag F n b} {T : Fin v → FrameAtom L}
    (law : MeasuredLibrary L T) : ListedLaw L T := by
  obtain ⟨_, _, _, h⟩ := law
  exact h.listed

/-- Keep the measured list at the actual core selected for the scalar.
Source: `04-calculus.tex:95–127,223–241,662–673,1107–1144`. -/
theorem MeasuredLibrary.select {L : PacketCore Tag F n b} {T : Fin v → FrameAtom L}
    (law : MeasuredLibrary L T) (i : Fin v) (covers : L.realDomain ⊆ (T i).core.realDomain)
    (regime : PacketRegimeWitness (T i).core) :
    MeasuredLibrary (T i).core (fun _ : Fin 1 => FrameAtom.context (T i).core) := by
  obtain ⟨V, near, order, h⟩ := law
  have same : (fun _ : Fin 1 => (T i).toMember (T i)) =
      (fun _ : Fin 1 => FrameAtom.context (T i).core) :=
    funext fun _ => atom_eq_context _ rfl
  refine ⟨V.toMember (T i) (h.finite.inside i), near, order, ?_⟩
  rw [← same]
  exact h.singleton i covers regime

#print axioms MeasuredLibrary.listed
#print axioms MeasuredLibrary.select

end Hilbert16.CleanRoom.Refinement
