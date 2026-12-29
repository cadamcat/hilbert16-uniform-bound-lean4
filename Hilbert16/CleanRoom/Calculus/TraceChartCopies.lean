import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.ListedCalculation
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.MemberFrame
/-! # A chart packet read at the marks of its recorded frame

A chart packet which copies each raw representative at every mark uses
the marks of the context when its background atlas, backgrounds and
logarithms are those of the context. The law of the extended list uses
the very chart of the original list.
Source: `04-calculus.tex:90–122,141–158,223–241,1107–1137`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A member with copies of its raw germs at all marks uses the readings of
the frame for its other functions. -/
theorem ReadsAtMarks.of_rawCopies {V : ServedChart C} (read : ReadsAtMarks V.carrier V.mark C) (Z : FrameAtom C)
    (copies : ∀ sign α t t' y, SameGermAt (Z.core.raw sign α) t t' y) :
    ReadsAtMarks V.carrier V.mark Z.core := by
  intro W ι A angular carried seed
  obtain ⟨far, common, agree⟩ := read A angular carried seed
  refine ⟨far, common, fun i sign j z here ready => ?_⟩
  have known := agree i sign j z here ready
  refine ⟨fun α _ => copies sign α _ _ _, ?_, ?_, ?_⟩
  · rw [Z.backgroundAtlas_frame]
    exact known.backgroundRaw
  · rw [Z.background_frame]
    exact known.background
  · rw [Z.logarithm_frame]
    exact known.logarithm

/-- At the reference regime of a member which has the common real room,
the one-member selection is recorded over that member's frame. -/
theorem ListedLaw.recordedMember {Y : Fin v → FrameAtom C} (law : ListedLaw C Y) (joint : ListedJoint)
    (e : Fin v) (regime : PacketRegimeWitness (Y e).core)
    (same : ∀ i, (Y i).core.realDomain = (Y e).core.realDomain) :
    Recorded (Y e).core (fun _ : Fin 1 => (Y e).core) := by
  have over := law.toMember e (fun i => (same i).le) regime
  have selection : ListedBy (Y e).core (fun _ : Fin 1 => (Y e).core) :=
    ⟨v, _, fun _ => e, fun _ => rfl, fun i => (same i).ge, over⟩
  exact selection.recorded joint

end Hilbert16.CleanRoom.JointGrowth
