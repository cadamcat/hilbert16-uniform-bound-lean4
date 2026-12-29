import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.CleanRoom.Calculus.RoomService
/-! # Functions read at the marks of the free paths

An evaluated family can carry determinations with other marks than those of its free paths: in the initial chart every
near free path is a mark, and its domain can end at the rooms of the family. So the complex continuation cannot evaluate
a new test at the given marks. The service evaluates it at the marks of the free paths, and far out the functions of a
scalar have the same germs at both marks.
Source: `02-flags.tex:659–697`; `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:95–109,141–158,223–241,663–713`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint
open scoped Topology

theorem SameGermAt.refl {Tag : Type} {d : ℕ} (g : LiftedFunction Tag d) (t : Tag) (y : ComplexSpace d) :
    SameGermAt g t t y := fun r => ⟨r, EventuallyEq.rfl⟩

theorem SameGermAt.of_eq {Tag : Type} {d : ℕ} (g : LiftedFunction Tag d) {t t' : Tag} (same : t = t') (y : ComplexSpace d) :
    SameGermAt g t t' y := same ▸ SameGermAt.refl g t y

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The backgrounds and the logarithms of a band have representatives at a mark. -/
def FrameAt (C : PacketCore Tag F n b) (sign : Bool) (j : Fin m) (t : Tag) (y : ComplexSpace (n + k)) : Prop :=
  ∀ l, Nonempty (RepresentativeAt (C.background sign j l) t y) ∧ Nonempty (RepresentativeAt (C.logarithm sign j l) t y)

theorem _root_.Hilbert16.Blueprint.PacketFlagEvaluation.frameAt {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (E : PacketFlagEvaluation C T) {sign : Bool} {j : Fin m} {z : ℂ} (here : z ∈ (T.geometry.room sign j).domain) :
    FrameAt C sign j (E.lift sign j) (T.input z) := by
  intro l
  obtain ⟨r, _⟩ := (E.background sign j l).sample_representative here
  obtain ⟨r', _⟩ := (E.logarithm sign j l).sample_representative here
  exact ⟨⟨⟨r.representative, r.contains, r.same_lift.trans (E.background_lift sign j l)⟩⟩,
    ⟨⟨r'.representative, r'.contains, r'.same_lift.trans (E.logarithm_lift sign j l)⟩⟩⟩

/-- A scalar whose germs are determined by those of finitely many scalars is read at the marks when they are.
Source: `03-separation.tex:91–112`; `04-calculus.tex:95–109,223–241,245–354`. -/
theorem ReadsAtMarks.of_members {chart : FamilyCarrier C} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {v : ℕ}
    {L : Fin v → PacketCore Tag F n b} (reads : ∀ e, ReadsAtMarks chart mark (L e)) {K : PacketCore Tag F n b}
    (germs : ∀ sign j t t' y, FrameAt C sign j t y → (∀ e, SameGerms (L e) sign j t t' y) → SameGerms K sign j t t' y) :
    ReadsAtMarks chart mark K := by
  intro W ι A angular carried seed
  choose far common read using fun e => reads e A angular carried seed
  refine ⟨⟨(List.finRange v).flatMap fun e => (far e).comparisons⟩, fun d hd => ?_, fun i sign j z here ready => ?_⟩
  · obtain ⟨e, _, h⟩ := List.mem_flatMap.mp hd
    exact common e d h
  · exact germs sign j _ _ _ ((seed i).frameAt here) fun e => read e i sign j z here fun d hd =>
      ready d (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, hd⟩)

end Hilbert16.CleanRoom.JointGrowth
