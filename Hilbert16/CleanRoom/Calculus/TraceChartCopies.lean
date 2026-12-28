import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedCalculation
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
import Hilbert16.RequestRooms.AngularRooms
/-! # A chart packet read at the marks of its recorded frame

A chart packet which copies each raw representative at every mark uses
the marks of the context when its background atlas, backgrounds and
logarithms are those of the context. The law of the extended list uses
the very chart of the original list.
Source: `04-calculus.tex:90–122,141–158,223–241,1107–1137`. -/

set_option autoImplicit false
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

/-- If the raw representatives can be copied to every mark, the frame's
own mark readings supply the readings of the appended member. -/
theorem ListedLaw.appendOwn_of_rawCopies
    {K : PacketCore Tag F n b} {Y : Fin v → FrameAtom K}
    (law : ListedLaw K Y) (Z : FrameAtom K)
    (copies : ∀ sign α, let g := Z.core.raw sign α
      ∀ (t : Tag) (r : g.Representative), ∃ s : g.Representative,
        g.tag s = t ∧ g.domain s = g.domain r ∧ g.value s = g.value r)
    (injective : Function.Injective Z.core.primitiveLift)
    (plans : ∀ W : ServedChart K, ∃ G : PacketRequest m n k b → ℝ,
      (∀ P Q, P.SameGrowthShape Q → G P = G Q) ∧ Nonempty (OwnPlans W Z G))
    (inside : Z.core.realDomain ⊆ K.realDomain) (pruned : ZeroPrefixPruned Z.core) :
    ListedLaw K (Fin.snoc (α := fun _ => FrameAtom K) Y Z) := by
  obtain ⟨V, near, order, finite, one, regime, c₀, isContext⟩ := law
  have marks : TerminalMarksFree Z.core.toPacketAtlas :=
    fun sign ν r t => copies sign (PacketLabel.leaf m ν) t r
  have reads : ReadsAtMarks V.carrier V.mark Z.core :=
    ReadsAtMarks.of_rawCopies (V := V) finite.reads.1 Z fun sign α _ t' y r => by
      obtain ⟨s, tag, domain, value⟩ := copies sign α t' r.representative
      exact ⟨⟨s, domain.symm ▸ r.contains, tag⟩, Filter.EventuallyEq.of_eq value.symm⟩
  have appended := finite.appendOwn c₀ Z marks reads (coherence_of_injective_lift Z.core injective)
    (plans V) inside pruned
  exact ⟨V, near, order, appended, one, regime, Fin.castSucc c₀, by rw [Fin.snoc_castSucc]; exact isContext⟩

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

#print axioms ReadsAtMarks.of_rawCopies
#print axioms ListedLaw.appendOwn_of_rawCopies
#print axioms ListedLaw.recordedMember

end Hilbert16.CleanRoom.JointGrowth
