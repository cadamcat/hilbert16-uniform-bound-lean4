import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedWordFrame
import Hilbert16.CleanRoom.Calculus.RetainedWordListDefs
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The answered list on the frame of a derivative word

A frame restriction preserves the real backgrounds, phase, marks and
side power. The members, truncations and estimates of the answered list
are read unchanged on that served frame.
Source: `04-calculus.tex:223–241,356–402,623–652`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart C}
  {L : Fin v → FrameAtom C} {growth : Fin v → PacketRequest m n k b → ℝ}

/-- Read a member as an atom of a restricted frame with the same free domain. -/
def _root_.Hilbert16.Blueprint.FrameAtom.onRestrictedBase (P : FrameAtom C) (cut : PacketRestriction C K)
    (free : K.freeDomain = C.freeDomain) : FrameAtom K :=
  ⟨P.core, P.backgroundAtlas_frame.trans cut.backgroundAtlas.symm,
    P.background_frame.trans cut.background.symm, P.logarithm_frame.trans cut.logarithm.symm,
    P.realLift_frame.trans cut.lift.symm, P.freeDomain_frame.trans free.symm⟩

/-- The same joint estimates serve the reframed members. -/
def OwnEstimates.onRestrictedBase {W : ListRequest m n k v b} {ι : Type}
    {A : ControlledPacketTests F b W.controls ι} (J : OwnEstimates W A L)
    (cut : PacketRestriction C K) (free : K.freeDomain = C.freeDomain) :
    OwnEstimates W A (fun e => (L e).onRestrictedBase cut free) :=
  { J with }

/-- The original answers and cuts serve every member in the restricted frame. -/
def ListAnswers.onRestrictedBase (S : ListAnswers V L growth) (cut : PacketRestriction C K)
    (free : K.freeDomain = C.freeDomain) :
    ListAnswers (V.restrict cut) (fun e => (L e).onRestrictedBase cut free) growth where
  Answer := S.Answer
  working := S.working
  On := S.On
  on_subset := S.on_subset
  cuts := S.cuts
  cuts_canonical := S.cuts_canonical
  ordinary := S.ordinary
  fits := S.fits
  initial := S.initial
  later := S.later
  later_bounded := S.later_bounded
  good := S.good
  reply a u index on ι A angular carried seed lifts δ hδ := by
    obtain ⟨J, reads⟩ := S.reply a index on ι A angular carried seed lifts δ hδ
    exact ⟨J.onRestrictedBase cut free, reads⟩

/-- A word selected from the native list serves the certified word frame. -/
def RetainedWordList.ofNativeAnswers (hm : 0 < m) (D : PacketData C)
    (word : List (ComplexDerivativeSlot (n + k))) (S : ListAnswers V L growth) (e : Fin v)
    (core : (L e).core = (retainedWordPacket hm C D word).1)
    (shapes : ∀ e R Q, R.SameGrowthShape Q → growth e R = growth e Q) :
    RetainedWordList hm V D word where
  size := v
  atoms e := (L e).onRestrictedBase (retainedWordRestriction hm C D word) (retainedWordPacket_freeDomain hm C D word)
  selected := e
  core := core
  growth := growth
  shapes := shapes
  answers := S.onRestrictedBase (retainedWordRestriction hm C D word) (retainedWordPacket_freeDomain hm C D word)

#print axioms RetainedWordList.ofNativeAnswers

end Hilbert16.CleanRoom.JointGrowth
