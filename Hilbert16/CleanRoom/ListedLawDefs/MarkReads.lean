import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.RequestRooms.AngularRooms
/-! # Definitions of functions read at the marks of the free paths

The definitions of `Hilbert16.CleanRoom.Calculus.MarkReads` which the law of a list reads: the same germs at two marks
and a scalar read at the marks of the free paths. They stand below the joint law (`Hilbert16.CleanRoom.JointLaw`); the
theorems about them stay in `Hilbert16.CleanRoom.Calculus.MarkReads`.
Source: `02-flags.tex:659–697`; `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:95–109,141–158,223–241,663–713`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint
open scoped Topology

/-- Every representative of a function at the first mark has one with the same germ at the second mark.
Source: `04-calculus.tex:90–109,223–241`. -/
def SameGermAt {Tag : Type} {d : ℕ} (g : LiftedFunction Tag d) (t t' : Tag) (y : ComplexSpace d) : Prop :=
  ∀ r : RepresentativeAt g t y, ∃ r' : RepresentativeAt g t' y,
    g.value r.representative =ᶠ[𝓝 y] g.value r'.representative

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The functions of a scalar in one band have the same germs at two marks: its raw functions, the raw functions of the
backgrounds, the backgrounds and the logarithms. Source: `04-calculus.tex:90–109,141–158,223–241`. -/
structure SameGerms (K : PacketCore Tag F n b) (sign : Bool) (j : Fin m) (t t' : Tag) (y : ComplexSpace (n + k)) : Prop where
  raw : ∀ α : PacketLabel m, α.1.val = j.val → SameGermAt (K.raw sign α) t t' y
  backgroundRaw : ∀ l (α : PacketLabel m), α.1.val = j.val → SameGermAt ((K.backgroundAtlas l).raw sign α) t t' y
  background : ∀ l, SameGermAt (K.background sign j l) t t' y
  logarithm : ∀ l, SameGermAt (K.logarithm sign j l) t t' y

/-- A scalar is read at the marks of the free paths. On every carried angular family, with any determinations of the
frame, the functions of each band have far out the same germs at the given mark and at the mark of the free path.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:95–109,141–158,223–241,663–694,927–939`. -/
def ReadsAtMarks (chart : FamilyCarrier C) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (K : PacketCore Tag F n b) : Prop :=
  ∀ {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι), A.InAngularRooms → chart.Carries A →
    ∀ seed : ∀ i, PacketFlagEvaluation C (A.test i), ∃ far : RateThreshold m, CommonFar A far ∧
      ∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).domain → far.Ready (A.test i).path z.re →
        SameGerms K sign j ((seed i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z)

end Hilbert16.CleanRoom.JointGrowth
