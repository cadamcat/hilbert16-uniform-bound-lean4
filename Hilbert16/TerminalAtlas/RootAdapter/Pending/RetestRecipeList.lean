import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.CleanRoom.Calculus.CanonicalList
import Hilbert16.TerminalAtlas.RootAdapter.Pending.CanonicalPolynomialTest
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
/-! # Retest a finite expression inside a list

Each retained occurrence of a recipe has a refined member with its own
realization, terminal comparison and raw identities. A polynomial reads
the refined members returned by the operand tests and appends its output
to that very list.
Source: `04-calculus.tex:95–109,223–241,245–313,1107–1137`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open Joint JointGrowth

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}

variable (free : Fin k ↪o Fin S.freeCount)
  (L : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit)
  (O : Set (ComplexSpace S.ordinaryCount))

/-- The comparison data of a retested member on the common chart. Its
intermediate raw identities concern that member's own coefficient family.
Source: `04-calculus.tex:95–109,1107–1137`. -/
def RetestedMember (f : RootExpression C) (oldCore : PacketCore (FlagLift F) F n b)
    (w : Occurrences (FlagLift F) f)
    (K : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit) : Prop :=
  ∃ result : Presented (FlagLift S.signature) D,
    Joint.rebuild D S.oldNode free S.retainedOrdinary (project S free) (project S free)
      (fun _ _ => none) f oldCore w K result ∧
    RealizesAt result.1 result.2 K ∧ Terminal S oldCore.toPacketAtlas K.toPacketAtlas ∧
    RawUnused S.oldNode K.coefficientFamily O ∧
    (∀ x ∈ K.realDomain, K.realFunction x = (result.1.eval x : ℂ)) ∧
    (∀ x ∈ K.realDomain, K.realFunction x = oldCore.realFunction (project S free x)) ∧
    K.realDomain = L.realDomain

variable {free L O}

end Hilbert16.CleanRoom.Refinement
