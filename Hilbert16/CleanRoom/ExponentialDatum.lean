import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceTuples
import Hilbert16.CleanRoom.DisplayedMonomial
/-! # The source data for a current exponential monomial -/

noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Exponential

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.ExponentialMonomial Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The monomial's continuation and growth use the same selected input datum.
Source: 04-calculus.tex:223–241,315–354. -/
structure SourceDatum (C : PacketCore T F n b) where
  data : PacketData C
  path : RoomComplexPathSupply C data
  starts : CertifiedFamilyStartRestrictions data.uniform_forward_anchors
  rebases : CertifiedFamilyRebaseDomains data.uniform_forward_anchors
  growth : AvailabilityLabelGrowth data.availability data.uniform_forward_anchors.growthBound

variable (C : PacketCore T F n b) (law : ComplexDatumLaw C) (source : SourceDatum C) (γ : Space m)

def coeff (sign : Bool) (j : Fin m) (l : LaterRate j) := scaleGerm C sign l.val

def rep (sign : Bool) (j : Fin m) (l : LaterRate j) : OrdinaryCoefficient n b (coeff C sign j l) :=
  scaleRepresentative C sign l.val

end Hilbert16.CleanRoom.Calculation.Exponential
