import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FactorRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The source plan with the derivative operands included -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.LocalElimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))

theorem factorRequest_growth (R : PacketRequest m n k b) :
    R.GrowthExtension (factorRequest C law i R) :=
  ⟨factorRequest_extends C law i R,rfl,Finset.Subset.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Only the input request changes. All the working choices,
including cuts, orders and comparisons, come from the old datum at
the enlarged request. Source: `03-separation.tex:91–112,132–147`,
`04-calculus.tex:46–77,223–241,356–402`. -/
def factorPlan (R : PacketRequest m n k b) : PlannedPacketRequest C R :=
  let P := law.choose.plan (factorRequest C law i R)
  { P with refines := (factorRequest_extends C law i R).trans P.refines }

def factorCoherence : PacketCoherence C law.choose.coherenceOrder (factorPlan C law i) where
  identifies R S := law.choose.coherence.identifies
    (factorRequest C law i R) (factorRequest C law i S)
  identifies_flag R S := law.choose.coherence.identifies_flag
    (factorRequest C law i R) (factorRequest C law i S)

/-- Later extensions of the current path keep the original history
and successor. The enlarged request is used only for the initial
selection. Source: `03-separation.tex:91–112,1211–1287`. -/
def factorAvailability : PacketAvailability C (factorPlan C law i) :=
  let V := law.choose.availability
  { V with
    initial_joins := fun R => V.initial_joins (factorRequest C law i R)
    through_anchors := fun R => V.through_anchors (factorRequest C law i R) }

variable {R : PacketRequest m n k b} {r : ℝ}

def factorFamily (A : SelectedHistoryFamily law.choose.availability r R) :
    SelectedHistoryFamily (factorAvailability C law i) r R :=
  { A with family := A.family }

def originalFamily (A : SelectedHistoryFamily (factorAvailability C law i) r R) :
    SelectedHistoryFamily law.choose.availability r R :=
  { A with family := A.family }

def factorCertificate (R : PacketRequest m n k b)
    (A : SelectedHistoryFamily (factorAvailability C law i)
      law.choose.uniform_forward_anchors.rateConstant R) : Prop :=
  law.choose.uniform_forward_anchors.certified R (originalFamily C law i A)

#print axioms factorPlan
#print axioms factorCoherence
#print axioms factorAvailability
#print axioms factorCertificate

end Hilbert16.CleanRoom.Calculation
