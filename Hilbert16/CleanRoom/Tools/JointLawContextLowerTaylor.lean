import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Tools.JointLawLowerProfileTaylor
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
/-! # Lower planned Taylor orders on selected context tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R O W : PacketRequest m n k b} {ι : Type}

/-- Order weakening preserves the ordinary Taylor comparison on the entire
retained test. A single angular height cap and the higher real jets pay
the discarded Taylor coefficients before any sample is chosen.
Source: 04-calculus.tex:46–57,110–122,745–786. -/
def ordinaryTaylor_on_fullRoomWeaken (A : ControlledPacketTests F b O ι)
    (fit : R.Refines O) (H : OrdinaryTaylorControl A O.taylorOrder) :
    OrdinaryTaylorControl (fullRoomWeakenFamily A fit A.commonBound le_rfl) R.taylorOrder := by
  have level : R.taylorOrder ≤ O.taylorOrder := fit.2.2.2.2.2.2.2.2.2.1
  have cut (i : ι) : (A.test i).workingAnchor - O.backstep ≤ (A.test i).workingAnchor - R.backstep :=
    sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 _
  have realDomain (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (inside : z ∈ ((A.test i).geometry.room sign j).domain) :
      (z.re : ℂ) ∈ (A.test i).ordinary.domain := by
    have past := (A.test i).cut_lt_re_of_mem_room inside
    exact A.ordinary_forward_strip i (z.re : ℂ)
      (by simpa only [Complex.ofReal_re, (A.test i).geometry_backstep] using past)
      (by simpa only [Complex.ofReal_re] using past.le)
      (by simpa using (A.test i).ordinary.halfWidth_positive)
  let lower := ordinaryTaylorProfile_lower H level (A.commonBound ^ 2)
    (controlledFamily_height_square A A.commonBound le_rfl) realDomain
  exact {
    constant := lower.constant
    constant_positive := lower.constant_positive
    smallJets := lower.smallJets
    real_jet_bound := fun i j a ha u hu forward =>
      lower.real_jet_bound i j a ha u hu ((cut i).trans forward)
    positive_jet_small := fun L i j a positive ha u hu forward near =>
      lower.positive_jet_small L i j a positive ha u hu ((cut i).trans forward) near
    comparison := fun i sign band j u v here forward =>
      lower.comparison i sign band j u v ((A.test i).weaken_domain_subset fit here) ((cut i).trans forward) }

#print axioms ordinaryTaylor_on_fullRoomWeaken
end Hilbert16.CleanRoom.JointGrowth
