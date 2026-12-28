import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomBoundsData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomTests
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ActualRoomNumericalBounds
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTest F n b R} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)}

/-- Reassign the actual ordinary room while retaining finite bounds and their
fixed source witnesses at every numerical loss level and cut.
Source: 03-separation.tex:91–112;04-calculus.tex:46–77,101–158,407–429. -/
def passiveBoundsWithOrdinaryRoom (O : OrdinaryRoom n b)
    (hv : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      (A.test i).ordinary.value z ∈ O.larger) (B : DifferentiatedPacketBounds A E) :
    DifferentiatedPacketBounds (passiveFamilyWithOrdinaryRoom A O hv)
      (fun i => passiveEvaluationWithOrdinaryRoom O (hv i) (E i)) where
  toUniformPacketBounds := PassiveActualRoomTransport.uniformBounds O hv B.toUniformPacketBounds
  fixedSourceLossData := PassiveActualRoomTransport.fixedData O hv B.toUniformPacketBounds B.fixedSourceLossData
  sourceLossEvent := fun epsilon hepsilon =>
    let ⟨K0, H0, hexpr, htail⟩ := B.sourceLossEvent epsilon hepsilon
    ⟨K0, H0, hexpr, fun K H hK hH =>
      let ⟨hconstant, hbound⟩ := htail K H hK hH
      ⟨hconstant, fun hbase =>
        passiveActualRoom_numericalBounds O hv B.toUniformPacketBounds B.fixedSourceLossData (hbound hbase)⟩⟩
  background_transition := fun l sign j t ht hmt => {
    truncation := (B.background_transition l sign j t ht hmt).truncation
    truncation_terms := (B.background_transition l sign j t ht hmt).truncation_terms
    cutoff_positive := (B.background_transition l sign j t ht hmt).cutoff_positive
    evaluation := fun i => PassiveActualRoomTransport.formula O (hv i) (E i) ((B.background_transition l sign j t ht hmt).evaluation i)
    estimate := (B.background_transition l sign j t ht hmt).estimate
    zero_child := (B.background_transition l sign j t ht hmt).zero_child }
  background_label_transition := fun l sign j a t ht ha hreq => {
    truncation := (B.background_label_transition l sign j a t ht ha hreq).truncation
    truncation_terms := (B.background_label_transition l sign j a t ht ha hreq).truncation_terms
    evaluation := fun i => PassiveActualRoomTransport.formula O (hv i) (E i)
      ((B.background_label_transition l sign j a t ht ha hreq).evaluation i)
    estimate := (B.background_label_transition l sign j a t ht ha hreq).estimate }
  differentiated_background_join := B.differentiated_background_join

end Hilbert16.OrdinaryPacketPackages
