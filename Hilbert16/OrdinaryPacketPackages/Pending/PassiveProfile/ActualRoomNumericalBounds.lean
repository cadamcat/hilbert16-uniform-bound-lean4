import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomBoundsData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomTests
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTest F n b R} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)}

/-- The fixed source data retain their numerical loss bounds at the same
epsilon, constant and threshold after reassigning the actual ordinary room.
Source: 03-separation.tex:93–103;04-calculus.tex:407–429. -/
/- Use PassiveActualRoomTransport.originalIndex for each new source index.
Copy all ten numerical clauses at that original index. Source costs,
precision, supports, jets and normalization/join data are the same.
Keep the supplied epsilon, K and H; choose no further threshold. -/
theorem passiveActualRoom_numericalBounds (O : OrdinaryRoom n b)
    (hv : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      (A.test i).ordinary.value z ∈ O.larger) (U : UniformPacketBounds A E)
    (D : FixedSourceLossData A E U) {epsilon K : ℝ} {H : RateThreshold m}
    (B : NumericalSourceLossBounds A E U D epsilon K H) :
    NumericalSourceLossBounds (passiveFamilyWithOrdinaryRoom A O hv)
      (fun i => passiveEvaluationWithOrdinaryRoom O (hv i) (E i))
      (PassiveActualRoomTransport.uniformBounds O hv U) (PassiveActualRoomTransport.fixedData O hv U D) epsilon K H := by
  let orig := PassiveActualRoomTransport.originalIndex O hv U
  refine
    { cost_large := fun s z hz hReady => B.cost_large (orig s) z hz hReady
      cutoff_raw_loss := fun s hjoin sign α hlbl word hword z hz hReady hloss =>
        B.cutoff_raw_loss (orig s) hjoin sign α hlbl word hword z hz hReady hloss
      cutoff_background_raw_loss := fun s hjoin sign j α l hreq word hword z hz hReady hdomain =>
        B.cutoff_background_raw_loss (orig s) hjoin sign j α l hreq word hword z hz hReady hdomain
      cutoff_background_loss := fun s hjoin l word hword z hz hReady =>
        B.cutoff_background_loss (orig s) hjoin l word hword z hz hReady
      cutoff_rule_loss := fun s c r hr hd hl cos hc hmech word hword z hz hReady =>
        B.cutoff_rule_loss (orig s) c r hr hd hl cos hc hmech word hword z hz hReady
      cutoff_normalization_loss := fun s hjoin r hr hband word hword z hz hReady =>
        B.cutoff_normalization_loss (orig s) hjoin r hr hband word hword z hz hReady
      cutoff_scale_loss := fun s hjoin sign j l hjl z hz hReady hdomain =>
        B.cutoff_scale_loss (orig s) hjoin sign j l hjl z hz hReady hdomain
      join_normalization_loss := fun s j hjoin r hr hband word hword z hz hReady hcollar =>
        B.join_normalization_loss (orig s) j hjoin r hr hband word hword z hz hReady hcollar
      later_join_normalization_loss := fun s j hjoin r hr hband word hword z hz hReady hdomain =>
        B.later_join_normalization_loss (orig s) j hjoin r hr hband word hword z hz hReady hdomain
      join_factor_loss := fun s j hjoin z hz hReady =>
        B.join_factor_loss (orig s) j hjoin z hz hReady }

end Hilbert16.OrdinaryPacketPackages
