import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
/-! # The cutoff control of differentiated bounds

The factors of bounds at a point at or below the side of a band are affine in every bound of the scales of the rooms at
that point and of the entering constants there. This is the part of the scale control which the losses at cutoff
sources read.
Source: `03-separation.tex:149–158,174–191`; `04-calculus.tex:407–415`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The factors of the bounds at points at or below the side of a band, ready past a threshold, are affine in every
bound of the scales of the rooms there and of the entering constants.
Source: `03-separation.tex:149–158,174–191`; `04-calculus.tex:407–415`. -/
def CutoffFactorControl {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    {E : ∀ i, PacketEvaluation C (T.test i)} (B : DifferentiatedPacketBounds T E) (H : RateThreshold m) : Prop :=
  ∃ κ c : ℝ, 0 ≤ κ ∧ 0 ≤ c ∧
    ∀ i sign j z V, z ∈ ((T.test i).geometry.room sign j).belowSide → H.Ready (T.test i).path z.re →
      (∀ sign' (p l : Fin m), p ≤ l → z ∈ ((T.test i).geometry.room sign' p).domain →
        |(((T.test i).geometry.determination sign' p).scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination sign' p).scale l z) ≤ V) →
      (∀ sign' p, z ∈ ((T.test i).geometry.room sign' p).belowSide →
        z ∉ ((T.test i).geometry.room sign' p).fringe → (T.test i).path.enteringExceptional p ≤ V) →
      NumericalLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData κ c i sign j z V

section Control

variable {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (T.test i)} {B : DifferentiatedPacketBounds T E}

/-- The cutoff control holds past a stronger threshold. -/
theorem CutoffFactorControl.mono {H H' : RateThreshold m} (control : CutoffFactorControl T B H)
    (stronger : ∀ i u, H'.Ready (T.test i).path u → H.Ready (T.test i).path u) : CutoffFactorControl T B H' := by
  obtain ⟨κ, c, hκ, hc, cutoff⟩ := control
  exact ⟨κ, c, hκ, hc, fun i sign j z V below ready => cutoff i sign j z V below (stronger i _ ready)⟩

end Control

#print axioms CutoffFactorControl.mono

end Hilbert16.CleanRoom
