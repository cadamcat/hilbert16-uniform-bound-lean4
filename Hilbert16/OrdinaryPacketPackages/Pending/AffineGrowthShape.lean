import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Coefficients
import Hilbert16.OrdinaryPacketPackages.Affine.DatumSource
import Hilbert16.OrdinaryPacketPackages.Affine.LabelGrowth
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.OrdinaryPacketPackages.Pending.AffineForwardFamilies
/-! # The transported affine growth constant reads only the shape -/

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The growth constant of the affinely transported packet reads only the shape of the request.
Source: 03-separation.tex:93–103; 04-calculus.tex:245–313. -/
theorem affineGrowthBound_sameShape {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    (b c : Space n) (L : Space n ≃L[ℝ] Space n) (P : AffineDatumSource Tag F n b)
    (Lr Lr' : PacketRequest m n k c) (h : Lr.SameGrowthShape Lr') :
    affineGrowthBound b c L P Lr = affineGrowthBound b c L P Lr' := by
  have hpush : (pushRequest b c L Lr).SameGrowthShape (pushRequest b c L Lr') := by
    unfold PacketRequest.SameGrowthShape at h ⊢
    obtain ⟨hl, hu, ht, hd⟩ := h
    refine ⟨hl, hu, ht, ?_⟩
    show pushWords L Lr.derivatives = pushWords L Lr'.derivatives
    rw [hd]
  unfold affineGrowthBound pulledGrowth
  obtain ⟨-, -, -, hd⟩ := h
  rw [hd, P.data.uniform_forward_anchors.growthBound_sameShape _ _ hpush]

end Hilbert16.OrdinaryPacketPackages
