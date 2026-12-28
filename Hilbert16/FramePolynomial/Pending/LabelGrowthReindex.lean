import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint

/- Keep the witness threshold and its comparison coverage: reindex preserves
the family threshold. Reindex each of raw_growth, side_growth,
background_raw_growth and background_raw_side by the supplied index map.
No bound, domain, threshold constant or growth constant changes. -/
/-- Selecting members of a controlled family keeps its label growth.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,288–304. -/
theorem framePolyLabelGrowth_reindex {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι κ : Type}
    (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i))
    (index : κ → ι) (J : PacketRequest m n k b) (c : ℝ)
    (hgrowth : PacketLabelGrowth T E J c) :
    PacketLabelGrowth (T.reindex index) (fun i => E (index i)) J c := by
  unfold PacketLabelGrowth at hgrowth ⊢
  obtain ⟨H, hcmp, hAt⟩ := hgrowth
  refine ⟨H, ?_, ?_⟩
  · intro e he
    simpa only [ControlledPacketTests.reindex] using hcmp e he
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i sign j α word hword z hz
      simpa only [ControlledPacketTests.reindex] using
        hAt.raw_growth (index i) sign j α word hword z hz
    · intro i sign j α word hword z hz hr
      simpa only [ControlledPacketTests.reindex] using
        hAt.side_growth (index i) sign j α word hword z hz hr
    · intro i sign j α l hmem word hword z hz hwin hr
      simpa only [ControlledPacketTests.reindex] using
        hAt.background_raw_growth (index i) sign j α l hmem word hword z hz hwin hr
    · intro i sign j α l hmem word hword z hz hwin hr
      simpa only [ControlledPacketTests.reindex] using
        hAt.background_raw_side (index i) sign j α l hmem word hword z hz hwin hr

end Hilbert16.FramePolynomial
