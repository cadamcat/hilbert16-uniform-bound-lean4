import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Seam cutoffs of one state

The coupling of a state at level `p` needs, at every join `j < p` and on both
lateral sides, a smooth cutoff on the selected collar that is zero up to the
good contour and one above the middle half of the collar (its transition lies
in the upper half-collar), whose derivatives cost only a vanishing multiple of
the join cost at every point ready for the threshold of the state's bounds.
Below the good contour the coupled value is the lower piece: the other side's
central room reaches at most up to the first good contour (`first_lower`), so
the two lateral coupled values agree on the overlap of the coupled domains.
Source: 03-separation.tex:270–294, 379–411.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Selected seam cutoffs of one test at every join below level `p`, with the
half-collar buffers of a coupled packet and one vanishing derivative loss
measured against the join cost at every `H`-ready point (`H` is the threshold
of the packet sources). Source: 03-separation.tex:270–294, 379–411. -/
structure StateSeams {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (H : RateThreshold m) (p : Fin m) where
  /-- The selected cutoff of the join `j` on side `sign`. -/
  rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar
  /-- Zero up to the good contour (the transition lies in the upper half-collar, so the lateral
  coupled values agree where the other side's central room reaches, `first_lower`).
  Source: 03-separation.tex:270–284; 02-flags.tex:581–634. -/
  left : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
    signedHeight sign z ≤ (T.geometry.room sign j).good z.re → (rule sign j hj).value z = 0
  /-- One above the middle half of the collar. Source: 03-separation.tex:280–284. -/
  right : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
    (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re / 2 ≤
      signedHeight sign z → (rule sign j hj).value z = 1
  /-- The common vanishing loss. -/
  loss : VanishingModulus
  /-- Every directional derivative costs a vanishing multiple of the join cost.
  Source: 03-separation.tex:284–290, 379–411. -/
  loss_bound : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
    H.Ready T.path z.re → ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
      logPlusNorm (fderiv ℝ (rule sign j hj).value z direction) ≤
        loss.value z.re * T.path.joinCost j z.re

end Hilbert16.Separation
