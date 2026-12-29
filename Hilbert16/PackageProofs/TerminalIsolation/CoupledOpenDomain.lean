import Hilbert16.Blueprint.CoupledPackets
/-!
# Openness of the original coupled domain

The entering-boundary identity expresses each inner collar width through
two continuous contour functions on its actual ray. The finite union of
open stopped band rooms is therefore open.
Source: 03-separation.tex:114–120,270–294.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalIsolation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every band room domain is open in `ℂ`. -/
theorem bandRoom_domain_isOpen {sign : Bool} (B : BandRoom sign) :
    IsOpen B.domain := by
  have hheight : Continuous (signedHeight sign) :=
    continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (B.continuous_lower.comp Complex.continuous_re) hheight).inter
      (isOpen_lt hheight (B.continuous_upper.comp Complex.continuous_re)))

end Hilbert16.PackageProofs.TerminalIsolation
