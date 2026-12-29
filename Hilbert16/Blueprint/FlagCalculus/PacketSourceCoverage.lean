import Hilbert16.Blueprint.FlagCalculus.AmbientSourceCoverage
/-! # Full packet evaluations from original local source coverage -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Every original band domain is open. -/
theorem BandRoom.isOpen_domain {sign : Bool} (B : BandRoom sign) : IsOpen B.domain := by
  have height : Continuous (signedHeight sign) := continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (B.continuous_lower.comp Complex.continuous_re) height).inter
      (isOpen_lt height (B.continuous_upper.comp Complex.continuous_re)))

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

end Hilbert16.Blueprint
