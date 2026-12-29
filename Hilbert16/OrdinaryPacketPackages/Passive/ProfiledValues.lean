import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.PacketData
/-! # Simultaneous scalar profiles for ordinary value offsets -/

noncomputable section
namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

/-- One scalar profile acts on the whole affine displacement.
Source: 04-calculus.tex:717–729,743–744,777–779. -/
def profiledOrdinaryValue {d : ℕ} (b target : Space d) (theta : ℂ) : ComplexSpace d :=
  fun j => (b j : ℂ) + theta * ((target j : ℂ) - (b j : ℂ))

end Hilbert16.OrdinaryPacketPackages
