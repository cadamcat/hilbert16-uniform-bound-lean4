import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.BoxKernels.StableRoom.Kernel
/-! # Actual stable certificates and their compatible primitive libraries -/

noncomputable section

namespace Hilbert16.TerminalAtlas.PrimaryClock

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A genuine smaller kernel room whose actual certificate meets the
numerical bounds chosen by the primitive library. -/
structure CompatibleRoom {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) where
  room : Hilbert16.BoxKernels.StRoom S
  compatible : B.Compatible room.certificate

end Hilbert16.TerminalAtlas.PrimaryClock
