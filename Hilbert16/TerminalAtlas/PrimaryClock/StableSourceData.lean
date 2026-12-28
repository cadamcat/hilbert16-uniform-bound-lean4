import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Terminal.Expressions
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

/-- Retain the actual restricted kernel certificate with a primitive
library of that same kernel and original stable specification. -/
structure StableSource (S : StableSpec) where
  room : Hilbert16.BoxKernels.StRoom S
  library : RetestablePrimitiveLibrary (.stable S room.certificate)

end Hilbert16.TerminalAtlas.PrimaryClock
