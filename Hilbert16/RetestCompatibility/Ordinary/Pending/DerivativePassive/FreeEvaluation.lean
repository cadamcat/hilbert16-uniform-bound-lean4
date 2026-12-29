import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.OwningSymbols.Pending.FreeSymbolAtlas
import Hilbert16.IndependentDerivatives.SourceControls.FreeTail
/-! # Free-node derivative symbols with a retained atlas -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive.FreeSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem free_bandRoom_domain_isOpen {sign : Bool} (B : BandRoom sign) : IsOpen B.domain := by
  have hre : Continuous fun z : ℂ => z.re := Complex.continuous_re
  have hheight : Continuous fun z : ℂ => signedHeight sign z :=
    continuous_const.mul Complex.continuous_im
  have hlower : Continuous fun z : ℂ => B.lower z.re := B.continuous_lower.comp hre
  have hupper : Continuous fun z : ℂ => B.upper z.re := B.continuous_upper.comp hre
  have hset : B.domain =
      {z : ℂ | B.start < z.re} ∩
        ({z | B.lower z.re < signedHeight sign z} ∩
          {z | signedHeight sign z < B.upper z.re}) := by
    ext z
    simp [BandRoom.domain]
  rw [hset]
  exact (isOpen_lt continuous_const hre).inter
    ((isOpen_lt hlower hheight).inter (isOpen_lt hheight hupper))

theorem norm_freeSymbolValue_le_one (slot : ComplexDerivativeSlot (n + k)) (l : Fin k) :
    ‖freeSymbolValue slot l‖ ≤ 1 := by
  unfold freeSymbolValue
  rw [norm_neg, Pi.single_apply]
  split_ifs with _ him
  · simp [Complex.norm_I]
  · simp
  · simp

end Hilbert16.RetestCompatibility.DerivativePassive.FreeSymbols
