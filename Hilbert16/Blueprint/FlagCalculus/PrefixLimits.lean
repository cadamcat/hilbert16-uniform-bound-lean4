import Hilbert16.Blueprint.FlagCalculus.Cleanup.RawZeroFringeEstimateOn
import Hilbert16.Blueprint.SeparationResults
/-!
# Uniform leading limits for actual selected prefixes

The remaining normalization is evaluated in the current band background.
The usable part of a band ends at its buffered side. A finite request fixes
the required prefixes before common estimates are obtained on a family.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open Hilbert16.InversePackets.DatumEstimates (RawZeroFringeEstimateOn)
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The positive-real-part portion used for packet limits, including the
owning fringe and the buffered side. Source: 03-separation.tex:237–253. -/
def usablePacketBand (T : PacketTest F n b R) (sign : Bool) (j : Fin m) : Set ℂ :=
  {z ∈ (T.geometry.room sign j).domain |
    signedHeight sign z ≤ (T.geometry.room sign j).side z.re}

/-- A first paired leaf, with zero meaning the full analytic germ. -/
def FirstPairedExponent (C : PacketCore Tag F n b) (ν : Retest.FlagExponent m) : Prop :=
  (∃ sign, (C.tree.array sign).coeff ν ≠ 0) ∧
    ∀ sign μ, μ < ν → (C.tree.array sign).coeff μ = 0

/-- The support theorem supplies exactly the first-leaf input of the
angular prefix construction. Source: 03-separation.tex:214–220,1288–1294. -/
theorem first_paired_exponent (C : PacketCore Tag F n b) (h : ¬ C.tree.array.IsZero) :
    ∃ ν, FirstPairedExponent C ν := by
  exact first_paired_coefficient C.tree.array h

end Hilbert16.Blueprint
