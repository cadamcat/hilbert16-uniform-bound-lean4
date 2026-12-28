import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Owning exponents of grafted band atlases

Source: 04-calculus.tex:356–360.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. By `BA.array` a nonzero coefficient at `ν` is a nonzero
coefficient of the tail of `a := exponentCoordinates m ν i`; by `BD.absent_tail`
`a ∈ BD.children sign`, so `0 ≤ a` by `hnn`. -/
/-- With nonnegative children, a grafted atlas has nonnegative owning exponents.
Source: 04-calculus.tex:356–360. -/
theorem bandAtlas_nonneg {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD)
    (hnn : ∀ sign a, a ∈ BD.children sign → 0 ≤ a) :
    ∀ sign ν, (BA.atlas.tree.array sign).coeff ν ≠ 0 → 0 ≤ exponentCoordinates m ν i := by
  intro sign ν hcoeff
  have harr := BA.array sign ν
  rw [harr] at hcoeff
  split_ifs at hcoeff with hcond
  · apply hnn sign
    by_contra hnotin
    exact hcoeff (BD.absent_tail sign (exponentCoordinates m ν i) hnotin ν)
  · contradiction

end Hilbert16.OwningSymbols
