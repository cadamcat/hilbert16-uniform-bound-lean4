import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Direction
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Unit
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The first nonzero homogeneous Taylor term of a nonunit -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  (source : RootCertificate P A)

/-- The selected nonzero coefficient at a nonunit has a positive
finite directional order. Source: `05-elimination.tex:687–719`. -/
theorem firstTerm : FirstTerm source := by
  intro calculus X i nz nonunit
  obtain ⟨ok,pos,can,⟨L⟩,coeff,actual⟩ := X.leading_normalization calculus i nz
  have both (sign : Bool) : ((X.slots i).core.tree.array sign).coeff (X.firstExponent i nz) =
      realCoefficientGerm L.value L.analytic_at :=
    (coeff sign).symm.trans (L.zero_coefficient sign)
  have first : FirstPairedExponent (X.slots i).core (X.firstExponent i nz) :=
    (first_paired_exponent _ nz).choose_spec
  obtain ⟨sg,nonzero⟩ := first.1
  have nonzeroGerm : realCoefficientGerm L.value L.analytic_at ≠ 0 := by
    intro zero
    exact nonzero ((both sg).trans zero)
  have vanish : L.value X.b = 0 := by
    by_contra ne
    apply nonunit
    apply X.unit_of_first i calculus nz
    intro sign
    rw [both sign]
    exact Complex.ofReal_ne_zero.mpr ne
  obtain ⟨j,v,_,lower,top⟩ := first_direction L.analytic_at nonzeroGerm vanish
  exact ⟨j + 1, Nat.succ_pos _, nz, L.value, L.analytic_at, both,
    fun p hp => lower p (Nat.le_of_lt_succ hp), v, top⟩

#print axioms firstTerm

end Hilbert16.CleanRoom.InductionCases
