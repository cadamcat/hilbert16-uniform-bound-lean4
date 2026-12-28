import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ArrayZeroOfRealTargets
/-! # Array uniqueness for two packets with a difference datum

Form the literal difference on the common frame. If it vanishes on
its real room, separation forces its entire signed array to vanish.
The convolution formula then identifies the two original arrays.
Source: `03-separation.tex:222–253`, `04-calculus.tex:245–313,607–615`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The two-input polynomial taking the first packet minus the second. -/
def packetDifference : PacketPolynomial 2 :=
  .add (.input 0) (.mul (.constant (-1)) (.input 1))

/-- Two packets with a datum for their common-frame difference have the
same signed array when their real functions agree on that room. -/
theorem pairedArray_eq_of_common_real_packet (X : PacketTuple C 2)
    (P : FramePolynomialPacket X packetDifference)
    (same : ∀ x ∈ P.core.realDomain, (X.core 0).realFunction x = (X.core 1).realFunction x) :
    (X.core 0).tree.array = (X.core 1).tree.array := by
  have zero : P.core.tree.array.IsZero := by
    apply array_isZero_of_real_zero_on_target_tail P.data
    filter_upwards [P.core.ordinaryDomain_open.mem_nhds P.core.ordinary_contains] with t ht
    apply Eventually.of_forall
    intro q
    let x := Fin.append t (packetFreeInput (P.data.regime.point q))
    have free := ((P.core.real_domain_product _).mp (P.data.regime.admissible q)).2
    have inside : x ∈ P.core.realDomain := (P.core.real_domain_product x).mpr
      ⟨by simpa only [x, Fin.append_left] using ht,
        by simpa only [x, Fin.append_right, packetFreeInput] using free⟩
    change P.core.realFunction x = 0
    rw [← P.core.realFunction_identity x inside, P.actual.real_identity x inside]
    simp only [packetDifference, PacketPolynomial.eval, (X.core _).realFunction_identity,
      same x inside, neg_one_mul, add_neg_cancel]
  have negative : ComplexOrdinaryGerm.ofFun (x := b) (fun _ => (-1 : ℂ)) analyticAt_const = -1 := by
    apply Subtype.ext
    rfl
  funext sign
  apply Retest.CoefficientArray.ext
  funext ν
  have series := congrFun (congrArg HahnSeries.coeff (P.formal sign)) ν
  change (P.core.tree.array sign).coeff ν = _ at series
  rw [zero sign ν] at series
  simp only [packetDifference, PacketPolynomial.series, HahnSeries.coeff_add,
    HahnSeries.coeff_single_zero_mul, negative] at series
  change 0 = ((X.core 0).tree.array sign).coeff ν +
    (-1 : ComplexOrdinaryGerm b) * ((X.core 1).tree.array sign).coeff ν at series
  exact sub_eq_zero.mp (by simpa only [neg_one_mul, sub_eq_add_neg] using series.symm)

#print axioms pairedArray_eq_of_common_real_packet

end Hilbert16.CleanRoom
