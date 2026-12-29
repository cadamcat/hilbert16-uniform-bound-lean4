import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.CleanRoom.Tools.RetestFormalZeroUniqueness
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.SolveRoom
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.RetestChartBackgrounds
import Hilbert16.CleanRoom.Tools.PrimitiveFlagRebase
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.SelectedFloor
import Hilbert16.Blueprint.FlagCalculus.ScalarGraphSources
import Hilbert16.CleanRoom.Tools.RetestImplicitGrafts
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.RowGerm
import Hilbert16.Blueprint.FlagCalculus.HeldPreparationLists
import Hilbert16.CleanRoom.Tools.RetestFrameSources
import Hilbert16.CleanRoom.Tools.RetestSharedRealTargets
/-! # The common leading germ on physically identical real charts -/

noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Classical Hilbert16.Blueprint Hilbert16.Retest Hilbert16.OwningSymbols
open scoped Topology

variable {Tag Tag' : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Q : PacketCore Tag' F n b} {R : PacketRequest m n k b}

/-- The ratio of two normalizing monomials at a physical flag target is
exactly the monomial of their exponent difference. -/
theorem PacketTargets.normalizedValue_ratio (T : PacketTargets C R) (ν μ : FlagExponent m) (q : ℕ) :
    T.normalizedValue ν q =
      (Real.exp (-(∑ j, exponentCoordinates m (μ-ν) j * T.flag.scale q j)) : ℂ) * T.normalizedValue μ q := by
  rw [PacketTargets.normalizedValue_real,PacketTargets.normalizedValue_real,Complex.ofReal_exp,← mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast
  have expEq : μ = (μ-ν)+ν := (sub_add_cancel μ ν).symm
  have coords (j : Fin m) : exponentCoordinates m μ j = exponentCoordinates m (μ-ν) j + exponentCoordinates m ν j := by
    have h := congrArg (fun x => exponentCoordinates m x j) expEq
    rw [exponentCoordinates_add_exact,Pi.add_apply] at h
    exact h
  have sumEq : (∑ j, (exponentCoordinates m μ j : ℂ) * (T.flag.scale q j : ℂ)) =
      (∑ j, (exponentCoordinates m (μ-ν) j : ℂ) * (T.flag.scale q j : ℂ)) +
        ∑ j, (exponentCoordinates m ν j : ℂ) * (T.flag.scale q j : ℂ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [coords j,Complex.ofReal_add,add_mul]
  rw [sumEq]
  ring

/-- For a fixed ordinary probe, the actual leading estimate is a
convergent normalized physical value. -/
theorem PacketTargets.normalizedValue_limit_constant (T : PacketTargets C R) (ν : FlagExponent m)
    (t : Space n) (ordinary : ∀ q j, T.point q (Fin.castAdd k j) = t j)
    (limit : Tendsto (fun q => T.normalizedValue ν q - T.coefficientValue ν q) atTop (𝓝 0)) :
    Tendsto (T.normalizedValue ν) atTop
      (𝓝 ((C.coefficient true (exponentCoordinates m ν)).value (fun j => (t j : ℂ)))) := by
  let c := (C.coefficient true (exponentCoordinates m ν)).value (fun j => (t j : ℂ))
  have coefficient (q : ℕ) : T.coefficientValue ν q = c := by
    unfold PacketTargets.coefficientValue c
    congr 1
    funext j
    rw [ordinary q j]
  have eq : (fun q => T.normalizedValue ν q - T.coefficientValue ν q) =
      fun q => T.normalizedValue ν q - c := funext fun q => by rw [coefficient]
  rw [eq] at limit
  have h := limit.add (tendsto_const_nhds (x := c))
  simpa only [zero_add,sub_add_cancel] using h

end Hilbert16.CleanRoom
