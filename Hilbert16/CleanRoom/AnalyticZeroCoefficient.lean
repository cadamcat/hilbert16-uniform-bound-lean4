import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticInput
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.PacketCalculus.AnalyticArrayCoefficient
import Hilbert16.PacketCalculus.Pending.RetestTaylorAnalytic
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.TaylorGerm
/-! # The constant coefficient of the calculated analytic operation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.PacketCalculus
open scoped Topology

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  (Y : Fin s → PacketCore T F n b) (G : ComplexSpace s → ℂ)

/-- The ordinary values used in the coefficient formula are
the actual representatives chosen by the arguments.
Source: `04-calculus.tex:197–209,245–285,623–652`. -/
def ordinaryTuple (t : Space n) : ComplexSpace s :=
  fun i => ((Y i).coefficient true 0).value (fun j => (t j : ℂ))

theorem coefficient_as_array (sign : Bool) (ν : Retest.FlagExponent m) :
    coefficient Y G sign ν =
      arrayAnalyticCoefficient G (ordinaryTuple Y) (fun i => (Y i).tree.array) sign ν := rfl

theorem coefficient_negative (sign : Bool) (ν : Retest.FlagExponent m) (neg : ν < 0) :
    coefficient Y G sign ν = 0 := by
  rw [coefficient_as_array,arrayAnalyticCoefficient]
  refine Finset.sum_eq_zero fun word mem => ?_
  rw [arrayAnalyticWords,Set.Finite.mem_toFinset] at mem
  have bound : 0 ≤ word.sum := List.sum_nonneg fun i hi => (mem.1 i hi).1.le
  exact False.elim (neg.not_ge (mem.2 ▸ bound))

/-- The empty word is the only contribution to exponent zero.
The result holds for the whole ordinary germ on both sides.
Source: `04-calculus.tex:245–285,623–652,1091–1105`. -/
theorem coefficient_zero (sign : Bool) :
    coefficient Y G sign 0 = ((fun t => G (ordinaryTuple Y t)) : Germ (𝓝 b) ℂ) := by
  let S := fun i => (Y i).tree.array
  have words : arrayAnalyticWords S sign 0 = {[]} := by
    ext word
    rw [arrayAnalyticWords,Set.Finite.mem_toFinset,Retest.coefficientWords_zero
      (B := arrayIncrementSupport S sign) (fun _ h => h.1)]
    simp
  rw [coefficient_as_array,arrayAnalyticCoefficient,words,Finset.sum_singleton]
  simp [arrayAnalyticWeight]

/-- At the limiting input both actual output representatives
of a successful analytic operation have the prescribed value.
Source: `04-calculus.tex:197–209,623–652`. -/
theorem analyticStep.zero_value {C K : PacketCore T F n b} {U : Set (ComplexSpace s)}
    (op : analyticStep C Y G U K) (sign : Bool) :
    (K.coefficient sign 0).value (fun j => (b j : ℂ)) = G (ordinaryTuple Y b) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,coeff⟩ := op
  have h := (K.coefficient sign 0).coefficient_germ
  have zero := congrArg (fun ν => ((K.tree.array sign).coeff ν : Germ (𝓝 b) ℂ))
    (exponentOfCoordinates_zero m)
  exact congrArg (fun g : Germ (𝓝 b) ℂ => Germ.value g)
    (h.trans (zero.trans ((coeff sign 0).trans (coefficient_zero Y G sign))))

#print axioms coefficient_as_array
#print axioms coefficient_negative
#print axioms coefficient_zero
#print axioms analyticStep.zero_value

end Hilbert16.CleanRoom.Calculation
