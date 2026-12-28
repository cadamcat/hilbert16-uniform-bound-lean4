import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagSum
/-!
# Elementary facts about the ratio regime of a mixed substitution
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- The leading index of a coefficient vector is the first entry that is positive, when
every earlier entry vanishes. -/
private theorem leadIndex_eq_of_leading {m : ℕ} {c : Space m} {i : Fin m}
    (hi : 0 < c i) (hlt : ∀ j, j < i → c j = 0) : leadIndex c = (i : WithTop (Fin m)) := by
  classical
  unfold leadIndex
  apply le_antisymm
  · exact Finset.min_le (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.ne'⟩)
  · apply Finset.le_min
    intro j hj
    have hj' : c j ≠ 0 := (Finset.mem_filter.mp hj).2
    exact WithTop.coe_le_coe.mpr (not_lt.mp fun h => hj' (hlt j h))

/-- The leading value of a coefficient vector is its first entry, which is positive when that
entry is positive and every earlier entry vanishes. -/
private theorem leadValue_pos_of_leading {m : ℕ} {c : Space m} {i : Fin m}
    (hi : 0 < c i) (hlt : ∀ j, j < i → c j = 0) : 0 < leadValue c := by
  unfold leadValue
  rw [leadIndex_eq_of_leading hi hlt]
  exact hi

/-- A clock expression that is primary has a positive leading value in the flag scales. -/
private theorem clockCoefficient_leadValue_pos {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (e : ClockExpression D r primary) (h : e.IsPrimary) : 0 < leadValue (clockCoefficient e) := by
  cases e with
  | primary i =>
    obtain ⟨j, hj, hlt⟩ := (primary i).positive_leading
    exact leadValue_pos_of_leading hj hlt
  | ordinary _ => exact False.elim h

/- Proof sketch. Both clocks are primary (`A.large_clock_regime`, `.mixed` branch), so their coefficient vectors have
positive leading entries (`PrimaryCombination.positive_leading`); `leadIndex`/`leadValue` pick them (`Finset.min` of the
nonzero indices), hence `reg.leading j = leadValue … > 0` (`hA`, `mixedRegime`) and the ratio is positive. -/
/-- The leading ratio of a comparable regime is positive. -/
theorem mixedRegime_ratio_pos {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {C : MixedCertificate K S} {reg : MixedRegime}
    (hreg : reg.order = .eq) {A : PrimitiveFlagMap (.mixed S C) D} (hA : mixedRegime A = reg) :
    0 < reg.ratio := by
  subst hA
  have h0 : (A.clockExpression 0).IsPrimary := A.large_clock_regime.1
  have h1 : (A.clockExpression 1).IsPrimary := A.large_clock_regime.2.1
  have p0 : 0 < (mixedRegime A).leading 0 :=
    clockCoefficient_leadValue_pos (A.clockExpression 0) h0
  have p1 : 0 < (mixedRegime A).leading 1 :=
    clockCoefficient_leadValue_pos (A.clockExpression 1) h1
  unfold MixedRegime.ratio
  exact div_pos p1 p0

/- Proof sketch. `reg.proportional = decide (c₁ = (leadValue c₁ / leadValue c₀) • c₀)` (`mixedRegime`, `hA`), so
`decide_eq_true_iff` gives the equation, with `reg.ratio = reg.leading 1 / reg.leading 0` (`MixedRegime.ratio`). -/
/-- Proportional regimes have proportional clock coefficient vectors with the leading ratio. -/
theorem mixedRegime_proportional {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {S : MixedSpec} {C : MixedCertificate K S} {reg : MixedRegime}
    (hprop : reg.proportional = true) {A : PrimitiveFlagMap (.mixed S C) D} (hA : mixedRegime A = reg) :
    clockCoefficient (A.clockExpression 1) = reg.ratio • clockCoefficient (A.clockExpression 0) := by
  subst hA
  unfold MixedRegime.ratio mixedRegime
  exact of_decide_eq_true hprop

end Hilbert16.MixedLayers
