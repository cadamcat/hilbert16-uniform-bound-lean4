import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.Pending.RegimeFacts
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof sketch. Comparable regime: `compare (leadIndex c_L) (leadIndex c_W) = .eq` (`mixedRegime`, `hreg`), so both coefficient
vectors have the same leading node, which is the leading node of the primary first clock (`mixedLeadNode A`, the positive leading
node of `mixedPrimary A`, equal to `leadIndex c_L`); below it both vanish. -/
theorem mixedRegime_clock_lead {reg : MixedRegime} (hreg : reg.order = .eq) {A : PrimitiveFlagMap (.mixed S C) D}
    (hA : mixedRegime A = reg) :
    ∀ (i : Fin 2) (l : Fin m), l < mixedLeadNode A → clockCoefficients (A.clockExpression i) l = 0 := by
  have horder : compare (leadIndex (clockCoefficient (A.clockExpression 0)))
      (leadIndex (clockCoefficient (A.clockExpression 1))) = .eq := by
    have hfields := congrArg MixedRegime.order hA
    have h := hfields.trans hreg
    simpa [mixedRegime] using h
  have hindex : leadIndex (clockCoefficient (A.clockExpression 0)) =
      leadIndex (clockCoefficient (A.clockExpression 1)) :=
    compare_eq_iff_eq.mp horder
  have hprimary : clockCoefficient (A.clockExpression 0) = (mixedPrimary A).coefficient := by
    have h := (mixed_first_clock_primary A).choose_spec
    conv_lhs => rw [h]
    rfl
  have hlead0 : leadIndex (clockCoefficient (A.clockExpression 0)) =
      (mixedLeadNode A : WithTop (Fin m)) := by
    rw [hprimary]
    unfold leadIndex
    apply le_antisymm
    · apply Finset.min_le
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ne_of_gt (mixedPrimary A).positive_leading.choose_spec.1
    · apply Finset.le_min
      intro j hj
      have hjne : (mixedPrimary A).coefficient j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hnot : ¬ j < mixedLeadNode A := by
        intro hjlt
        exact hjne ((mixedPrimary A).positive_leading.choose_spec.2 j hjlt)
      exact WithTop.coe_le_coe.mpr (le_of_not_gt hnot)
  have hlead1 : leadIndex (clockCoefficient (A.clockExpression 1)) =
      (mixedLeadNode A : WithTop (Fin m)) := by
    rw [← hindex, hlead0]
  intro i l hl
  fin_cases i
  · change clockCoefficient (A.clockExpression 0) l = 0
    rw [hprimary]
    exact (mixedPrimary A).positive_leading.choose_spec.2 l hl
  · change clockCoefficient (A.clockExpression 1) l = 0
    by_contra hzero
    have hmem : l ∈ (Finset.univ.filter fun j : Fin m =>
        clockCoefficient (A.clockExpression 1) j ≠ 0) := by
      simp [hzero]
    have hmin : leadIndex (clockCoefficient (A.clockExpression 1)) ≤ (l : WithTop (Fin m)) := by
      unfold leadIndex
      exact Finset.min_le hmem
    have hile : (mixedLeadNode A : WithTop (Fin m)) ≤ (l : WithTop (Fin m)) := by
      rw [← hlead1]
      exact hmin
    exact (not_le_of_gt hl) (WithTop.coe_le_coe.mp hile)

end Hilbert16.MixedLayers
