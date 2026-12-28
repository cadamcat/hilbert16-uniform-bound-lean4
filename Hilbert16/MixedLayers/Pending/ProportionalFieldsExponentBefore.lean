import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedLeadChild
import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.OneRateLayers.FlagPresentation
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedComparableChart

variable (X : MixedComparableChart G c₀ word A)

/- Proof sketch. `mixedExponent`: `ν c - p F_i` (`c` vanishes below the leading node, `F_i` vanishes up to `i`, `F.triangular`),
`F_i`, `F_i - F_l` with `l > i` (`MixedRatioUsed`: `c_l ≠ 0` forces `l ≥ i`, and `l ≠ i`) and `ν c` all vanish below `i`. -/
theorem exponent_before : ∀ ν (hν : 0 ≤ ν) t (l : Fin m), l < mixedLeadNode A →
    (X.baseRooms.presentation ν hν).exponent t l = 0 := by
  intro ν hν t l hl
  change (mixedExponent A ν (X.baseRooms.size ν) t) l = 0
  have hlead : ∀ j : Fin m, j < mixedLeadNode A → (mixedPrimary A).coefficient j = 0 := by
    intro j hj
    exact (mixedPrimary A).positive_leading.choose_spec.2 j hj
  have hclock : (mixedPrimary A).coefficient l = 0 := hlead l hl
  have hflag : F.coefficient (mixedLeadNode A) l = 0 :=
    F.triangular (mixedLeadNode A) l (le_of_lt hl)
  have ht : t.val < X.baseRooms.size ν + m + 2 := by
    exact t.isLt
  simp only [mixedExponent]
  by_cases hP : t.val ≤ X.baseRooms.size ν
  · rw [if_pos hP]
    by_cases hν0 : ν = 0
    · rw [if_pos hν0]
      simpa [hflag]
    · rw [if_neg hν0]
      simpa [hclock, hflag]
  · by_cases hP1 : t.val = X.baseRooms.size ν + 1
    · rw [if_neg hP, if_pos hP1]
      simpa [hflag]
    · have hP2 : X.baseRooms.size ν + 2 ≤ t.val := by omega
      have hjbound : t.val - (X.baseRooms.size ν + 2) < m := by omega
      let j : Fin m := ⟨t.val - (X.baseRooms.size ν + 2), hjbound⟩
      rw [if_neg hP, if_neg hP1, dif_pos hP2]
      by_cases hused : MixedRatioUsed A j
      · have hnotzero : (mixedPrimary A).coefficient j ≠ 0 := hused.2
        have hlead_le : mixedLeadNode A ≤ j := by
          by_contra h
          exact hnotzero (hlead j (lt_of_not_ge h))
        have hlj : l ≤ j := (le_of_lt hl).trans hlead_le
        have hflagj : F.coefficient j l = 0 := F.triangular j l hlj
        simpa [j, hused, hflag, hflagj]
      · rw [if_neg hused]
        by_cases hν0 : ν = 0 <;> simp [hν0, hflag, hclock]

end MixedComparableChart

end Hilbert16.MixedLayers
