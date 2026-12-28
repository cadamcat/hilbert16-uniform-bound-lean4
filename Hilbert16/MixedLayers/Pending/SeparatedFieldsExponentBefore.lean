import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedSeparatedChart

variable (X : MixedSeparatedChart G c₀ word A)

/- Proof sketch. `mixedSepExponent`: `c_L`, `c_H` (`X.clock_lead`, `X.detuning_lead`), `F_i`, `F_{i'}`, `F_l` (`l > i`) all vanish
below `i` (`F.triangular`). -/
theorem exponent_before : ∀ ν (hν : 0 ≤ ν) t (l : Fin m), l < mixedLeadNode A →
    (X.baseRooms.presentation ν hν).exponent t l = 0 := by
  intro ν hν t l hl
  change mixedSepExponent A c₀ ν (X.baseRooms.size ν) (X.baseRooms.dec ν) t l = 0
  have hcoeff : ∀ j : Fin m, mixedLeadNode A ≤ j → F.coefficient j l = 0 := by
    intro j hij
    exact F.triangular j l ((le_of_lt hl).trans hij)
  have hclock0 : clockCoefficients (A.clockExpression 0) l = 0 :=
    X.clock_lead ⟨0, by decide⟩ l hl
  have hclock1 : clockCoefficients (A.clockExpression 1) l = 0 :=
    X.clock_lead ⟨1, by decide⟩ l hl
  have hdet : mixedDetuningCoeff A c₀ l = 0 := by
    simp [mixedDetuningCoeff, hclock0, hclock1]
  have hmain : F.coefficient (mixedLeadNode A) l = 0 := hcoeff _ le_rfl
  have hdetNode : F.coefficient (mixedDetuningNode A c₀) l = 0 :=
    hcoeff _ X.detuning_lead.le
  unfold mixedSepExponent
  split_ifs with hQ hν0 hQeq hQm hmainSlot hQm2 hdetSlot hdetRatio
  · exact hmain
  · simp [hclock0, hdet, hmain, hdetNode]
  · exact hmain
  · have hidx : mixedLeadNode A ≤ ⟨t.val - (X.baseRooms.size ν + 1), by omega⟩ := by
      apply Fin.le_iff_val_le_val.mpr
      change (mixedLeadNode A).val ≤ t.val - (X.baseRooms.size ν + 1)
      exact Nat.le_of_lt hmainSlot
    have hz := hcoeff ⟨t.val - (X.baseRooms.size ν + 1), by omega⟩ hidx
    simp [hmain, hz]
  · exact hmain
  · exact hdetNode
  · have hidx : mixedDetuningNode A c₀ ≤ ⟨t.val - (X.baseRooms.size ν + 2 + m), by omega⟩ := by
      apply Fin.le_iff_val_le_val.mpr
      change (mixedDetuningNode A c₀).val ≤ t.val - (X.baseRooms.size ν + 2 + m)
      exact Nat.le_of_lt hdetRatio
    have hz := hcoeff ⟨t.val - (X.baseRooms.size ν + 2 + m), by omega⟩
      (X.detuning_lead.le.trans hidx)
    simp [hdetNode, hz]
  · exact hmain
  · exact hmain

end MixedSeparatedChart

end Hilbert16.MixedLayers
