import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.SeparatedFlagFactsMixedSepExponentPositive
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The detuning vanishes at the leading node of the first clock: the leading node of the detuning
lies strictly later. -/
private lemma mixedDetuningCoeff_leadNode_eq_zero (A : PrimitiveFlagMap (.mixed S C) D) {c₀ : ℝ}
    (hlead : mixedLeadNode A < mixedDetuningNode A c₀) :
    mixedDetuningCoeff A c₀ (mixedLeadNode A) = 0 := by
  by_contra hne
  have hmem : mixedLeadNode A ∈
      Finset.univ.filter (fun j : Fin m => mixedDetuningCoeff A c₀ j ≠ 0) := by
    simp [hne]
  have hmin : leadIndex (mixedDetuningCoeff A c₀) ≤
      ((mixedLeadNode A : Fin m) : WithTop (Fin m)) := by
    unfold leadIndex
    exact Finset.min_le hmem
  cases hidx : leadIndex (mixedDetuningCoeff A c₀) with
  | top =>
    rw [hidx] at hmin
    simp at hmin
  | coe j =>
    rw [hidx] at hmin
    have hji : j ≤ mixedLeadNode A := WithTop.coe_le_coe.mp hmin
    have hnode : mixedDetuningNode A c₀ = j := by
      unfold mixedDetuningNode
      rw [hidx]
      rfl
    rw [hnode] at hlead
    exact absurd hlead (not_lt.mpr hji)

namespace MixedSeparatedChart

variable (X : MixedSeparatedChart G c₀ word A)

/- Proof sketch. A clock slot of `ν > 0` (its room data list at least one slot for each charge of the recipe; if `size ν = 0`
use any clock slot of the recipe's free or cluster terms — state `size ν ≥ 1` in the room data if needed) has exponent with node-`i`
entry `ν c_i = ν A_L` (`c_H`, `F_i`, `F_{i'}` vanish at `i`). -/
theorem charge_slot : ∀ ν ∈ mixedMainChargeSet S c₀, ∀ hν : 0 < ν,
    ∃ t, (X.baseRooms.presentation ν hν.le).exponent t (mixedLeadNode A) = ν * mixedLeadCoeff A := by
  intro ν _ hν
  have hQ : 0 < X.baseRooms.size ν := X.baseRooms.size_pos ν hν
  let t : Fin (X.baseRooms.size ν + 2 * m + 2) := ⟨0, by omega⟩
  refine ⟨t, ?_⟩
  have hνne : ν ≠ 0 := ne_of_gt hν
  have hQlt : t.val < X.baseRooms.size ν := hQ
  have hclock : clockCoefficients (A.clockExpression 0) (mixedLeadNode A) = mixedLeadCoeff A := by
    have h := (mixed_first_clock_primary A).choose_spec
    conv_lhs => rw [h]
    rfl
  have hdet : mixedDetuningCoeff A c₀ (mixedLeadNode A) = 0 :=
    mixedDetuningCoeff_leadNode_eq_zero A X.detuning_lead
  have hmain : F.coefficient (mixedLeadNode A) (mixedLeadNode A) = 0 :=
    F.triangular _ _ le_rfl
  have hdetNode : F.coefficient (mixedDetuningNode A c₀) (mixedLeadNode A) = 0 :=
    F.triangular _ _ X.detuning_lead.le
  change mixedSepExponent A c₀ ν (X.baseRooms.size ν) (X.baseRooms.dec ν) t (mixedLeadNode A) =
    ν * mixedLeadCoeff A
  rw [mixedSepExponent]
  rw [dite_eq_left hQlt, ite_eq_right hνne]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hclock, hdet, hmain, hdetNode,
    mul_zero, sub_zero, add_zero]

end MixedSeparatedChart

end Hilbert16.MixedLayers
