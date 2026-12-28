import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.Pending.LayerClockPrimary
import Hilbert16.OneRateLayers.Pending.RetestPrimaryClock
import Hilbert16.OneRateLayers.Pending.RetestScaleRow
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableClockPrimary
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.Retest.FlagInsertion
/-! # Unused argument coordinates of one-rate retests

A primary clock uses only retained dependent rows. The clock row and
all those dependent rows vanish at inserted coordinates. These are
exactly the rows used to form the layer and stable small arguments.
Source: `04-calculus.tex:1107–1137`, `07-regular.tex:433–459,652–657`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k M N L a : ℕ} {F : FlagSignature m k} {F' : FlagSignature M L}
  {b : Space n} {b' : Space N} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' N b'}
  {K : ScalarKernel a}

private theorem retest_primary_unused_rows {model : PrimitiveCertificate K}
    {A : PrimitiveFlagMap model D} {A' : PrimitiveFlagMap model D'} (R : PrimitiveRetest A A')
    (c : Fin 2) {r : Fin A.primaryCount} {r' : Fin A'.primaryCount}
    (old : A.clockExpression c = .primary r) (new : A'.clockExpression c = .primary r')
    (j : Fin M) (outside : j ∉ range R.oldNode) :
    (A'.primary r').coefficient j = 0 ∧
      ∀ l, (A'.primary r').coefficient l ≠ 0 → F'.coefficient l j = 0 := by
  have clock := (retest_primary_clock R c old new).1
  have fresh (l : Fin M) (inserted : l ∉ range R.oldNode) : (A'.primary r').coefficient l = 0 :=
    (congrFun clock l).trans (R.exponent_zero_elsewhere (A.primary r).coefficient l inserted)
  refine ⟨fresh j outside, ?_⟩
  intro l active
  have kept : l ∈ range R.oldNode := by
    by_contra absent
    exact active (fresh l absent)
  obtain ⟨i, rfl⟩ := kept
  have retained : (A'.primary r').coefficient (R.oldNode i) = (A.primary r).coefficient i :=
    (congrFun clock _).trans (R.exponent_coordinates _ i)
  have oldDep := (A.primary r).primary_logs i (fun zero => active (retained.trans zero))
  have newDep := (A'.primary r').primary_logs _ active
  exact (congrFun (retest_scale_row R.toRetestCoordinates i oldDep newDep).1 j).trans
    (R.exponent_zero_elsewhere (F.coefficient i) j outside)

/-- Every literal layer small-argument exponent vanishes at an inserted node. -/
theorem layerExponent_retest_unused {S : LayerSpec} {C : LayerCertificate K S}
    {A : PrimitiveFlagMap (.layer S C) D} {A' : PrimitiveFlagMap (.layer S C) D'}
    (R : PrimitiveRetest A A') (j : Fin M) (outside : j ∉ range R.oldNode)
    (t : Fin (M + 3)) : layerExponent A' t j = 0 := by
  classical
  obtain ⟨clock, rows⟩ := retest_primary_unused_rows R 0
    (layer_clock_primary A).choose_spec (layer_clock_primary A').choose_spec j outside
  change (layerPrimary A').coefficient j = 0 at clock
  change ∀ l, (layerPrimary A').coefficient l ≠ 0 → F'.coefficient l j = 0 at rows
  have lead := rows (layerLeadNode A') (layerLeadCoeff_pos A').ne'
  unfold layerExponent
  split_ifs with h₀ h₁ h₂ index used <;> simp_all [LayerRatioUsed]

/-- Every literal stable small-argument exponent vanishes at an inserted node. -/
theorem stableExponent_retest_unused {S : StableSpec} {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {A' : PrimitiveFlagMap (.stable S C) D'}
    (R : PrimitiveRetest A A') (j : Fin M) (outside : j ∉ range R.oldNode)
    (t : Fin (M + 3)) : stableExponent A' t j = 0 := by
  classical
  obtain ⟨clock, rows⟩ := retest_primary_unused_rows R 0
    (stable_clock_primary A).choose_spec (stable_clock_primary A').choose_spec j outside
  change (stablePrimary A').coefficient j = 0 at clock
  change ∀ l, (stablePrimary A').coefficient l ≠ 0 → F'.coefficient l j = 0 at rows
  have lead := rows (stableLeadNode A') (stableLeadCoeff_pos A').ne'
  unfold stableExponent
  split_ifs with h₀ h₁ h₂ index used <;> simp_all [StableRatioUsed]

#print axioms layerExponent_retest_unused
#print axioms stableExponent_retest_unused

end Hilbert16.OneRateLayers
