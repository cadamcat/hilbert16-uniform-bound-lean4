import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberCuts
/-! # The growth of a child on the fringe of its parent

The owning fringe of a band lies at or below the side of the next band: it lies in the next room, its height is at
most the side of its band, which is below the next band's good contour less its collar, which is below the next side
(`PositiveAnalytic.fringe_subset_next_belowSide`). So a child label of a band, which is a label of the next band, is
bounded by the growth of the next band on the admitted fringe of its parent wherever it is demanded there
(`PositiveAnalytic.child_raw_growth_on_fringe`).
Source: `02-flags.tex:581–634`; `04-calculus.tex:288–304`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- **The fringe of a band lies at or below the side of the next band.** -/
theorem fringe_subset_next_belowSide {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    (h : j.val + 1 < m) : (G.room sign j).fringe ⊆ (G.room sign ⟨j.val + 1, h⟩).belowSide := by
  intro z hz
  refine ⟨G.fringe_overlap sign j h hz, ?_⟩
  have hu : G.commonStart < z.re := by
    have h₁ := hz.1.1
    rwa [G.common_start] at h₁
  have hu' : (G.room sign ⟨j.val + 1, h⟩).start < z.re := by
    rw [G.common_start]
    exact hu
  have hnest := G.contours_nested sign j h z.re hu
  have hside := (G.room sign j).side_positive z.re (by rw [G.common_start]; exact hu)
  have hcol := (G.room sign ⟨j.val + 1, h⟩).collar_positive z.re hu'
  have hord := ((G.room sign ⟨j.val + 1, h⟩).ordered z.re hu').2.1
  have hsw := (G.room sign ⟨j.val + 1, h⟩).side_positive z.re hu'
  have hz₂ := hz.2.2
  linarith

variable {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {L : PacketRequest m n k b} {H : RateThreshold m} {K : ℝ}

/-- **The growth of a child on the admitted fringe of its parent.** Where a child label of a band is demanded on the
admitted fringe of the band, it is bounded by the growth of the next band. -/
theorem child_raw_growth_on_fringe (P : PacketLabelGrowthAt A E L H K) (i : ι) (sign : Bool) (j : Fin m)
    (h : j.val + 1 < m) (α : Space j.val) (c : ℝ) {z : ℂ} (hz : z ∈ (A.test i).admittedRegion H sign j .fringe)
    (hd : (A.test i).MainDemandAt L sign (PacketLabel.child j α c) z)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ L.derivatives) :
    logPlusNorm (((E i).raw sign (PacketLabel.child j α c)).jet word z) ≤
      K * ((((A.test i).geometry.determination sign ⟨j.val + 1, h⟩).scale ⟨j.val + 1, h⟩ z).re) +
        K * (A.test i).path.enteringExceptional ⟨j.val + 1, h⟩ :=
  P.raw_growth i sign ⟨j.val + 1, h⟩ (Fin.snoc α c) word hw z
    ⟨⟨fringe_subset_next_belowSide (A.test i).geometry sign j h hz.1, hz.2⟩, hd⟩

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.fringe_subset_next_belowSide
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.child_raw_growth_on_fringe
