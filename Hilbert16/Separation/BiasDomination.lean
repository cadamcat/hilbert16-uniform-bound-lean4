import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.CompatibleRates
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.RootNarrowing
/-!
Domination of the inward bias over the geometry error and the correction
errors of the retained scales, by a fixed numerical factor. At a zero of the
biased barrier it keeps a disk of controlled radius below the old side, on
which interior Cauchy estimates compare the holomorphic corrected scales with
the determination scales.
Source: 03-separation.tex:321–433; 02-flags.tex:389–406.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Numerical domination of the inward bias over the correction and geometry
errors; it depends only on the side-weight bound and the depth. -/
noncomputable def nonfinalBiasDomination (Q : CoupledQuantitativeControl G) : ℝ :=
  2 ^ 16 * (|Q.sideWeight| + 1) * (m + 1)

/-- On every late ready cut the inward bias dominates the member geometry
error and the correction errors of the retained scales by the fixed factor. -/
def BiasDominates (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G)
    (cutFloor : ℝ) (bias : ℂ → ℂ) : Prop :=
  ∀ i (ub : ℝ), cutFloor ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
    (∀ u, ub ≤ u → base.threshold.Ready (A.test i).path u) →
    ∀ z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
        {w : ℂ | ub < w.re},
      nonfinalBiasDomination Q * ((A.test i).geometry.error.value z.re +
        ∑ r ∈ Finset.univ.filter (p ≤ ·),
          ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖) ≤
        (bias z).re

/-- Domination persists under a stronger threshold and a later floor. -/
theorem BiasDominates.mono {Q : CoupledQuantitativeControl G}
    {base far : CoupledFarThreshold G} {cutFloor cutFloor' : ℝ} {bias : ℂ → ℂ}
    (h : BiasDominates Q base cutFloor bias)
    (hfar : ∀ i u, far.threshold.Ready (A.test i).path u →
      base.threshold.Ready (A.test i).path u)
    (hfloor : cutFloor ≤ cutFloor') : BiasDominates Q far cutFloor' bias :=
  fun i ub hub hanchor hready => h i ub (hfloor.trans hub) hanchor fun u hu => hfar i u (hready u hu)

end Hilbert16.Separation
