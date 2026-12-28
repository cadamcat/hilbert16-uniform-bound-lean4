import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.Pending.LayerClockPrimary
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableClockPrimary
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedPrimaryLeadingNode
/-! # The retained leading nodes of one-rate presentations

The leading node and leading coefficient of each presentation are those
of its actual primary clock row.
Source: `04-calculus.tex:1107–1124`, `07-regular.tex:433–459`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k M N L a : ℕ} {F : FlagSignature m k} {F' : FlagSignature M L}
  {b : Space n} {b' : Space N} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' N b'}
  {K : ScalarKernel a}

/-- The selected layer leading node and coefficient are retained. -/
theorem layerLeading_retest {S : LayerSpec} {C : LayerCertificate K S}
    {A : PrimitiveFlagMap (.layer S C) D} {A' : PrimitiveFlagMap (.layer S C) D'}
    (R : PrimitiveRetest A A') : layerLeadNode A' = R.oldNode (layerLeadNode A) ∧
      layerLeadCoeff A' = layerLeadCoeff A :=
  retest_primary_leading R 0 (layer_clock_primary A).choose_spec (layer_clock_primary A').choose_spec

/-- The selected stable leading node and coefficient are retained. -/
theorem stableLeading_retest {S : StableSpec} {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {A' : PrimitiveFlagMap (.stable S C) D'}
    (R : PrimitiveRetest A A') : stableLeadNode A' = R.oldNode (stableLeadNode A) ∧
      stableLeadCoeff A' = stableLeadCoeff A :=
  retest_primary_leading R 0 (stable_clock_primary A).choose_spec (stable_clock_primary A').choose_spec

#print axioms layerLeading_retest
#print axioms stableLeading_retest

end Hilbert16.OneRateLayers
