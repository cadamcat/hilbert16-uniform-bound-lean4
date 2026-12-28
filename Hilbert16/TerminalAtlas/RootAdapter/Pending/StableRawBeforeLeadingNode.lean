import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LeadTransitionValue
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableRawIndependent
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableSourcesAssembly
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixRaw
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixSmooth
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawLabels
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SupportTreeUnusedPrefix
/-! # The raw functions up to the leading stable band

All formal exponents and all presentation exponents vanish before
the leading node. The zero prefix is present because the presentation
monoid contains zero. Its raw function is the central passage, and
every other prefix in these bands has the zero raw function.
Source: `07-regular.tex:433–459`, `03-separation.tex:62–76`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open private stableCore_raw_eq from Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableSourcesAssembly
open private stable_support_zero_before from Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LeadTransitionValue
open private supportTree_prefix_present from Hilbert16.TerminalAtlas.RootAdapter.Pending.SupportTreeUnusedPrefix

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {K : ScalarKernel a} {S : StableSpec}
  {N : StableFormalNormalization S} {B : StableLibrarySize N} {Φ : StableComplexPassage B}
  {C : StableCertificate K S}

open Classical in
/-- Before any leading-node extraction, the raw function depends only on
whether the prescribed prefix is zero. -/
theorem stableCore_raw_before_leading (X : StableChargeDescription Φ) (fit : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (sign : Bool) (α : PacketLabel m) (early : α.1.val ≤ (stableLeadNode A).val) :
    (stableCore X C fit A word).raw sign α =
      if α.2 = 0 then stableCentral Φ (stableChartData A) word else zeroLifted (FlagLift F) (n + k) := by
  by_cases root : α.1 = 0
  · have zero : α.2 = 0 := by
      have depth : α.1.val = 0 := congrArg Fin.val root
      funext i
      exact Fin.elim0 (depth ▸ i)
    rw [stableCore_raw_eq, stableRaw, ite_eq_left root, ite_eq_left zero]
  have positive : 0 < α.1.val := Nat.pos_of_ne_zero fun h => root (Fin.ext h)
  have notTerminal : α.1 ≠ Fin.last m := by
    intro terminal
    have depth := congrArg Fin.val terminal
    simp only [Fin.val_last] at depth
    have leadBound := (stableLeadNode A).isLt
    omega
  have present : (¬ labelAbsent (stableTree X C A word) sign α) ↔ α.2 = 0 := by
    unfold stableTree
    rw [supportTree_prefix_present _ _ _ sign α positive]
    constructor
    · rintro ⟨ν, active, same⟩
      funext l
      have before : l.val < (stableLeadNode A).val := l.isLt.trans_le early
      let i : Fin m := ⟨l.val, before.trans (stableLeadNode A).isLt⟩
      exact (same l).symm.trans (stable_support_zero_before X A word sign ν active i before)
    · intro zero
      have zeroMonoid : exponentOfCoordinates m (0 : Space m) ∈ stableExponentMonoid A := by
        rw [exponentOfCoordinates_zero]
        exact AddSubmonoid.zero_mem _
      exact ⟨0, Or.inr zeroMonoid, fun _ => by simp only [zero, Pi.zero_apply]⟩
  rw [stableCore_raw_eq]
  unfold stableRaw stablePrefixRaw
  rw [ite_eq_right root]
  by_cases zero : α.2 = 0
  · rw [ite_eq_right (present.mpr zero), dite_eq_right notTerminal, dite_eq_left early, ite_eq_left zero]
  · have absent : labelAbsent (stableTree X C A word) sign α := by
      by_contra active
      exact zero (present.mp active)
    rw [ite_eq_left absent, ite_eq_right zero]

#print axioms stableCore_raw_before_leading

end Hilbert16.OneRateLayers
