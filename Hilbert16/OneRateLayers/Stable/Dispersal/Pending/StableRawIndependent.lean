import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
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
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.LayerRawIndependent
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawLabels
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
/-!
# Independence of discarded free inputs for stable raw functions

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {a : ℕ} {K : ScalarKernel a} {C : StableCertificate K S}
  {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}

/- Proof sketch. Unfold `stableRaw` and split the `if`s. Root (`α.1 = 0`): depth `0 ≤ node j` holds for every free coordinate, so with equal ordinary coordinates `x = y` (`funext` with `Fin.addCases`) and the values agree. Absent label: `zeroLifted` is constant. Terminal label: `ordinaryCoefficientLift` depends only on `complexOrdinaryPart`, equal by the ordinary hypothesis (`funext`). Otherwise `hprefix sign α`. -/
/-- Stable raw functions do not depend on free inputs before their band, given that the dispersal's prefix functions do not. -/
theorem stableRaw_independent (Φ : StableComplexPassage B) (Y : StableChartData A E)
    (word : List (Fin a)) (T : PacketTree m n b)
    (prefixRaw : Bool → PacketLabel m → LiftedFunction (FlagLift F) (n + k))
    (hprefix : ∀ sign α, (prefixRaw sign α).IndependentBefore (fun l => (F.freeNode l).val) α.1.val)
    (sign : Bool) (α : PacketLabel m) :
    (stableRaw Φ Y word T prefixRaw sign α).IndependentBefore (fun l => (F.freeNode l).val) α.1.val := by
  classical
  by_cases hroot : α.1 = 0
  · simp only [stableRaw, if_pos hroot]
    intro r x y hx hy hord hfree
    have hdepth : α.1.val = 0 := congrArg Fin.val hroot
    have hxy : x = y := by
      funext i
      refine Fin.addCases (fun j => hord j) (fun j => ?_) i
      exact hfree j (by rw [hdepth]; exact Nat.zero_le _)
    rw [hxy]
  · by_cases habsent : labelAbsent T sign α
    · simp only [stableRaw, if_neg hroot, if_pos habsent]
      intro r x y hx hy hord hfree
      rfl
    · by_cases hterminal : α.1 = Fin.last m
      · simp only [stableRaw, if_neg hroot, if_neg habsent, dif_pos hterminal]
        intro r x y hx hy hord hfree
        simp only [ordinaryCoefficientLift, ExactZeroCharts.holomorphicLiftedFunction]
        have hordinary : complexOrdinaryPart x = complexOrdinaryPart y := by
          funext j
          exact hord j
        rw [hordinary]
      · simpa only [stableRaw, if_neg hroot, if_neg habsent, dif_neg hterminal] using
          (hprefix sign α)

end Hilbert16.OneRateLayers
