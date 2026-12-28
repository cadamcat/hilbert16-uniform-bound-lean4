import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryShiftedRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundarySpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
/-! # An invertible mixed clock shear preserving all independent coefficient copies -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

variable (S : MixedSpec) (q ε : ℚ)

def mixedBoundaryArguments (p : MixedFiniteParameters S) : MixedFiniteParameters S :=
  (p.1,(ε : ℝ)*(p.2.1-(q : ℝ)*p.1),p.2.2)

def mixedBoundaryInverseArguments (p : MixedFiniteParameters S) : MixedFiniteParameters S :=
  (p.1,(ε : ℝ)*p.2.1+(q : ℝ)*p.1,p.2.2)

theorem mixedBoundaryArguments_inverse (hε : ε = 1 ∨ ε = -1) (p : MixedFiniteParameters S) :
    mixedBoundaryInverseArguments S q ε (mixedBoundaryArguments S q ε p) = p ∧
      mixedBoundaryArguments S q ε (mixedBoundaryInverseArguments S q ε p) = p := by
  rcases p with ⟨L,W,rest⟩
  rcases hε with rfl | rfl <;> constructor <;>
    dsimp only [mixedBoundaryArguments,mixedBoundaryInverseArguments] <;>
    congr 2 <;> norm_num <;> ring

theorem mixedBoundaryArguments_analytic (p : MixedFiniteParameters S) :
    AnalyticAt ℝ (mixedBoundaryArguments S q ε) p :=
  analyticAt_fst.prod ((analyticAt_const.mul
    ((analyticAt_fst.comp analyticAt_snd).sub (analyticAt_const.mul analyticAt_fst))).prod
      (analyticAt_snd.comp analyticAt_snd))

theorem mixedBoundaryInverseArguments_analytic (p : MixedFiniteParameters S) :
    AnalyticAt ℝ (mixedBoundaryInverseArguments S q ε) p :=
  analyticAt_fst.prod (((analyticAt_const.mul (analyticAt_fst.comp analyticAt_snd)).add
    (analyticAt_const.mul analyticAt_fst)).prod (analyticAt_snd.comp analyticAt_snd))

/-- Every original profile is identical after the invertible clock shear.
No coefficient or amplitude tie is used in this identity.
Source: 08-mixed.tex:18–39; 10-terminal.tex:890–945; 11-counting.tex:838–871. -/
theorem mixedBoundaryProfiles (R : MixedRateList) (hε : ε = 1 ∨ ε = -1)
    (L W t : ℝ) (e : Space R.count) :
    mixedFiniteProfiles (mixedBoundaryRates R q ε) L ((ε : ℝ)*(W-(q : ℝ)*L)) t e =
      mixedFiniteProfiles R L W t e := by
  ext j
  simp only [mixedFiniteProfiles,mixedBoundaryRates_affine R q ε hε L W j]

end Hilbert16.RawPackets
