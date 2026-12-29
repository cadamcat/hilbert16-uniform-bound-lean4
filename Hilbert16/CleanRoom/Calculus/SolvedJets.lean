import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.CleanRoom.Calculus.HigherJetTargetStrips
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.RepresentedJets
import Hilbert16.CleanRoom.Calculus.TargetTrials
/-! # Vertical jets of the backgrounds of a served chart along smooth curves of inputs

Along a smooth curve of ordinary inputs over a free path, a background of a served chart is read at a point through
one representative at the mark of the path. Its vertical jets up to an order `K` at the point are those of the served
determination along an old trial whose input has the same vertical jets, and these follow the Taylor polynomial of the
real reference background, with one bound for all points. The curve only has to follow the Taylor polynomial of a real
curve along which the real backgrounds of the chart have the reference jets.
Source: `04-calculus.tex:46–77,95–127,663–709,729–786,795–855,940–1004`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology ContDiff

/-- Two holomorphic curves of inputs give a holomorphic curve of the joined inputs. -/
theorem analyticAt_finAppend {p q : ℕ} {f : ℂ → ComplexSpace p} {g : ℂ → ComplexSpace q} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) : AnalyticAt ℂ (fun w => (Fin.append (f w) (g w) : ComplexSpace (p + q))) z := by
  refine analyticAt_pi_iff.mpr fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [Fin.append_left] using analyticAt_pi_iff.mp hf i
  · simpa only [Fin.append_right] using analyticAt_pi_iff.mp hg i

/-- Two smooth curves of inputs give a smooth curve of the joined inputs. -/
theorem contDiffAt_finAppend {p q : ℕ} {f : ℝ → ComplexSpace p} {g : ℝ → ComplexSpace q} {t : ℝ} {r : WithTop ℕ∞}
    (hf : ContDiffAt ℝ r f t) (hg : ContDiffAt ℝ r g t) :
    ContDiffAt ℝ r (fun w => (Fin.append (f w) (g w) : ComplexSpace (p + q))) t := by
  refine contDiffAt_pi.mpr fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [Fin.append_left] using contDiffAt_pi.mp hf i
  · simpa only [Fin.append_right] using contDiffAt_pi.mp hg i

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}

/-- The exponentials of the free logarithms of a path are holomorphic on its domain. -/
theorem analyticAt_freeScales (P : FreePath F) {z : ℂ} (hz : z ∈ P.domain) :
    AnalyticAt ℂ (fun w => fun l => Complex.exp (P.freeLog w l)) z :=
  analyticAt_pi_iff.mpr fun l => (analyticAt_pi_iff.mp (P.freeLog_analytic z hz) l).cexp

/-- The input over a free path along a curve of ordinary inputs. -/
def pathInputAlong (P : FreePath F) (φ : ℂ → ComplexSpace n) (z : ℂ) : ComplexSpace (n + k) :=
  Fin.append (φ z) fun l => Complex.exp (P.freeLog z l)

variable {b : Space n} {C : PacketCore Tag F n b}

end Hilbert16.CleanRoom
