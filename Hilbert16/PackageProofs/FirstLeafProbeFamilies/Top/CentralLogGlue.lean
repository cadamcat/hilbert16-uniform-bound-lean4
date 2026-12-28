import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CentralAnalytic
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstProxyGeometry
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.RootLogarithms
/-!
# One holomorphic logarithm across the root rooms

The original central logarithms agree on overlaps. Their literal gluing
therefore preserves each local determination and is holomorphic on the
whole union, which contains the first inner proxy domain.
Source: 03-separation.tex:270–277,321–331,415–421.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The actual central logarithms glued across their two open root rooms. -/
def probeCentralLogarithm (E : PacketEvaluation C T) (l : Fin m) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ (T.geometry.room true C.firstBand).domain then
    (T.geometry.determination true C.firstBand).logarithm l z else
    (T.geometry.determination false C.firstBand).logarithm l z

/-- On each original root room the glued logarithm is exactly its original
lateral determination. -/
theorem probeCentralLogarithm_eq (E : PacketEvaluation C T) (l : Fin m)
    (sign : Bool) {z : ℂ} (hz : z ∈ (T.geometry.room sign C.firstBand).domain) :
    probeCentralLogarithm E l z = (T.geometry.determination sign C.firstBand).logarithm l z := by
  classical
  cases sign with
  | true => simp only [probeCentralLogarithm, if_pos hz]
  | false =>
    by_cases ht : z ∈ (T.geometry.room true C.firstBand).domain
    · simpa only [probeCentralLogarithm, if_pos ht] using
        Hilbert16.Separation.root_logarithms_eq E ht hz l
    · simp only [probeCentralLogarithm, if_neg ht]

/-- The literal glued function agrees locally with every root determination
on that determination's actual room. -/
theorem probeCentralLogarithm_eventuallyEq (E : PacketEvaluation C T) (l : Fin m)
    (sign : Bool) {z : ℂ} (hz : z ∈ (T.geometry.room sign C.firstBand).domain) :
    probeCentralLogarithm E l =ᶠ[𝓝 z] (T.geometry.determination sign C.firstBand).logarithm l := by
  filter_upwards [(Hilbert16.Separation.bandRoom_domain_isOpen
    (T.geometry.room sign C.firstBand)).mem_nhds hz] with w hw
  exact probeCentralLogarithm_eq E l sign hw

/-- Every glued central logarithm is holomorphic on the original root
proxy domain; no shrinking of either lateral root room is needed. -/
theorem probeCentralLogarithm_analyticAt (E : PacketEvaluation C T) (l : Fin m)
    {z : ℂ} (hz : z ∈ innerProxyDomain T.geometry C.firstBand) :
    AnalyticAt ℂ (probeCentralLogarithm E l) z := by
  rcases probe_root_proxy_cover T.geometry C.firstBand C.firstBand_zero hz with ht | hf
  · exact (probe_central_logarithm_analyticAt E true z ht l).congr
      (probeCentralLogarithm_eventuallyEq E l true ht).symm
  · exact (probe_central_logarithm_analyticAt E false z hf l).congr
      (probeCentralLogarithm_eventuallyEq E l false hf).symm

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
