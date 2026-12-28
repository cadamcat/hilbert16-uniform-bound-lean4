import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Raw chart coverage on smaller rooms -/

noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. A window point of U is a window point of T once T's anchor is no later;
readiness transfers by hpath. The main demand passes to T through the owner regions.
PacketTest.input is unchanged by hpath and hvalue; the raw tags also transfer by hpath.
Source: 03-separation.tex:91–147; 04-calculus.tex:46–77,90–158. -/
/-- Raw coverage is retained on smaller owner regions along the same path and ordinary
function, when the working anchor moves no earlier.
Source: 03-separation.tex:91–147; 04-calculus.tex:46–77,90–158. -/
theorem chartRawCovered_of_rooms_subset
    (P : PacketAtlas (FlagLift F) F n b)
    {R : PacketRequest m n k b} (T U : PacketTest F n b R)
    (hpath : U.path = T.path)
    (hvalue : U.ordinary.value = T.ordinary.value)
    (hown : ∀ sign j r, U.ownerRegion sign j r ⊆ T.ownerRegion sign j r)
    (hanchor : T.workingAnchor ≤ U.workingAnchor)
    (H : RateThreshold m) :
    ChartRawCovered P T H → ChartRawCovered P U H := by
  intro hcov
  have hinput (z : ℂ) : U.input z = T.input z := by
    unfold PacketTest.input
    rw [hvalue, hpath]
  intro sign α z hwin hdem
  have hwinT : T.InWindow H z.re := by
    refine ⟨by linarith [hwin.1], ?_⟩
    have h2 := hwin.2
    rw [hpath] at h2
    exact h2
  obtain ⟨r, htag, hmem⟩ := hcov sign α z hwinT (PacketTest.mainDemandAt_mono hown hdem)
  refine ⟨r, ?_, ?_⟩
  · rw [hpath]; exact htag
  · rw [hinput z]; exact hmem

end Hilbert16.RawPackets
