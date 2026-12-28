import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
/-!
# Evaluations of a chart core carry the chart backgrounds
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- The ordinary part of a packet input is the ordinary test value. -/
private theorem complexOrdinaryPart_packetInput_value {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} (T : PacketTest F n b R) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext j
  simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]

/- Proof sketch. `Ev.background_identity sign j l z hz` gives `(Ev.background sign j l).jet [] z = (T.geometry.determination sign j).background z l`. By `(Ev.background sign j l).locally_represented z hz` there is a representative `r` with `(Ev.background sign j l).jet [] z = complexIndependentJet [] ((J.toCore hm).background sign j l).value r) (T.input z)` (take `w = z`), and `complexIndependentJet [] f = f`. The core background is `(flagBackgroundAtlas E l).raw sign ⟨j.castSucc, 0⟩` (`FlagRawJet.toCore`, definitional), whose value is `E.background (complexOrdinaryPart x) l` (`FlagRawJet.flagBackgroundRaw_zero`, after unfolding `flagBackgroundAtlas` raw to `flagBackgroundRaw`). Finally `complexOrdinaryPart (T.input z) = T.ordinary.value z` (`PacketTest.input`, `Fin.append_left`; see `LayerDispersal.lean:383`). -/
/-- An evaluation of a chart core along a test forces the band determinations of the test to carry the chart backgrounds at its ordinary values on every room. -/
theorem chartBackground_of_evaluation (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (Ev : PacketEvaluation (J.toCore hm) T) :
    ∀ sign j z, z ∈ (T.geometry.room sign j).domain → ∀ l,
      (T.geometry.determination sign j).background z l = E.background (T.ordinary.value z) l := by
  intro sign j z hz l
  obtain ⟨_, r, _, hzW, _, hrep⟩ := (Ev.background sign j l).locally_represented z hz
  have hjet := (hrep z ⟨hzW, hz⟩).2 []
  have hvalue : ((J.toCore hm).background sign j l).value r (T.input z) =
      E.background (complexOrdinaryPart (T.input z)) l :=
    FlagRawJet.flagBackgroundRaw_zero l j.castSucc r (T.input z)
  calc
    (T.geometry.determination sign j).background z l = (Ev.background sign j l).jet [] z :=
      (Ev.background_identity sign j l z hz).symm
    _ = ((J.toCore hm).background sign j l).value r (T.input z) := by
      simpa only [complexIndependentJet] using hjet
    _ = E.background (complexOrdinaryPart (T.input z)) l := hvalue
    _ = E.background (T.ordinary.value z) l := by
      rw [complexOrdinaryPart_packetInput_value]

end Hilbert16.OneRateLayers
