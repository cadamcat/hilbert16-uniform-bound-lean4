import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.ChartBounds
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.VerticalRoom
/-! # Primary coefficients and ordinary offsets of signed real detunings -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The working plan already keeps every original-room ordinary evaluation in the box room. -/
theorem original_room_ordinary_mem_box (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R : PacketRequest m n k b)
    (T : PacketTest F n b (X.plan array R).working)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    T.ordinary.value z ∈ X.boxRoom := by
  exact (fitPlanRoom_inside _ _ (X.isOpen_planRoom array _)
    (X.germ_mem_planRoom array _) ((T.room_ordinary_range hz).2)).1

end Hilbert16.MixedLayers.ChargeLeadTransition
