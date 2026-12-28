import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.SourceChildEvaluations
/-! # Transport of actual sources and safe columns to stronger bounds -/

noncomputable section

namespace Hilbert16.InversePackets.BackgroundTailData

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTest F n b R} {E : PacketEvaluation C T}

/-- Strengthening numerical comparisons retains each actual supported source. -/
def source_threshold {sign : Bool} {j : Fin m} {G H : RateThreshold m}
    (S : PacketSource E sign j G) (hready : ∀ u, H.Ready T.path u → G.Ready T.path u) :
    PacketSource E sign j H where
  mechanism := S.mechanism
  value := S.value
  support := S.support
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := fun z hz hr => S.cost_comparison z hz (hready z.re hr)
  cost_positive := fun z hz hr => S.cost_positive z hz (hready z.re hr)
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := fun z hz hr => S.estimate z hz (hready z.re hr)

/-- The whole source decomposition retains its list, costs and precision. -/
def sources_threshold {start : Fin (m + 1)} {V : LaterTailAtlas Tag F n b start}
    {L : LaterTailEvaluation V E} {sign : Bool} {j : Fin m} {α : Space j.val}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {G H : RateThreshold m} (S : LaterTailSources L sign j α word direction G)
    (hready : ∀ u, H.Ready T.path u → G.Ready T.path u) :
    LaterTailSources L sign j α word direction H where
  count := S.count
  source := fun s => source_threshold (S.source s) hready
  domain := fun z hz => S.domain ⟨⟨hz.1.1, hz.1.2.1, hready z.re hz.1.2.2⟩, hz.2⟩
  exact_sum := fun z hz => S.exact_sum z ⟨⟨hz.1.1, hz.1.2.1, hready z.re hz.1.2.2⟩, hz.2⟩

/-- Increasing a prefactor increases the scale bound on the room. -/
theorem room_scale_mono {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) {K D : ℝ} (hD : 0 ≤ D) :
    K * ((T.geometry.determination sign j).scale j z).re ≤
      (K + D) * ((T.geometry.determination sign j).scale j z).re :=
  mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD)
    (T.geometry.scale_re_positive le_rfl hz).le

/-- A safe column remains the same column when comparisons and prefactors
are strengthened, including both original entering-collar conditions. -/
theorem safe_column_enlarge {G H : RateThreshold m} {K D u : ℝ}
    (S : SafeColumn E G K u) (hD : 0 ≤ D)
    (hready : ∀ v, H.Ready T.path v → G.Ready T.path v) :
    SafeColumn E H (K + D) u where
  growth := by
    intro sign j α word hw z hz hzu hr hd
    exact (S.growth sign j α word hw z hz hzu ⟨hr.1, hready z.re hr.2⟩ hd).trans
      (room_scale_mono (BandRoom.belowSide_subset_domain _ hz) hD)
  entering := by
    intro sign j hj α henter word hw z hcollar hz hr hd hwindow
    exact (S.entering sign j hj α henter word hw z hcollar hz
      ⟨hr.1, hready z.re hr.2⟩ hd hwindow).trans (room_scale_mono hz hD)
  background_growth := by
    intro sign j α l hα word hw z hz hzu hr hd
    exact (S.background_growth sign j α l hα word hw z hz hzu
      ⟨hr.1, hready z.re hr.2⟩ hd).trans
        (room_scale_mono (BandRoom.belowSide_subset_domain _ hz) hD)
  background_entering := by
    intro sign j hj α l hα henter word hw z hcollar hz hr hd hwindow
    exact (S.background_entering sign j hj α l hα henter word hw z hcollar hz
      ⟨hr.1, hready z.re hr.2⟩ hd hwindow).trans (room_scale_mono hz hD)

end Hilbert16.InversePackets.BackgroundTailData
