import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.AlignedRealizationReplay
import Hilbert16.CleanRoom.Tools.LaterStoredWidth
import Hilbert16.CleanRoom.Tools.ReplayedThicknessRoom
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.ZeroSectionAdmitted
/-! # The logarithmic comparison of a width read on a later chart

A width of a later chart which is exactly an earlier width at the readings
keeps the logarithmic comparison of the earlier width with a floor, read along
the clock of the later anchors, once the later anchors are read as anchors of
the earlier chart. This is the comparison of the width with which a member of a
composed family calls the smaller family: the replay of an aligned block keeps
the realization's anchors at its readings. Source: `05-elimination.tex:598–605,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A width which is an earlier width at the readings keeps its comparison
with a floor along the clock of anchors which read as earlier anchors. -/
theorem StageWidth.comparable_at_later {J₁ K : Endpoint source} (g : J₁.Earlier K) {w : StageWidth J₁}
    {u : StageWidth K} (eq : EqOn (u.current K) (w.current J₁ ∘ J₁.inputAt K g) K.field.core.realDomain)
    {t : ℕ → ℕ} (ht : StrictMono t)
    (anchors : ∀ᶠ a in atTop, J₁.inputAt K g (K.anchors.point a) = J₁.anchors.point (t a))
    {σ : ℕ → ℝ} (comp : ComparableLogs (w.current J₁ ∘ J₁.anchors.point) σ) :
    ComparableLogs (u.current K ∘ K.anchors.point) (σ ∘ t) := by
  refine (comp.comp_tendsto ht.tendsto_atTop).congr_left (anchors.mono fun a ha => ?_)
  change u.current K (K.anchors.point a) = w.current J₁ (J₁.anchors.point (t a))
  rw [eq (K.anchors.admissible a), Function.comp_apply, ha]

#print axioms StageWidth.comparable_at_later

end Hilbert16.CleanRoom
