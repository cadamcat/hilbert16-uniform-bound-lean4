import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftVertical
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.PathThreshold
import Hilbert16.OneRateLayers.PathSupply.Pending.SingleTestFamily
/-! # Controlled single tests in a far ordinary strip -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Bounded derivatives in a strip give the room growth and vertical drift
of the same one-member test family. -/
theorem singleFamily_of_derivativeStrip {W : PacketRequest m n k b}
    (t : PacketTest F n b W) (hfree : FollowsFreeRules t.path)
    {D : Bool → Fin m → BandDetermination t.path} {N : ℕ} {width start : ℝ}
    (H : PathEstimates t.path D N width start)
    (M : ℝ) (hM : ∀ j (a : ℕ), a ≤ W.jetOrder → ∀ u : ℝ, (u : ℂ) ∈ t.ordinary.domain →
      ‖realJet a (fun v => (t.ordinary.real_reference v j : ℂ)) u‖ ≤ M)
    (μ : VanishingModulus) (hμ : ∀ j (a : ℕ), 0 < a → a ≤ W.jetOrder → ∀ u : ℝ,
      (u : ℂ) ∈ t.ordinary.domain →
      ‖realJet a (fun v => (t.ordinary.real_reference v j : ℂ)) u‖ ≤ μ.value u)
    (c : Bool → Fin m → Fin m → ControlledBackground W.taylorOrder)
    (hcdom : ∀ sign j l, (t.geometry.room sign j).domain ⊆ (c sign j l).domain)
    (hcval : ∀ sign j l, Set.EqOn (c sign j l).value
      (fun z => (t.geometry.determination sign j).background z l) (t.geometry.room sign j).domain)
    (hcref : ∀ sign j l u, (c sign j l).reference u = (t.path.referenceBackground u l : ℂ))
    (S δ K : ℝ)
    (hderiv : ∀ z : ℂ, S < z.re → |z.im| < δ → ‖deriv t.ordinary.value z‖ ≤ K)
    (hstart : t.ordinary.start ≤ t.geometry.commonStart)
    (hroom : ∀ sign j z, z ∈ (t.geometry.room sign j).domain →
      S < z.re ∧ |z.im| < δ ∧ |z.im| < t.ordinary.halfWidth)
    (ordinaryTaylor : OrdinaryDerivativeTaylor (fun _ : Unit => t.ordinary)
      (fun _ sign j => (t.geometry.room sign j).domain) W.taylorOrder) :
    ∃ Tf : ControlledPacketTests F b W Unit, Tf.test = fun _ => t := by
  obtain ⟨T, h1, h2, h3, h4, hdiv⟩ := exists_pathThreshold H
  refine exists_singleTestFamily t hfree T h1 h2 h3 h4 hdiv M hM μ hμ c hcdom hcval hcref
    (fun z hz hw => t.ordinary.forward_domain z (hstart.trans_lt hz) hw)
    (fun sign j z hz => (hroom sign j z hz).2.2) ?_ ?_ ordinaryTaylor
  · exact OrdinaryRoomGrowth.of_deriv_bound (fun _ : Unit => t) T t.geometry.bufferPower
      (fun _ => le_rfl) K (fun _ sign j z hz _ _ =>
        hderiv z (hroom sign j z hz).1 (hroom sign j z hz).2.1)
  · refine OrdinaryRoomDrift.of_vertical_deriv (fun _ : Unit => t) K
      (fun _ sign j z hz _ _ r hr => ?_)
    have hre : ((z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I).re = z.re := by simp
    have him : ((z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I).im = r * z.im := by simp
    have hle : |r * z.im| ≤ |z.im| := by
      rw [abs_mul, abs_of_nonneg hr.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hr.2
    have ht := hroom sign j z hz
    have hs : t.geometry.commonStart < z.re := by
      simpa only [t.geometry.common_start] using hz.1
    exact ⟨t.ordinary.forward_domain _ (by rw [hre]; exact hstart.trans_lt hs)
      (by rw [him]; exact hle.trans_lt ht.2.2),
      hderiv _ (by rw [hre]; exact ht.1) (by rw [him]; exact hle.trans_lt ht.2.1)⟩

/-- Equal good heights and smaller widths put a new collar in the old
collar after its start. -/
theorem collar_mem_of_good_width {sign : Bool} (new old : BandRoom sign) (z : ℂ)
    (hgood : new.good z.re = old.good z.re)
    (hwidth : new.collarWidth z.re ≤ old.collarWidth z.re)
    (hz : z ∈ new.collar) (hstart : old.start < z.re) : z ∈ old.collar := by
  have hclose : |signedHeight sign z - old.good z.re| < old.collarWidth z.re := by
    rw [← hgood]
    exact hz.2.trans_le hwidth
  have hord := old.ordered z.re hstart
  have hside := old.side_positive z.re hstart
  refine ⟨⟨hstart, ?_, ?_⟩, hclose⟩
  · have h := (abs_lt.mp hclose).1
    linarith [hord.1]
  · have h := (abs_lt.mp hclose).2
    linarith [hord.2.1, hord.2.2]

end Hilbert16.TerminalAtlas.InitialChartData
