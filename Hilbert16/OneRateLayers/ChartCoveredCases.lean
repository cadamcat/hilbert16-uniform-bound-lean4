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
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
/-! # Chart representatives at proper and terminal demands -/

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- Split a paid representative request by depth. A child used on the
preceding fringe lies in its own angular room by the overlap condition.
A terminal representative is needed only on the region of its owner.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–133,291–304. -/
theorem ChartCovered.of_requests {J : FlagRawJet A word array E}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {H : RateThreshold m}
    (properCase : ∀ (sign : Bool) (j : Fin m) (α : Space j.val) (z : ℂ),
      R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      z ∈ (T.geometry.room sign j).domain → T.InWindow H z.re →
      T.MainDemandAt R sign ⟨j.castSucc, α⟩ z →
      ∃ r, (J.raw sign ⟨j.castSucc, α⟩).tag r = flagBandLift T.path j ∧
        T.input z ∈ (J.raw sign ⟨j.castSucc, α⟩).domain r)
    (terminal : ∀ u ∈ R.domainUses, u.label.1 = Fin.last m →
      ∀ z, z ∈ (T.geometry.room u.sign u.owner).domain → T.InWindow H z.re →
      u.backgroundNode = none → u.Owned → z ∈ T.ownerRegion u.sign u.owner u.region →
      ∃ r, (J.raw u.sign u.label).tag r = some T.path ∧
        T.input z ∈ (J.raw u.sign u.label).domain r) :
    ChartCovered J T H := by
  intro sign label z hwin hd
  have proper (s : Bool) (α : PacketLabel m) (j : Fin m) (he : j.castSucc = α.1)
      (hz : z ∈ (T.geometry.room s j).domain) (demand : T.MainDemandAt R s α z) :
      ∃ r, (J.raw s α).tag r =
        (if h : α.1.val < m then flagBandLift T.path ⟨α.1.val, h⟩ else some T.path) ∧
        T.input z ∈ (J.raw s α).domain r := by
    rcases α with ⟨d, v⟩
    change j.castSucc = d at he
    subst d
    simpa only [Fin.val_castSucc, dif_pos j.isLt] using
      properCase s j v z demand.requestedMainLabel hz hwin demand
  have demand := hd
  rcases hd with ⟨j, v, rfl, _, hz⟩ | ⟨u, hu, hb, rfl, rfl, ho, hz⟩
  · exact proper sign _ j rfl (T.ownerRegion_subset_domain _ _ _ hz) demand
  have room := T.ownerRegion_subset_domain _ _ _ hz
  by_cases hlast : u.label.1 = Fin.last m
  · have hnot : ¬u.label.1.val < m := by simp [hlast]
    rw [dif_neg hnot]
    exact terminal u hu hlast z room hwin hb ho hz
  rcases ho with ho | ⟨hs, hf⟩ | ho
  · exact proper u.sign _ u.owner (Fin.ext ho) room demand
  · have hlt : u.owner.val + 1 < m := by
      have hne : u.label.1.val ≠ m := fun h => hlast (Fin.ext h)
      have := u.label.1.isLt
      omega
    rw [hf] at hz
    exact proper u.sign _ ⟨u.owner.val + 1, hlt⟩ (Fin.ext hs)
      (T.geometry.fringe_overlap _ _ hlt hz) demand
  · exact (hlast (Fin.ext ho)).elim

end Hilbert16.OneRateLayers
