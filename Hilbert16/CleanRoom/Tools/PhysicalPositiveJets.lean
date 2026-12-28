import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JetsNear
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.TrackedRegime
/-! # Bounded positive scalar jets at the actual tracked inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T Tag : Type} {m k n M K N d : ℕ} {F : FlagSignature m k} {b : Space n}
  {G : FlagSignature M K} {c : Space N}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d+1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} {x : ℕ → Space (N+K)} {s : ℕ → ℕ}

/-- A positive operand has bounded derivative norms through any
fixed order along an admitted tracking sequence. -/
theorem positive_jets_tracking (H : StageHistory source Y B)
    (f : PacketFormula (d+1) N M K) (ok : (H.packet f).isSome)
    (positive : ((H.packet f).get ok).Positive)
    (track : Tracks B.point c x s) (inside : ∀ᶠ a in atTop, x a ∈ (Y 0).core.realDomain)
    (order : ℕ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ᶠ a in atTop, AnalyticAt ℝ (H.value f) (x a) ∧
      ∀ q ≤ order, ‖iteratedFDeriv ℝ q (H.value f) (x a)‖ ≤ K₀ := by
  obtain ⟨r,D,hr,hD,all⟩ := H.jets_near f ok positive order 1
  obtain ⟨t,ht,dom⟩ := room_of_restriction (H.packet_result _ (Option.some_get ok).symm).1 B 1
  have free : ∀ᶠ i in atTop, x i ∈ frozenSlice (id : Fin K → Fin K) x i :=
    Eventually.of_forall fun i => frozenSlice_anchor _ _ i
  have near : Tendsto (fun i => x i-x i) atTop (𝓝 0) := by simp
  refine ⟨D,hD,?_⟩
  filter_upwards [track.segment_near inside free near hr,track.segment_near inside free near ht,
    track.1.eventually dom,track.1.eventually all] with i h₁ h₂ hi hd
  have mem := left_mem_segment ℝ (x i) (x i)
  obtain ⟨h,ord,close⟩ := h₂ (x i) mem
  have room := hi (x i) h ord close
  exact ⟨H.analytic_on_room f ok _ room,fun q hq => hd _ room (h₁ _ mem).2.1 close q hq⟩

#print axioms positive_jets_tracking

end Hilbert16.CleanRoom.StageHistory
