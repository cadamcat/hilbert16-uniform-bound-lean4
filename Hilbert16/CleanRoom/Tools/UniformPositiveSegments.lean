import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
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
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.Tools.PhysicalPositiveJets
import Hilbert16.CleanRoom.TrackedRegime
/-! # Uniform positive derivative bounds on tracked ordinary segments -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T Tag : Type} {m k n M K N d : ℕ} {F : FlagSignature m k} {b : Space n}
  {G : FlagSignature M K} {c : Space N}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d+1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core}

/-- The bound on a positive operand and all its finite jets is
chosen before the tracked ordinary segment. The ordinary and free
rooms used in this test are those of its actual restriction. -/
theorem positive_uniform_segment (H : StageHistory source Y B)
    (f : PacketFormula (d+1) N M K) (ok : (H.packet f).isSome)
    (pos : ((H.packet f).get ok).Positive) (order : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℕ → Space (N+K)) (s : ℕ → ℕ),
      Tracks B.point c x s → (∀ᶠ a in atTop, x a ∈ (Y 0).core.realDomain) →
      (∀ᶠ a in atTop, y a ∈ frozenSlice id x a) →
      Tendsto (fun a => y a-x a) atTop (𝓝 0) →
      ∀ᶠ a in atTop, ∀ z ∈ segment ℝ (x a) (y a),
        AnalyticAt ℝ (H.value f) z ∧
        (∀ w : List (Fin (N+K)), w.length ≤ order → |ambientJet w (H.value f) z| ≤ C) ∧
        (∀ q ≤ order, ‖iteratedFDeriv ℝ q (H.value f) z‖ ≤ C) := by
  obtain ⟨r,D,hr,hD,words⟩ := H.words_near f ok pos order 1
  obtain ⟨u,M,hu,hM,jets⟩ := H.jets_near f ok pos order 1
  obtain ⟨v,hv,room⟩ := room_of_restriction (H.packet_result _ (Option.some_get ok).symm).1 B 1
  refine ⟨max D M,hD.trans_le (le_max_left _ _),?_⟩
  intro x y s track inside free near
  filter_upwards [track.segment_near inside free near hr,track.segment_near inside free near hu,
    track.segment_near inside free near hv,track.1.eventually room,
    track.1.eventually words,track.1.eventually jets] with a h₁ h₂ h₃ dom hw hj z hz
  obtain ⟨mem,ord,close⟩ := h₃ z hz
  have adm := dom z mem ord close
  exact ⟨H.analytic_on_room f ok z adm,
    fun w le => (hw z adm (h₁ z hz).2.1 close w le).trans (le_max_left _ _),
    fun q le => (hj z adm (h₂ z hz).2.1 close q le).trans (le_max_right _ _)⟩

#print axioms positive_uniform_segment

end Hilbert16.CleanRoom.StageHistory
