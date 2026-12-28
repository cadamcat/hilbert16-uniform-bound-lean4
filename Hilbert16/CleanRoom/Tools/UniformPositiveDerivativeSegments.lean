import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.UniformPositiveSegments
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.EliminationCharts.FullReplayJets
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.EliminationCharts.TaylorDerivatives
/-! # Uniform bounds of an independently differentiated operand -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T Tag : Type} {m k n M K N d : ℕ} {F : FlagSignature m k} {b : Space n}
  {G : FlagSignature M K} {c : Space N}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d+1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core}

/-- The bound for an independent word and its subsequent jets
comes from the finitely many longer words of the same operand. -/
theorem positive_uniform_derivative_segment (H : StageHistory source Y B)
    (f : PacketFormula (d+1) N M K) (ok : (H.packet f).isSome)
    (positive : ((H.packet f).get ok).Positive)
    (word : List (Fin (N+K))) (order : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℕ → Space (N+K)) (s : ℕ → ℕ),
      Tracks B.point c x s → (∀ᶠ a in atTop, x a ∈ (Y 0).core.realDomain) →
      (∀ᶠ a in atTop, y a ∈ frozenSlice id x a) →
      Tendsto (fun a => y a-x a) atTop (𝓝 0) →
      ∀ᶠ a in atTop, ∀ z ∈ segment ℝ (x a) (y a),
        AnalyticAt ℝ (ambientJet word (H.value f)) z ∧
        (∀ w : List (Fin (N+K)), w.length ≤ order →
          |ambientJet w (ambientJet word (H.value f)) z| ≤ C) ∧
        (∀ q ≤ order, ‖iteratedFDeriv ℝ q (ambientJet word (H.value f)) z‖ ≤ C) := by
  obtain ⟨D,hD,all⟩ := H.positive_uniform_segment f ok positive (word.length+order)
  let M₀ := max 1 ((N+K : ℕ) : ℝ)
  let C := M₀^order*D
  have hM : 1≤M₀ := le_max_left _ _
  have bound : D≤C := by
    unfold C
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hM) hD.le
  refine ⟨C,hD.trans_le bound,?_⟩
  intro x y s track inside free near
  filter_upwards [all x y s track inside free near] with a ha z hz
  obtain ⟨an,words,_⟩ := ha z hz
  have derivAn := analyticAt_ambientJet an word
  have pay (w : List (Fin (N+K))) (hw : w.length≤order) :
      |ambientJet w (ambientJet word (H.value f)) z|≤D := by
    rw [← ambientJet_append]
    exact words (w++word) (by simp only [List.length_append]; omega)
  refine ⟨derivAn,fun w hw => (pay w hw).trans bound,fun q hq => ?_⟩
  refine (norm_iteratedFDeriv_le_words derivAn q D hD.le
    (fun w hw => pay w (hw ▸ hq))).trans ?_
  unfold C
  apply mul_le_mul_of_nonneg_right _ hD.le
  exact (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
    (pow_le_pow_right₀ hM hq)

/-- The same uniform derivative bound specialized to a tracking sequence. -/
theorem positive_derivative_jets_tracking (H : StageHistory source Y B)
    (f : PacketFormula (d+1) N M K) (ok : (H.packet f).isSome)
    (positive : ((H.packet f).get ok).Positive)
    (word : List (Fin (N+K))) (order : ℕ)
    {x : ℕ → Space (N+K)} {s : ℕ → ℕ} (track : Tracks B.point c x s)
    (inside : ∀ᶠ a in atTop, x a ∈ (Y 0).core.realDomain) :
    ∃ K₀ : ℝ, 0<K₀ ∧ ∀ᶠ a in atTop,
      AnalyticAt ℝ (ambientJet word (H.value f)) (x a) ∧
      ∀ q≤order, ‖iteratedFDeriv ℝ q (ambientJet word (H.value f)) (x a)‖≤K₀ := by
  obtain ⟨D,hD,all⟩ := H.positive_uniform_derivative_segment f ok positive word order
  refine ⟨D,hD,?_⟩
  have free : ∀ᶠ a in atTop, x a ∈ frozenSlice id x a :=
    Eventually.of_forall fun a => frozenSlice_anchor _ _ _
  have near : Tendsto (fun a => x a-x a) atTop (𝓝 0) := by simp
  filter_upwards [all x x s track inside free near] with a ha
  exact ⟨(ha _ (left_mem_segment ℝ _ _)).1,(ha _ (left_mem_segment ℝ _ _)).2.2⟩

#print axioms positive_uniform_derivative_segment
#print axioms positive_derivative_jets_tracking

end Hilbert16.CleanRoom.StageHistory
