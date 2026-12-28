import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledLocalJets
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeGlue
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeSeams
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.Pending.StateGlueLocal
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
/-! # Proximity of the glued function to the selected piece

A point below the good contour is either on the incoming collar,
on the outgoing collar where the cutoff is still zero, or in the
closed interior. On the common real line the two glued functions
agree as germs of the central jet.
Source: `03-separation.tex:115–147,270–294,1197–1209`,
`04-calculus.tex:95–109,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTest F n b R} {s : Bool} {j p : Fin m}
  {H : RateThreshold m} {z : ℂ} {η : ℝ}

theorem pointOnCollar {G : AngularGeometry T.path} (past : G.commonStart < z.re)
    (low : (G.room s j).good z.re - (G.room s j).collarWidth z.re < signedHeight s z)
    (high : signedHeight s z < (G.room s j).good z.re + (G.room s j).collarWidth z.re) :
    z ∈ (G.room s j).collar := by
  have started : (G.room s j).start < z.re := by rwa [G.common_start]
  obtain ⟨left, mid, right⟩ := (G.room s j).ordered z.re started
  have width := (G.room s j).side_positive z.re started
  exact ⟨⟨started, left.trans low, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

set_option maxHeartbeats 1300000 in
theorem glueProximity (σ : StateSeams T H p) (f : Fin m → ℂ → ℂ)
    (hj : j ≤ p) (hit : z ∈ (T.geometry.room s j).domain)
    (top : j < p → signedHeight s z ≤ (T.geometry.room s j).good z.re)
    (nonneg : 0 ≤ η)
    (gap : ∀ l : Fin m, ∀ h : l.val + 1 = j.val, z ∈ (T.geometry.room s l).collar →
      ‖f l z - f j z‖ ≤ η) :
    ‖σ.glue s f z - f j z‖ ≤ η := by
  have past := T.geometry.commonStart_lt_of_mem_room hit
  by_cases entering : ∃ l : Fin m, l.val + 1 = j.val ∧ z ∈ (T.geometry.room s l).collar
  · obtain ⟨l, eq, collar⟩ := entering
    have earlier : l < p := by omega
    let χ := (σ.rule s l earlier).value z
    have same : σ.glue s f z - f j z = (1 - χ) * (f l z - f j z) := by
      have value := ((σ.glue_local s f).2.1 l earlier z collar).eq_of_nhds
      rw [show (⟨l.val + 1, by omega⟩ : Fin m) = j from Fin.ext eq] at value
      rw [value]
      unfold χ
      ring
    rw [same, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (seamNorms σ earlier collar).1).trans (gap l eq collar)
  have lower (h : 0 < j.val) :
      (T.geometry.room s ⟨j.val - 1, by omega⟩).good z.re +
        (T.geometry.room s ⟨j.val - 1, by omega⟩).collarWidth z.re ≤ signedHeight s z := by
    by_contra! high
    apply entering
    refine ⟨⟨j.val - 1, by omega⟩, by simp only; omega, pointOnCollar (T := T) past ?_ high⟩
    rw [← T.geometry.entering_boundary s j h z.re past]
    exact hit.2.1
  suffices same : σ.glue s f z = f j z by simpa only [same, sub_self, norm_zero] using nonneg
  by_cases edge : j < p ∧ (T.geometry.room s j).good z.re - (T.geometry.room s j).collarWidth z.re <
      signedHeight s z
  · obtain ⟨lt, low⟩ := edge
    have collar := pointOnCollar (T := T) past low
      ((top lt).trans_lt (lt_add_of_pos_right _ ((T.geometry.room s j).collar_positive _ hit.1)))
    rw [((σ.glue_local s f).2.1 j lt z collar).eq_of_nhds, σ.left s j lt z collar (top lt)]
    simp
  exact ((σ.glue_local s f).1 j hj z ⟨hit, lower, fun lt => le_of_not_gt fun h => edge ⟨lt, h⟩⟩).eq_of_nhds

theorem realRootPiece (σ : StateSeams T H p) (f : Fin m → ℂ → ℂ)
    (s : Bool) (first : j.val = 0) (past : T.geometry.commonStart < z.re) (axis : z.im = 0) :
    σ.glue s f =ᶠ[𝓝 z] f j := by
  have start : (T.geometry.room s j).start < z.re := by rwa [T.geometry.common_start]
  have eq : (z.re : ℂ) = z := Complex.ext rfl (by simp [axis])
  have room := T.geometry.root_ray j first s z.re start
  rw [eq] at room
  have low := ((T.geometry.room s j).collar_small _ start)
  refine (σ.glue_local s f).1 j (Fin.le_def.mpr (by omega)) z ⟨room, fun h => by omega, fun _ => ?_⟩
  simp only [signedHeight, axis, mul_zero]
  linarith [low.1, low.2]

theorem JetWeight.gluedAxis (W : JetWeight F p) (σ : StateSeams T H p) (E : PacketEvaluation C T)
    (past : T.geometry.commonStart < z.re) (axis : z.im = 0)
    (read : ∀ s, z ∈ E.domain s ⟨C.firstBand.castSucc, 0⟩)
    (w : List (ComplexDerivativeSlot (n + k))) :
    σ.glue true (fun j => W.error E true j w) =ᶠ[𝓝 z] σ.glue false (fun j => W.error E false j w) := by
  refine (realRootPiece σ _ true C.firstBand_zero past axis).trans
    (Filter.EventuallyEq.trans ?_ (realRootPiece σ _ false C.firstBand_zero past axis).symm)
  filter_upwards [(E.domain_open true _).mem_nhds (read true),
    (E.domain_open false _).mem_nhds (read false)] with v h h'
  unfold error jetError
  rw [rootJet_eq E C.firstBand_zero h h' w]

#print axioms glueProximity
#print axioms realRootPiece
#print axioms JetWeight.gluedAxis

end Hilbert16.CleanRoom.Route
