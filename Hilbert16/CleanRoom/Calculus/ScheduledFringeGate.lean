import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ScheduledFringeCost
import Hilbert16.CleanRoom.Calculus.ScheduledFringePhase
import Hilbert16.CleanRoom.Calculus.ScheduledFringeScale
import Hilbert16.CleanRoom.Calculus.ScheduledScaleJump
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.Separation.GoodPhase
/-! # The common threshold for the short extension

The rate gap determines the phase room, the logarithmic gap
controls the real scale, and the previous join supplies the
comparison between the two determinations.
Source: `02-flags.tex:305–336,581–634`, `03-separation.tex:959–1115,1335–1374`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {δ M : ℝ} {j q : Fin m}

structure FringeLevel (T : PacketTest F n b R) (j q : Fin m) (u M δ : ℝ) : Prop where
  phase : ∀ s, FringePhase T.geometry s j q u M
  small : Real.exp 2 * T.geometry.error.value u +
    513 * Real.exp (1 - (T.path.referenceLog j u - T.path.referenceLog q u)) ≤ δ
  loss : T.path.enteringExceptional q ≤ δ * T.path.joinCost j u
  time : u ≤ δ * T.path.joinCost j u

set_option maxHeartbeats 2400000 in
theorem fringeGate (B : DifferentiatedPacketBounds A E) (rates : CommonFar A A.threshold)
    (next : j.val + 1 = q.val) (angles : ∀ l, R.maximumJoinEpsilon l ≤ 1) (pos : 0 < δ)
    (nonneg : 0 ≤ M) :
    ∃ H, CommonFar A H ∧ ∀ i u, (A.test i).geometry.commonStart < u →
      H.Ready (A.test i).path u → FringeLevel (A.test i) j q u M δ := by
  obtain ⟨H, ch, compare⟩ := scaleJump B rates 1 zero_le_one
  obtain ⟨N, cn, cost⟩ := fringeCost A next pos
  let L := max 32 (max (32 * (M + 514) * A.commonBound) (1 - Real.log (δ / 1026)))
  obtain ⟨G, cg, late⟩ := controlledFamily_lateFloors A L
    (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < δ / (2 * Real.exp 2)))
  refine ⟨⟨H.comparisons ++ N.comparisons ++ G.comparisons⟩, (ch.append cn).append cg, ?_⟩
  intro i u past ready
  obtain ⟨r, rg⟩ := (RateThreshold.ready_append _ G).mp ready
  obtain ⟨rh, rn⟩ := (RateThreshold.ready_append H N).mp r
  let T := A.test i
  have before : j < q := Fin.lt_def.mpr (by omega)
  obtain ⟨inv, loss, clock⟩ := cost i u past rn
  obtain ⟨error, high, gap⟩ := late i u (T.geometry.path_start.trans_lt past) rg
  have cut : T.workingAnchor - R.backstep ≤ u := by rw [← T.geometry_backstep]; exact past.le
  have err := (A.geometry_error_bound i u cut).trans error
  have angle (l) := (T.join_epsilon_guard l).trans (angles l)
  have lower := gap j q before
  refine ⟨?_, ?_, loss, clock⟩
  · intro s
    have started : (T.geometry.room s j).start < u := by rw [T.geometry.common_start]; exact past
    refine ⟨next, past, err.trans (min_le_left _ _), angle j, angle q, nonneg,
      (le_max_left _ _).trans (high q).2, ?_, ?_⟩
    · refine le_trans ?_ (T.geometry.real_gap_bounds s j j q u started before).1
      rw [le_div_iff₀ T.geometry.constant_positive]
      exact (mul_le_mul_of_nonneg_left (A.geometry_bound i) (by positivity)).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans lower)
    intro l hl z
    have hit : z ∈ (T.geometry.room s j).collar := by
      refine ⟨good_height_mem_band _ started, ?_⟩
      simp only [z, T, signedHeight_atHeight, atHeight_re, sub_self, abs_zero]
      exact (T.geometry.room s j).collar_positive _ started
    have adj : j.val + 1 < m := by omega
    have same : (⟨j.val + 1, adj⟩ : Fin m) = q := Fin.ext next
    have time : z.re = u := atHeight_re _ _ _
    have jump := (compare i s j adj l (before.trans_le hl) z hit (by rwa [time])).1
    rw [same, time, one_mul] at jump
    exact jump.trans inv
  have small := (le_div_iff₀ (by positivity : 0 < 2 * Real.exp 2)).mp (err.trans (min_le_right _ _))
  have large : 1 - Real.log (δ / 1026) ≤ T.path.referenceLog j u - T.path.referenceLog q u :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans lower
  have term : Real.exp (1 - (T.path.referenceLog j u - T.path.referenceLog q u)) ≤ δ / 1026 :=
    (Real.le_log_iff_exp_le (by positivity)).mp (by linarith)
  linarith

#print axioms fringeGate

end Hilbert16.CleanRoom.Route
