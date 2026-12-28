import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledFringeCost
import Hilbert16.CleanRoom.Calculus.ScheduledFringeDisplacement
import Hilbert16.CleanRoom.Calculus.ScheduledFringePhase
import Hilbert16.CleanRoom.Calculus.ScheduledFringeVertical
import Hilbert16.CleanRoom.Calculus.ScheduledScaleJump
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.RealAnchors
/-! # A common variation bound for all retained scales

Use the real anchoring equation at the root and compare the
determinations at each preceding good contour.
Source: `03-separation.tex:315–411,959–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {j q : Fin m}

set_option maxHeartbeats 1500000 in
theorem fringeScales (B : DifferentiatedPacketBounds A E) (rates : CommonFar A A.threshold)
    (next : j.val + 1 = q.val) :
    ∃ H, CommonFar A H ∧ ∀ i s (z : ℂ) M, H.Ready (A.test i).path z.re →
      let T := A.test i
      FringePhase T.geometry s j q z.re M →
      (T.geometry.room s j).good z.re ≤ signedHeight s z →
      signedHeight s z ≤ (T.geometry.room s j).good z.re + 256 / T.path.rate j z.re ^ 2 →
      ∀ l, q ≤ l → 1 ≤ T.path.rate l z.re →
        |((T.geometry.determination s q).scale l z).re - Real.exp (T.path.referenceLog l z.re)| ≤
          fringeMultiplier m A.commonBound / T.path.rate j z.re *
            (Real.exp (T.path.referenceLog l z.re) * T.path.rate l z.re) := by
  obtain ⟨H, ch, compare⟩ := scaleJump B rates 1 zero_le_one
  obtain ⟨N, cn, cost⟩ := fringeCost A next zero_lt_one
  obtain ⟨J, cj, time⟩ := bandClockThreshold A 0
  refine ⟨⟨H.comparisons ++ N.comparisons ++ J.comparisons⟩, (ch.append cn).append cj, ?_⟩
  intro i s z M ready T phase low width l later speed
  obtain ⟨r, rj⟩ := (RateThreshold.ready_append _ J).mp ready
  obtain ⟨rh, rn⟩ := (RateThreshold.ready_append H N).mp r
  have inv := (cost i z.re phase.past rn).1
  have ordered := (time i z.re phase.past rj).ordered
  refine phase.displacement (A.geometry_bound i) speed later low width ?_ ?_
  · intro t root
    have base := T.geometry.root_ray t root s z.re (phase.started t)
    have eq := band_logarithm_eq_reference_on_real (A := A) i s t l base
    simpa [verticalReal, atHeight] using congrArg Complex.re eq
  intro p t step before
  have prev : p ≤ j := Fin.le_def.mpr (by have := Fin.le_def.mp before; omega)
  have old : p < l := (prev.trans_lt phase.first).trans_le later
  have adj : p.val + 1 < m := by omega
  let w := atHeight s z.re ((T.geometry.room s p).good z.re)
  have hit : w ∈ (T.geometry.room s p).collar := by
    refine ⟨good_height_mem_band _ (phase.started p), ?_⟩
    simp only [w, signedHeight_atHeight, atHeight_re, sub_self, abs_zero]
    exact (T.geometry.room s p).collar_positive _ (phase.started p)
  have eq : w.re = z.re := atHeight_re _ _ _
  have bound := (compare i s p adj l old w hit (by rwa [eq])).1
  rw [show (⟨p.val + 1, adj⟩ : Fin m) = t from Fin.ext step, eq, one_mul] at bound
  have le := (Complex.abs_re_le_norm _).trans (bound.trans
    ((Real.exp_le_exp.mpr (neg_le_neg (ordered prev))).trans inv))
  rw [Complex.sub_re, abs_sub_comm] at le
  exact le

#print axioms fringeScales

end Hilbert16.CleanRoom.Route
