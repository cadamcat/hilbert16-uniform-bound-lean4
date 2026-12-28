import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularLeadingMass
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledFringeDisplacement
import Hilbert16.CleanRoom.Calculus.ScheduledFringePhase
import Hilbert16.CleanRoom.Calculus.ScheduledFringeRoom
import Hilbert16.CleanRoom.Calculus.ScheduledFringeScales
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Separation.CutoffLeading
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.SourceGeometry
/-! # The real equation for a cutoff on the short extension

The mass bound for the differentiated real equation pays
the displacement of every retained term at once.
Source: `02-flags.tex:366–407`, `03-separation.tex:959–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {j q : Fin m}

set_option maxHeartbeats 1500000 in
theorem fringeMass (B : DifferentiatedPacketBounds A E) (rates : CommonFar A A.threshold)
    (next : j.val + 1 = q.val) :
    ∃ K : ℝ, 0 < K ∧ ∃ H, CommonFar A H ∧ ∀ i s (z : ℂ) M, H.Ready (A.test i).path z.re →
      let T := A.test i
      FringePhase T.geometry s j q z.re M →
      (T.geometry.room s j).good z.re ≤ signedHeight s z →
      signedHeight s z ≤ (T.geometry.room s j).good z.re + 256 / T.path.rate j z.re ^ 2 →
      ∀ r, r ∉ Set.range F.freeNode → (∀ l, l < q → F.coefficient r l = 0) →
        T.path.referenceLog r z.re - K / T.path.rate j z.re * T.path.rate r z.re -
          (R.taylorOrder + 3 : ℝ) * A.commonBound ≤ ((T.geometry.determination s q).logarithm r z).re := by
  obtain ⟨H, ch, compare⟩ := fringeScales B rates next
  obtain ⟨K, k0, J, cj, mass⟩ := controlledFamily_leadingMass A
  obtain ⟨L, cl, time⟩ := bandClockThreshold A 0
  let D := fringeMultiplier m A.commonBound
  have large := A.commonBound_positive
  have d0 : 0 < D := by unfold D fringeMultiplier; positivity
  refine ⟨D * K, by positivity, ⟨H.comparisons ++ J.comparisons ++ L.comparisons⟩,
    (ch.append cj).append cl, ?_⟩
  intro i s z M ready T phase low width r dep clean
  obtain ⟨r₀, rl⟩ := (RateThreshold.ready_append _ L).mp ready
  obtain ⟨rh, rj⟩ := (RateThreshold.ready_append H J).mp r₀
  have hit := (phase.room low width).1
  rw [atHeight_signedHeight] at hit
  obtain ⟨speed, row⟩ := mass i s q z hit rj
  have clock := time i z.re phase.past rl
  have bg := (Complex.abs_re_le_norm _).trans (controlled_background_norm_le A (r := r) hit (clock.strip hit))
  have ref := controlled_referenceBackground_abs_le A i s q r phase.past
  let x (l : Fin m) := ((T.geometry.determination s q).scale l z).re
  let y (l : Fin m) := Real.exp (T.path.referenceLog l z.re)
  let a := D / T.path.rate j z.re
  have nonneg : 0 ≤ a := (div_pos d0 (phase.positive _)).le
  have sum : (∑ l, F.coefficient r l * y l) - (∑ l, F.coefficient r l * x l) ≤
      D * K / T.path.rate j z.re * T.path.rate r z.re := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (row r dep) nonneg).trans_eq ?_)
    · rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro l _
      by_cases before : l < q
      · simp [clean l before]
      rw [← mul_sub]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left (compare i s z M rh phase low width l
        (le_of_not_gt before) (speed l)) (abs_nonneg _)).trans_eq (by unfold a D; ring)
    unfold a
    ring
  rw [dependent_real_equation T.geometry hit dep,
    T.path.dependent_agreement r z.re (T.geometry.path_start.trans_lt phase.past) dep]
  unfold x y at sum
  linarith only [sum, (abs_le.mp bg).1, (abs_le.mp ref).2]

#print axioms fringeMass

end Hilbert16.CleanRoom.Route
