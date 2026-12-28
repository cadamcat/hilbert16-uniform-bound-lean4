import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BandComparisons
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.InnerBarrier
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.OuterZeros
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RawLogarithms
import Hilbert16.Separation.RootNarrowing
/-!
Actual selected join interpolation is absolutely close to the next-band
scales and logarithms. The common below-good barrier estimate therefore
extends through every inner collar and its endpoints, as needed for the
positive component in §3, lines 379–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- Convex interpolation stays within the endpoint displacement of its
right endpoint. -/
theorem norm_interpolation_sub_right_le (a b : ℂ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ‖(1 - (θ : ℂ)) * a + (θ : ℂ) * b - b‖ ≤ ‖a - b‖ := by
  have heq : (1 - (θ : ℂ)) * a + (θ : ℂ) * b - b = (1 - (θ : ℂ)) * (a - b) := by ring
  have hnorm : ‖(1 : ℂ) - (θ : ℂ)‖ = 1 - θ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr hθ.2)]
  rw [heq, norm_mul, hnorm]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hθ.1])

/-- Every selected inner collar lies strictly below the next band's good
contour, on which the retained-speed cosine bound is available. -/
theorem collar_below_next_good {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {j : Fin m} (hj : j.val + 1 < m)
    {z : ℂ} (hz : z ∈ (geometry.room sign j).collar) :
    z ∈ (geometry.room sign ⟨j.val + 1, hj⟩).domain ∧
      signedHeight sign z < (geometry.room sign ⟨j.val + 1, hj⟩).good z.re := by
  have hstart : geometry.commonStart < z.re := by
    simpa only [geometry.common_start] using hz.1.1
  have hnextStart : (geometry.room sign ⟨j.val + 1, hj⟩).start < z.re := by
    rwa [geometry.common_start]
  have hnest := geometry.contours_nested sign j hj z.re hstart
  have horder := ((geometry.room sign j).ordered z.re hz.1.1).2.1
  have hwidth := (geometry.room sign j).side_positive z.re hz.1.1
  have hnextWidth := (geometry.room sign ⟨j.val + 1, hj⟩).collar_positive z.re hnextStart
  have htop := (abs_lt.mp hz.2).2
  exact ⟨(collar_inward_next geometry hj hz).1, by linarith⟩

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Actual adjacent retained scales and retained or preceding logarithms
have one common absolute exponential error on every selected collar. -/
theorem exists_adjacent_band_absolute_decay (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (hj : j < p) (r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).collar → p.val ≤ r.val + 1 →
        far.threshold.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign j).logarithm r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm r z‖ ≤
            K * Real.exp (-z.re) ∧
        (p ≤ r → ‖((A.test i).geometry.determination sign j).scale r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).scale r z‖ ≤
            K * Real.exp (-z.re)) := by
  obtain ⟨comparison, D, hD, hQ, hcomparison⟩ := exists_adjacent_band_join_estimate G Q
  obtain ⟨far, hbase, hdamping⟩ := exists_join_damping_threshold G Q comparison hD.le
  let K := 2 * G.bounds.constant
  have hK : 0 < K := mul_pos (by norm_num) G.bounds.constant_positive
  refine ⟨far, K, hK, fun i u h => hQ i u (hbase i u h), ?_⟩
  intro i sign j hj r z hz hpr hready
  have hstart := (A.test i).geometry.commonStart_lt_of_mem_room hz.1
  have hcost : 0 ≤ (A.test i).path.joinCost j z.re := div_nonneg (Real.exp_pos _).le
    ((A.test i).geometry.rates_positive sign j z.re
      (far.room_ready i z.re hstart hready sign j)).le
  have hloss : 0 ≤ Q.cutoffLoss.value z.re * (A.test i).path.joinCost j z.re :=
    mul_nonneg (Q.cutoffLoss.nonnegative _) hcost
  have hbound : G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
      G.bounds.joinPrecision * (A.test i).path.joinCost j z.re) ≤ K * Real.exp (-z.re) := by
    calc
      _ ≤ G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
          G.bounds.joinPrecision * (A.test i).path.joinCost j z.re +
            Q.cutoffLoss.value z.re * (A.test i).path.joinCost j z.re) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_add_of_nonneg_right hloss))
          G.bounds.constant_positive.le
      _ ≤ G.bounds.constant * (2 * Real.exp (-z.re)) :=
        mul_le_mul_of_nonneg_left (hdamping i j z.re hj.le hready hstart)
          G.bounds.constant_positive.le
      _ = _ := by dsimp only [K]; ring
  obtain ⟨hlog, hscale⟩ := hcomparison i sign j hj r z hz hpr (hbase i z.re hready)
  exact ⟨hlog.trans hbound, fun hr => (hscale hr).trans hbound⟩

/-- The actual interpolated full functions below the outer good contour
are uniformly close to some owning band below its own good contour.
Closed pure pieces include every collar endpoint. -/
theorem exists_fullRaw_inner_band_approximation (base : CoupledFarThreshold G)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i sign z, z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p →
        signedHeight sign z ≤ ((A.test i).geometry.room sign p).good z.re →
        far.threshold.Ready (A.test i).path z.re →
        ∃ j : Fin m, j ≤ p ∧ z ∈ ((A.test i).geometry.room sign j).domain ∧
          signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re ∧
          (∀ r, p ≤ r →
            ‖fullCoupledRate G i r z - ((A.test i).geometry.determination sign j).scale r z‖ ≤
              K * Real.exp (-z.re)) ∧
          ∀ r, p ≤ r ∨ r.val + 1 = p.val →
            ‖fullRawLog G i r z - ((A.test i).geometry.determination sign j).logarithm r z‖ ≤
              K * Real.exp (-z.re) := by
  obtain ⟨adjacent, K, hK, _, hbound⟩ := exists_adjacent_band_absolute_decay G Q
  let far := combineCoupledFarThreshold base adjacent
  refine ⟨far, K, hK, fun _ _ h => (combineCoupledFarThreshold_ready h).1, ?_⟩
  intro i sign z hz hgood hready
  have hadj := (combineCoupledFarThreshold_ready hready).2
  have horiginal := (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hz
  have hnonnegative : 0 ≤ K * Real.exp (-z.re) := mul_nonneg hK.le (Real.exp_pos _).le
  rcases (G.packet i sign).cover z horiginal with ⟨j, hjp, hpiece⟩ | ⟨j, hj, hcollar⟩
  · have hjgood : signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re := by
      by_cases hj : j < p
      · have hupper := hpiece.2.2 hj
        have hcollarPos := ((A.test i).geometry.room sign j).collar_positive z.re hpiece.1.1
        linarith
      · have hjEq : j = p := le_antisymm hjp (le_of_not_gt hj)
        simpa only [hjEq] using hgood
    refine ⟨j, hjp, hpiece.1, hjgood, ?_, ?_⟩
    · intro r hr
      have hraw := (fullCoupledRate_eqOn Q i sign r hr horiginal).trans
        ((G.packet i sign).closed_rate_local j hjp r z hr hpiece horiginal).eq_of_nhds
      rw [hraw, sub_self, norm_zero]
      exact hnonnegative
    · intro r _hr
      have hlog := (fullRawLog_eqOn G i sign r hz).trans
        (rawLateralLog_eventuallyEq_on_closed_piece G hjp hpiece r).eq_of_nhds
      rw [hlog, sub_self, norm_zero]
      exact hnonnegative
  · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    let next : Fin m := ⟨j.val + 1, hjnext⟩
    have hnextp : next ≤ p := by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj
    obtain ⟨hnextBand, hnextGood⟩ := collar_below_next_good (A.test i).geometry hjnext hcollar
    obtain ⟨θ, hθ, hcutoff⟩ := ((G.packet i sign).joinRule j hj).real_range z hcollar
    refine ⟨next, hnextp, hnextBand, hnextGood.le, ?_, ?_⟩
    · intro r hr
      have hindex : p.val ≤ r.val + 1 := by change p.val ≤ r.val at hr; omega
      rw [fullCoupledRate_eqOn Q i sign r hr horiginal,
        (G.packet i sign).rate_interpolation j hj r z hr hcollar horiginal, ← hcutoff]
      exact (norm_interpolation_sub_right_le _ _ hθ).trans
        ((hbound i sign j hj r z hcollar hindex hadj).2 hr)
    · intro r hr
      have hindex : p.val ≤ r.val + 1 := by
        rcases hr with hr | hr
        · change p.val ≤ r.val at hr
          omega
        · omega
      rw [fullRawLog_on_collar G hj hcollar hz r, ← hcutoff]
      exact (norm_interpolation_sub_right_le _ _ hθ).trans
        (hbound i sign j hj r z hcollar hindex hadj).1

/-- The full interpolated functions inherit below-good barrier positivity
through all inner joins, for any common absolute approximants and any real
power at least two. The new threshold preserves the prescribed base. -/
theorem exists_fullCoupled_inner_barrier_positive_threshold (base : CoupledFarThreshold G)
    (Q : CoupledQuantitativeControl G) (error : VanishingModulus) (weightBound : ℝ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i sign z (scale : Fin m → ℂ) (L : ℂ) (W K : ℝ),
        z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p →
        0 ≤ signedHeight sign z →
        signedHeight sign z ≤ ((A.test i).geometry.room sign p).good z.re →
        far.threshold.Ready (A.test i).path z.re → 0 ≤ W → W ≤ weightBound → 2 ≤ K →
        (∀ r, p ≤ r → ‖scale r - fullCoupledRate G i r z‖ ≤ error.value z.re) →
        ‖L - fullRawLog G i p z‖ ≤ error.value z.re →
        0 < (scale p - (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r -
          scale p / Complex.exp ((K : ℂ) * Complex.log L)).re := by
  obtain ⟨approximation, M, hM, hbase, happroximation⟩ :=
    exists_fullRaw_inner_band_approximation base Q
  let combinedError : VanishingModulus :=
    ⟨fun u => error.value u + M * Real.exp (-u),
      fun u => add_nonneg (error.nonnegative u) (mul_nonneg hM.le (Real.exp_pos _).le), by
      simpa only [mul_zero, add_zero] using error.tends_zero.add
        (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul M)⟩
  obtain ⟨far, hready, hpositive⟩ :=
    exists_belowGood_barrier_positive_threshold approximation Q combinedError weightBound
  refine ⟨far, fun i u h => hbase i u (hready i u h), ?_⟩
  intro i sign z scale L W K hz hheight hgood hfar hW hWupper hK hscale hlog
  obtain ⟨j, hjp, hband, hjgood, hscaleBand, hlogBand⟩ :=
    happroximation i sign z hz hgood (hready i z.re hfar)
  have hscaleError : ∀ r, p ≤ r →
      ‖scale r - ((A.test i).geometry.determination sign j).scale r z‖ ≤
        combinedError.value z.re := by
    intro r hr
    calc
      _ ≤ ‖scale r - fullCoupledRate G i r z‖ +
          ‖fullCoupledRate G i r z - ((A.test i).geometry.determination sign j).scale r z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add (hscale r hr) (hscaleBand r hr)
  have hlogError : ‖L - ((A.test i).geometry.determination sign j).logarithm p z‖ ≤
      combinedError.value z.re := by
    calc
      _ ≤ ‖L - fullRawLog G i p z‖ +
          ‖fullRawLog G i p z - ((A.test i).geometry.determination sign j).logarithm p z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add hlog (hlogBand p (Or.inl le_rfl))
  exact (hpositive i sign j z scale L W K hjp hband hheight hjgood hfar hW hWupper hK
    hscaleError hlogError).1

end Hilbert16.Separation

#print axioms Hilbert16.Separation.norm_interpolation_sub_right_le
#print axioms Hilbert16.Separation.collar_below_next_good
#print axioms Hilbert16.Separation.exists_adjacent_band_absolute_decay
#print axioms Hilbert16.Separation.exists_fullRaw_inner_band_approximation
#print axioms Hilbert16.Separation.exists_fullCoupled_inner_barrier_positive_threshold
