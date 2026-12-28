import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CollarLower
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.JoinDecay
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.PackageProofs.WeightedMaximum.BandAngles
/-!
# An absolute comparison constant on good collars

The good-contour equation, quarter-width bound and phase derivative give
an upper comparison independent of the geometry constant. A later collar
ceiling can therefore be fixed before its geometry is chosen.
Source: 03-separation.tex:1080–1090,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.WeightedMaximum

/-- Small angular error gives a universal upper comparison on the collar. -/
theorem leaf_collar_scale_upper_of_error {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (p : Fin m)
    (z : ℂ) (hz : z ∈ (G.room sign p).collar)
    (herror : G.error.value z.re ≤ 1 / 100) :
    ((G.determination sign p).scale p z).re ≤
      4 * G.epsilon p * P.joinCost p z.re := by
  let φ := signedPhase G sign p p z.re
  let v := signedHeight sign z
  let good := (G.room sign p).good z.re
  have hcos (t : ℝ) : Real.cos (φ t) =
      Real.cos (((G.determination sign p).logarithm p (atHeight sign z.re t)).im) := by
    cases sign <;> simp [φ, signedPhase, lateralSign, Real.cos_neg]
  have hgood : Real.cos (φ good) = G.epsilon p / P.rate p z.re := by
    rw [hcos good]
    exact G.good_equation sign p z.re hz.1.1
  have hosc := leaf_collar_phase_oscillation_of_error G sign p z hz herror
  have hcosv : Real.cos (φ v) ≤ 2 * (G.epsilon p / P.rate p z.re) := by
    have hlip := Real.abs_cos_sub_cos_le (φ v) (φ good)
    have hr := G.rates_positive sign p z.re hz.1.1
    have hpos := div_pos (G.epsilon_positive p) hr
    change |φ v - φ good| ≤ _ at hosc
    have hhalf : G.epsilon p / (2 * P.rate p z.re) =
        (G.epsilon p / P.rate p z.re) / 2 := by ring
    rw [hhalf] at hosc
    linarith [(abs_le.mp hlip).2]
  have hreal := G.angular_real sign p p z le_rfl hz.1
  have hlog : ((G.determination sign p).logarithm p z).re ≤
      P.referenceLog p z.re + G.error.value z.re := by
    linarith [(abs_le.mp hreal).2]
  have hexperror : Real.exp (G.error.value z.re) ≤ 2 := by
    have he := Real.exp_bound_div_one_sub_of_interval
      (G.error.nonnegative z.re) (by linarith : G.error.value z.re < 1)
    have hfrac : 1 / (1 - G.error.value z.re) ≤ (2 : ℝ) := by
      apply (div_le_iff₀ (by linarith : 0 < 1 - G.error.value z.re)).2
      linarith
    exact he.trans hfrac
  have hexp : Real.exp (((G.determination sign p).logarithm p z).re) ≤
      2 * P.scale p z.re := by
    calc
      _ ≤ Real.exp (P.referenceLog p z.re + G.error.value z.re) := Real.exp_le_exp.mpr hlog
      _ = Real.exp (P.referenceLog p z.re) * Real.exp (G.error.value z.re) := Real.exp_add _ _
      _ ≤ Real.exp (P.referenceLog p z.re) * 2 :=
        mul_le_mul_of_nonneg_left hexperror (Real.exp_pos _).le
      _ = _ := by rw [FreePath.scale]; ring
  have hcosz : Real.cos (((G.determination sign p).logarithm p z).im) ≤
      2 * (G.epsilon p / P.rate p z.re) := by
    rw [show z = atHeight sign z.re v from (atHeight_signedHeight sign z).symm, ← hcos v]
    simpa only [atHeight_re] using hcosv
  rw [BandDetermination.scale, Complex.exp_re]
  calc
    _ ≤ Real.exp (((G.determination sign p).logarithm p z).re) *
        (2 * (G.epsilon p / P.rate p z.re)) :=
      mul_le_mul_of_nonneg_left hcosz (Real.exp_pos _).le
    _ ≤ (2 * P.scale p z.re) * (2 * (G.epsilon p / P.rate p z.re)) :=
      mul_le_mul_of_nonneg_right hexp (mul_nonneg (by norm_num) (div_nonneg (G.epsilon_positive p).le
        (G.rates_positive sign p z.re hz.1.1).le))
    _ = _ := by rw [FreePath.joinCost]; ring

/-- One permitted threshold gives this comparison before all members,
signs, bands and collar points. -/
theorem leaf_collar_scale_upper {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign p z, z ∈ ((A.test i).geometry.room sign p).collar →
        H.Ready (A.test i).path z.re →
        (((A.test i).geometry.determination sign p).scale p z).re ≤
          4 * (A.test i).geometry.epsilon p * (A.test i).path.joinCost p z.re := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    ((tendsto_order.mp A.geometry_error.tends_zero).2 ((1 : ℝ) / 100) (by norm_num))
  obtain ⟨H, hH, htime⟩ := leaf_absolute_time_threshold A U
  refine ⟨H, hH, ?_⟩
  intro i sign p z hz hready
  exact leaf_collar_scale_upper_of_error (A.test i).geometry sign p z hz
    ((A.geometry_error_bound i z.re ((A.test i).cut_le_re_of_mem_room hz.1)).trans
      (hU z.re (htime i sign p z hz.1 hready)).le)

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
