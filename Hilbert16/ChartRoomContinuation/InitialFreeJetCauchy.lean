import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.OneRateLayers.PathSupply.Pending.CauchyBound
import Hilbert16.PackageProofs.PathEstimates.Construction.LineDerivatives
import Hilbert16.PackageProofs.SourceRatios.ReciprocalVariation
/-! # Cauchy bounds for free jets across a chart room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Metric Hilbert16.Blueprint Hilbert16.PackageProofs.SourceRatios
  Hilbert16.PackageProofs.PathEstimates Hilbert16.OneRateLayers.PathSupply

/-- A disk around a point at height at most twice the reciprocal free-node
rate remains in the wider angular range of that free node. Cauchy's estimate
then bounds the horizontal jets by the free scale and powers of that rate.
Source `02-flags.tex:338–364,389–407` and `03-separation.tex:640–655`. -/
theorem initialPath_free_jet_cauchy
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    (H : PathEstimates P D N width start) (G : AngularGeometry P) (wide : 4 ≤ width)
    (l : Fin k) (s : ℕ) {z : ℂ} (centerLate : G.commonStart < z.re)
    (height : |z.im| ≤ 2 / P.rate (F.freeNode l) z.re)
    (left : max G.commonStart start < z.re - 1 / (32 * P.rate (F.freeNode l) z.re))
    (errors : ∀ v ∈ Icc (z.re - 1 / (32 * P.rate (F.freeNode l) z.re))
        (z.re + 1 / (32 * P.rate (F.freeNode l) z.re)),
      G.error.value v ≤ 1 ∧ H.error.value v ≤ 1) :
    ‖realJet s (fun v => Complex.exp (P.freeLog ((v : ℂ) + Complex.I * z.im) l)) z.re‖ ≤
      s.factorial * Real.exp (P.referenceLog (F.freeNode l) z.re + 2) *
        (32 * P.rate (F.freeNode l) z.re) ^ s := by
  let i := F.freeNode l
  let rate := P.rate i z.re
  let radius := 1 / (32 * rate)
  have roomLeft : G.commonStart < z.re - radius := (le_max_left _ _).trans_lt left
  have pathLeft : start < z.re - radius := (le_max_right _ _).trans_lt left
  have ratePositive : 0 < rate := G.rates_positive true i z.re (by rwa [G.common_start])
  have radiusPositive : 0 < radius := by dsimp [radius]; positivity
  have reciprocal : 0 < 1 / rate := div_pos one_pos ratePositive
  have radiusEq : radius = (1 / 32 : ℝ) * (1 / rate) := by
    dsimp only [radius]
    field_simp [ratePositive.ne']
  have radiusSmall : radius ≤ 1 / (2 * rate) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have variation := reference_log_and_gaps_local_variation G i radiusPositive.le roomLeft
    (fun v hv => (errors v hv).1) radiusSmall
  have centerInterval : z.re ∈ Icc (z.re - radius) (z.re + radius) :=
    ⟨by linarith, by linarith⟩
  have reInterval (w : ℂ) (hw : w ∈ closedBall z radius) :
      w.re ∈ Icc (z.re - radius) (z.re + radius) := by
    have h := (Complex.abs_re_le_norm (w - z)).trans (mem_closedBall_iff_norm.mp hw)
    rw [Complex.sub_re] at h
    obtain ⟨lo, hi⟩ := abs_le.mp h
    exact ⟨by linarith, by linarith⟩
  have disk (w : ℂ) (hw : w ∈ closedBall z radius) : w ∈ angularRange P i width start := by
    have interval := reInterval w hw
    have roomLate := roomLeft.trans_le interval.1
    have localRate := G.rates_positive true i w.re (by rwa [G.common_start])
    have invDiff := abs_inv_path_rate_sub_le G i centerLate roomLate
      (fun v hv => (errors v (uIcc_subset_Icc centerInterval interval hv)).1)
    rw [one_mul] at invDiff
    change |(P.rate i w.re)⁻¹ - rate⁻¹| ≤ _ at invDiff
    have reClose := (Complex.abs_re_le_norm (w - z)).trans (mem_closedBall_iff_norm.mp hw)
    rw [Complex.sub_re] at reClose
    have invLower : 1 / rate - radius ≤ 1 / P.rate i w.re := by
      have h := (abs_le.mp (invDiff.trans reClose)).1
      simp only [← one_div] at h
      linarith only [h]
    have imClose := (Complex.abs_im_le_norm (w - z)).trans (mem_closedBall_iff_norm.mp hw)
    rw [Complex.sub_im] at imClose
    refine ⟨pathLeft.trans_le interval.1, ?_⟩
    calc
      |w.im| ≤ 2 / rate + radius := by
        have h := abs_add_le (w.im - z.im) z.im
        rw [sub_add_cancel] at h
        linarith only [h, imClose, height]
      _ < 4 * (1 / rate - radius) := by
        rw [radiusEq, show 2 / rate = 2 * (1 / rate) by ring]
        linarith only [reciprocal]
      _ ≤ 4 / P.rate i w.re := by
        rw [show 4 / P.rate i w.re = 4 * (1 / P.rate i w.re) by ring]
        exact mul_le_mul_of_nonneg_left invLower (by norm_num)
      _ ≤ width / P.rate i w.re := div_le_div_of_nonneg_right wide localRate.le
  let f : ℂ → ℂ := fun w => Complex.exp (P.freeLog w l)
  have holo : DifferentiableOn ℂ f P.domain := fun w hw =>
    (analyticAt_pi_iff.mp (P.freeLog_analytic w hw) l).cexp.differentiableAt.differentiableWithinAt
  have ballPath : closedBall z radius ⊆ P.domain := fun w hw => H.path_domain i (disk w hw)
  have normBound (w : ℂ) (hw : w ∈ closedBall z radius) :
      ‖f w‖ ≤ Real.exp (P.referenceLog i z.re + 2) := by
    have range := disk w hw
    have angular := H.angular_real true i i w le_rfl range
    rw [(D true i).free_identity w (H.determination_domain true i range) l] at angular
    have ref := (abs_le.mp (variation w.re (reInterval w hw)).1).2
    change P.referenceLog i w.re - P.referenceLog i z.re ≤ 2 * rate * radius at ref
    have err := (errors w.re (reInterval w hw)).2
    have expense : 2 * rate * radius = 1 / 16 := by
      rw [radiusEq]
      field_simp [ratePositive.ne']
      ring
    rw [show f w = Complex.exp (P.freeLog w l) from rfl, Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp angular).2, ref, err, expense])
  have cauchy := norm_iteratedDeriv_le_of_closedBall radiusPositive (holo.mono ballPath) normBound s
  have center : (z.re : ℂ) + Complex.I * z.im = z := by
    rw [mul_comm]
    exact Complex.re_add_im z
  have horizontal := iteratedDeriv_horizontal P.domain_open holo z.im
    (by rw [center]; exact ballPath (mem_closedBall_self radiusPositive.le)) s
  rw [center] at horizontal
  rw [realJet_eq_iteratedDeriv, horizontal]
  simpa only [radius, i, rate, one_div, inv_pow, div_eq_mul_inv, one_mul, inv_inv] using cauchy

#print axioms initialPath_free_jet_cauchy

end Hilbert16.FramePolynomial.ChartRoomAssembly
