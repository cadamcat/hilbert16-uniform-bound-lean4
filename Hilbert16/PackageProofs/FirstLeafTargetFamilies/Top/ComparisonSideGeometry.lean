import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonTails
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-!
# Side barrier and owning scale estimates

Source: 02-flags.tex:581–597,672–690; 03-separation.tex:1080–1092.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Side
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {P : FreePath F}

theorem ec_atHeight_re (sign : Bool) (u v : ℝ) : (atHeight sign u v).re = u := by
  simp [atHeight]

theorem ec_atHeight_im (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).im = lateralSign sign * v := by
  simp [atHeight]

theorem ec_signedHeight_atHeight (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

theorem ec_atHeight_signedHeight (sign : Bool) (z : ℂ) :
    atHeight sign z.re (signedHeight sign z) = z := by
  cases sign <;> apply Complex.ext <;> simp [signedHeight, atHeight, lateralSign]

theorem ec_atHeight_mem_band_iff {sign : Bool} (room : BandRoom sign) (u v : ℝ) :
    atHeight sign u v ∈ room.domain ↔
      room.start < u ∧ room.lower u < v ∧ v < room.upper u := by
  simp only [BandRoom.domain, mem_ofPred_eq, ec_atHeight_re, ec_signedHeight_atHeight]

theorem ec_side_height_mem_band {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : atHeight sign u (room.side u) ∈ room.domain := by
  apply (ec_atHeight_mem_band_iff room _ _).mpr
  have horder := room.ordered u hu
  have hc := room.collar_positive u hu
  have hs := room.side_positive u hu
  exact ⟨hu, by linarith, by linarith⟩



/-- Signed imaginary part of one logarithm along a vertical slice. -/
def ecPhase (geometry : AngularGeometry P) (sign : Bool) (j l : Fin m)
    (u v : ℝ) : ℝ :=
  lateralSign sign * ((geometry.determination sign j).logarithm l (atHeight sign u v)).im

theorem ec_cos_phase (geometry : AngularGeometry P) (sign : Bool)
    (j l : Fin m) (u v : ℝ) :
    Real.cos (ecPhase geometry sign j l u v) =
      Real.cos (((geometry.determination sign j).logarithm l (atHeight sign u v)).im) := by
  cases sign <;> simp [ecPhase, lateralSign]

theorem ec_cos_phase_pos (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j ≤ l) : 0 < Real.cos (ecPhase geometry sign j l u v) := by
  have hbuf := geometry.retained_buffer sign j l (atHeight sign u v) hjl hv
  have hu : (geometry.room sign j).start < u := by simpa [ec_atHeight_re] using hv.1
  have hposlog := geometry.reference_positive sign j l u hu
  have hdiv : 0 < P.scale l u / (1 + P.referenceLog l u) ^ geometry.bufferPower := by
    refine div_pos ?_ (pow_pos (by linarith [hposlog]) _)
    simp only [FreePath.scale]
    exact Real.exp_pos _
  have hre : 0 < ((geometry.determination sign j).scale l (atHeight sign u v)).re := by
    have hbuf' : P.scale l u / (1 + P.referenceLog l u) ^ geometry.bufferPower ≤
        ((geometry.determination sign j).scale l (atHeight sign u v)).re := by
      simpa [ec_atHeight_re] using hbuf
    exact hdiv.trans_le hbuf'
  rw [BandDetermination.scale, Complex.exp_re] at hre
  have hcos : 0 < Real.cos (((geometry.determination sign j).logarithm l
      (atHeight sign u v)).im) :=
    pos_of_mul_pos_right hre (Real.exp_pos _).le
  simpa [ec_cos_phase] using hcos

theorem ec_side_barrier_re_le (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
    {u : ℝ} (hu : (geometry.room sign j).start < u) :
    |((geometry.determination sign j).barrier j geometry.sideWeight geometry.sidePower
        (atHeight sign u ((geometry.room sign j).side u))).re| ≤ geometry.error.value u := by
  have hgeometry := (Complex.abs_re_le_norm _).trans
    (geometry.side_approximation sign j (atHeight sign u ((geometry.room sign j).side u))
      (ec_side_height_mem_band _ hu))
  have hzero := geometry.side_equation sign j u hu
  simp only [Complex.sub_re, hzero, zero_sub, abs_neg] at hgeometry
  simpa [ec_atHeight_re] using hgeometry

theorem ec_own_scale_re_ge (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
    {u : ℝ} (hu : (geometry.room sign j).start < u) (herr : geometry.error.value u ≤ 1) :
    Real.exp (P.referenceLog j u - 1) *
        Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u)) ≤
      ((geometry.determination sign j).scale j
        (atHeight sign u ((geometry.room sign j).side u))).re := by
  set z := atHeight sign u ((geometry.room sign j).side u)
  have hz : z ∈ (geometry.room sign j).domain := ec_side_height_mem_band _ hu
  set logj := (geometry.determination sign j).logarithm j z
  have hreal := geometry.angular_real sign j j z le_rfl hz
  rw [ec_atHeight_re] at hreal
  have hre : P.referenceLog j u - 1 ≤ logj.re := by
    linarith [(abs_le.mp hreal).1, herr]
  have hη : 0 ≤ Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u)) :=
    (ec_cos_phase_pos geometry hz le_rfl).le
  have hscale : ((geometry.determination sign j).scale j z).re =
      Real.exp logj.re * Real.cos logj.im := by
    simp [BandDetermination.scale, Complex.exp_re, logj]
  have hcos : Real.cos logj.im =
      Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u)) := by
    simpa [ecPhase, logj, z] using
      (ec_cos_phase geometry sign j j u ((geometry.room sign j).side u)).symm
  rw [hscale, hcos]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) hη

theorem ec_side_div_le (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
    {u : ℝ} (hu : (geometry.room sign j).start < u)
    (herr : geometry.error.value u ≤ 1) (hf : 2 < P.referenceLog j u) :
    ‖(geometry.determination sign j).scale j (atHeight sign u ((geometry.room sign j).side u)) /
        Complex.exp ((geometry.sidePower : ℂ) * Complex.log
          ((geometry.determination sign j).logarithm j
            (atHeight sign u ((geometry.room sign j).side u))))‖ ≤
      Real.exp (P.referenceLog j u + 1) / (P.referenceLog j u - 1) ^ 2 := by
  set z := atHeight sign u ((geometry.room sign j).side u)
  have hz : z ∈ (geometry.room sign j).domain := ec_side_height_mem_band _ hu
  set logj := (geometry.determination sign j).logarithm j z
  have hreal := geometry.angular_real sign j j z le_rfl hz
  rw [ec_atHeight_re] at hreal
  have hre_low : P.referenceLog j u - 1 ≤ logj.re := by
    linarith [(abs_le.mp hreal).1, herr]
  have hre_high : logj.re ≤ P.referenceLog j u + 1 := by
    linarith [(abs_le.mp hreal).2, herr]
  have hnorm_ge : P.referenceLog j u - 1 ≤ ‖logj‖ := by
    have habs : |logj.re| ≤ ‖logj‖ := Complex.abs_re_le_norm logj
    have hre0 : 0 ≤ logj.re := by linarith
    rw [abs_of_nonneg hre0] at habs
    exact habs.trans' hre_low
  have hbase : (1 : ℝ) ≤ P.referenceLog j u - 1 := by linarith
  have hpos : 0 < ‖logj‖ := by linarith
  have hw : ((geometry.sidePower : ℂ) * Complex.log logj).re =
      geometry.sidePower * Real.log ‖logj‖ := by
    rw [Complex.mul_re, Complex.log_re]
    simp [Complex.ofReal_re, Complex.ofReal_im]
  have hden : ‖Complex.exp ((geometry.sidePower : ℂ) * Complex.log logj)‖ =
      ‖logj‖ ^ geometry.sidePower := by
    rw [Complex.norm_exp, hw, mul_comm, ← Real.rpow_def_of_pos hpos]
  have hnum : ‖(geometry.determination sign j).scale j z‖ = Real.exp logj.re := by
    simp [BandDetermination.scale, Complex.norm_exp, logj]
  rw [norm_div, hnum, hden]
  have hexp : Real.exp logj.re ≤ Real.exp (P.referenceLog j u + 1) :=
    Real.exp_le_exp.mpr hre_high
  have hpow : (P.referenceLog j u - 1) ^ geometry.sidePower ≤ ‖logj‖ ^ geometry.sidePower :=
    Real.rpow_le_rpow (by linarith) hnorm_ge (by linarith [geometry.sidePower_lower])
  have hsq : (P.referenceLog j u - 1) ^ 2 ≤
      (P.referenceLog j u - 1) ^ geometry.sidePower := by
    rw [← Real.rpow_natCast (P.referenceLog j u - 1) 2]
    exact Real.rpow_le_rpow_of_exponent_le hbase geometry.sidePower_lower
  have hchain : (P.referenceLog j u - 1) ^ 2 ≤ ‖logj‖ ^ geometry.sidePower := hsq.trans hpow
  have hden_pos : 0 < (P.referenceLog j u - 1) ^ 2 := pow_pos (by linarith) 2
  have h1 : Real.exp logj.re / ‖logj‖ ^ geometry.sidePower ≤
      Real.exp (P.referenceLog j u + 1) / ‖logj‖ ^ geometry.sidePower :=
    div_le_div_of_nonneg_right hexp (by positivity)
  have h2 : Real.exp (P.referenceLog j u + 1) / ‖logj‖ ^ geometry.sidePower ≤
      Real.exp (P.referenceLog j u + 1) / (P.referenceLog j u - 1) ^ 2 :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hchain
  exact h1.trans h2

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Side
