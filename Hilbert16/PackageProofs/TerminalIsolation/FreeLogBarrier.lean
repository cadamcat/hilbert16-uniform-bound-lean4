import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.TerminalIsolation.BarrierElementary
import Hilbert16.PackageProofs.TerminalIsolation.BarrierPhase
import Hilbert16.PackageProofs.TerminalIsolation.InnerBandCoverage
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.GoodPhase
import Hilbert16.PackageProofs.TerminalIsolation.TerminalCoordinate
/-!
# An infinity barrier for the actual terminal free logarithm

The last logarithm is the same free coordinate in every band. Native gap
and reference divergence, small angular error and the retained real buffer
supply one fixed positive tilt on the entire closed good-contour region.
Source: 02-flags.tex:581–634; 03-separation.tex:462–475,1065–1147.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open InnerProxies.Construction
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

theorem exists_terminal_freeLog_barrier (geometry : AngularGeometry P)
    (p : Fin m) (lf : Fin k) (hlf : F.freeNode lf = p) :
    ∃ a₀ left : ℝ, 0 < a₀ ∧ P.start < left ∧ geometry.commonStart < left ∧
      ∀ z : ℂ, left ≤ z.re →
      (∀ sign, signedHeight sign z ≤ (geometry.room sign p).good z.re) →
      |(P.freeLog z lf).im| < Real.pi / 2 ∧
      |(P.freeLog z lf).re - P.referenceLog p z.re| ≤ 1 ∧
      Real.exp (a₀ * z.re) / 2 * (Complex.exp (P.freeLog z lf)).re ≤
        (Complex.exp (P.freeLog z lf) * Complex.exp ((a₀ : ℂ) * z)).re ∧
      2 ≤ (Complex.exp (P.freeLog z lf)).re := by
  classical
  let Cb := max geometry.constant 1
  have hCb : 1 ≤ Cb := le_max_right _ _
  have hC : geometry.constant ≤ Cb := le_max_left _ _
  have hCbpos : 0 < Cb := by linarith
  let a₀ := min (geometry.epsilon p / (4 * Real.pi))
    (min (Real.pi / (16 * Cb ^ 2)) (1 / (8 * Cb)))
  have ha₀ : 0 < a₀ := by
    dsimp [a₀]
    exact lt_min (by positivity [geometry.epsilon_positive p])
      (lt_min (by positivity) (by positivity))
  have ha₀1 : a₀ ≤ geometry.epsilon p / (4 * Real.pi) := min_le_left _ _
  have ha₀2 : a₀ ≤ Real.pi / (16 * Cb ^ 2) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have ha₀3 : a₀ ≤ 1 / (8 * Cb) := (min_le_right _ _).trans (min_le_right _ _)
  have herrEv : ∀ᶠ u in atTop, geometry.error.value u ≤ (1 : ℝ)/2 :=
    geometry.error.tends_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have hgapEv : ∀ᶠ u in atTop, ∀ j ∈ (Finset.univ : Finset (Fin m)),
      j < p → 1 ≤ P.referenceLog j u - P.referenceLog p u := by
    apply (eventually_all_finite (Finset.finite_toSet _)).mpr
    intro j _
    by_cases hj : j < p
    · filter_upwards [(geometry.gap_diverges j p hj).eventually (eventually_ge_atTop 1)]
        with u hu
      exact fun _ => hu
    · exact Eventually.of_forall fun _ h => (hj h).elim
  have hfEv : ∀ᶠ u in atTop, (3 : ℝ) ≤ P.referenceLog p u :=
    (geometry.reference_diverges p).eventually (eventually_ge_atTop 3)
  have hpolyEv : ∀ᶠ u in atTop,
      2 * (1 + P.referenceLog p u) ^ geometry.bufferPower ≤ Real.exp (P.referenceLog p u) :=
    (geometry.reference_diverges p).eventually
      (eventually_mul_one_add_pow_le_exp 2 geometry.bufferPower)
  have hall : ∀ᶠ u in atTop, geometry.error.value u ≤ (1:ℝ)/2 ∧
      (∀ j ∈ (Finset.univ : Finset (Fin m)), j < p →
        1 ≤ P.referenceLog j u - P.referenceLog p u) ∧
      3 ≤ P.referenceLog p u ∧
      2 * (1 + P.referenceLog p u) ^ geometry.bufferPower ≤ Real.exp (P.referenceLog p u) := by
    filter_upwards [herrEv, hgapEv, hfEv, hpolyEv] with u he hg hf hp
    exact ⟨he, hg, hf, hp⟩
  obtain ⟨start, hstart⟩ := eventually_atTop.mp hall
  let left := max start geometry.commonStart + 1
  have hcommon : geometry.commonStart < left := by
    dsimp [left]
    linarith [le_max_right start geometry.commonStart]
  have hleftStart : start ≤ left := by
    dsimp [left]
    linarith [le_max_left start geometry.commonStart]
  refine ⟨a₀, left, ha₀, geometry.path_start.trans_lt hcommon, hcommon, ?_⟩
  intro z hz hgood
  obtain ⟨herr, hgap, hf, hpoly⟩ := hstart z.re (hleftStart.trans hz)
  have hcommonZ := hcommon.trans_le hz
  obtain ⟨sign, j, hh, hjp, hroom, htop, _⟩ :=
    terminalGood_band_piece geometry p hcommonZ hgood
  have hid := (geometry.determination sign j).free_identity z
    (geometry.domain_inside sign j hroom) lf
  rw [hlf] at hid
  have hreal := geometry.angular_real sign j p z hjp hroom
  rw [hid] at hreal
  have hheightId : z.im = lateralSign sign * signedHeight sign z := by
    cases sign <;> simp [signedHeight, lateralSign]
  have hzim : |z.im| = signedHeight sign z := by
    rw [hheightId, abs_mul, terminalAbs_lateralSign, one_mul, abs_of_nonneg hh]
  have hhC : signedHeight sign z ≤ Cb ^ 2 := by
    rw [← hzim]
    exact (terminalGood_im_bound geometry p hcommonZ hgood).trans
      (pow_le_pow_left₀ geometry.constant_positive.le hC 2)
  have hatroom : atHeight sign z.re (signedHeight sign z) ∈ (geometry.room sign j).domain := by
    rw [atHeight_signedHeight]
    exact hroom
  obtain ⟨μ, hμ, hψμ, _, hμtilt⟩ := band_phase_margin geometry hjp hcommonZ hatroom hh htop
    (hgood sign) herr
    (fun _ => geometry.collar_width_quarter sign j z.re
      (by rw [geometry.common_start]; exact hcommonZ))
    (fun hj => hgap j (Finset.mem_univ j) hj) hCb hC hhC
    (le_refl (P.rate p z.re)) (le_refl (0:ℝ))
    (by simpa using (geometry.epsilon_positive p).le)
    (by simpa using Real.pi_pos.le)
    (by simpa using (div_pos Real.pi_pos (show (0:ℝ) < 4 by norm_num)).le) ha₀ ha₀1 ha₀2 ha₀3
  have hψeq : signedPhase geometry sign j p z.re (signedHeight sign z) =
      lateralSign sign * (P.freeLog z lf).im := by
    rw [signedPhase, atHeight_signedHeight, hid]
  have hψ0 := signedPhase_nonnegative geometry hatroom hjp hh (herr.trans (by norm_num))
  have habsPhase : |(P.freeLog z lf).im| =
      signedPhase geometry sign j p z.re (signedHeight sign z) := by
    calc
      _ = |lateralSign sign * (P.freeLog z lf).im| := by
        rw [abs_mul, terminalAbs_lateralSign, one_mul]
      _ = _ := by rw [← hψeq, abs_of_nonneg hψ0]
  have hangle : |(P.freeLog z lf).im| < Real.pi / 2 := by
    rw [habsPhase]
    linarith
  have htilt : a₀ * |z.im| ≤ (Real.pi/2 - |(P.freeLog z lf).im|)/2 := by
    rw [hzim, habsPhase]
    linarith
  have hbase : 0 < 1 + P.referenceLog p z.re := by linarith
  have hfloor : 2 ≤ Real.exp (P.referenceLog p z.re) /
      (1 + P.referenceLog p z.re) ^ geometry.bufferPower :=
    (le_div_iff₀ (pow_pos hbase _)).2 hpoly
  have hret := geometry.retained_buffer sign j p z hjp hroom
  have hscale := terminal_scale_eq_free geometry hlf sign j hroom
  have hret' : Real.exp (P.referenceLog p z.re) /
      (1 + P.referenceLog p z.re) ^ geometry.bufferPower ≤ (Complex.exp (P.freeLog z lf)).re := by
    rw [← hscale]
    simpa only [FreePath.scale] using hret
  exact ⟨hangle, hreal.trans (herr.trans (by norm_num)), terminalLog_tilt_lower ha₀ hangle htilt,
    hfloor.trans hret'⟩

end Hilbert16.PackageProofs.TerminalIsolation
