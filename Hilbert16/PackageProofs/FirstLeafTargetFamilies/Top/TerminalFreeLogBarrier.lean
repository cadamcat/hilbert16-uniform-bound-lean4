import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ProbeFamiliesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.BarrierElementary
import Hilbert16.PackageProofs.TerminalIsolation.BarrierPhase
import Hilbert16.PackageProofs.TerminalIsolation.FreeLogBarrier
import Hilbert16.PackageProofs.TerminalIsolation.InnerBandCoverage
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.GoodPhase
import Hilbert16.PackageProofs.TerminalIsolation.TerminalCoordinate
/-!
# A common terminal free-logarithm barrier

Common angular constants, buffer powers and epsilon margins give one tilt.
The finite logarithm and gap comparisons pay the retained buffer uniformly
on every member's original good-contour domain.
Source: 02-flags.tex:581–634; 03-separation.tex:462–475,1065–1147,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b}

/-- The tilt and error floor precede all members; the only remaining
large-scale conditions are one allowed finite rate threshold. -/
theorem leaf_terminal_freeLog_barrier (A : ControlledPacketTests F b R ℕ)
    (U : UniformFamilyControls A) (p : Fin m) (lf : Fin k) (hlf : F.freeNode lf = p) :
    ∃ a₀ T : ℝ, ∃ H : RateThreshold m, 0 < a₀ ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (z : ℂ), (A.test i).geometry.commonStart < z.re → T ≤ z.re →
      H.Ready (A.test i).path z.re →
      (∀ sign, signedHeight sign z ≤ ((A.test i).geometry.room sign p).good z.re) →
      |((A.test i).path.freeLog z lf).im| < Real.pi / 2 ∧
      |((A.test i).path.freeLog z lf).re - (A.test i).path.referenceLog p z.re| ≤ 1 ∧
      Real.exp (a₀ * z.re) / 2 * (Complex.exp ((A.test i).path.freeLog z lf)).re ≤
        (Complex.exp ((A.test i).path.freeLog z lf) * Complex.exp ((a₀ : ℂ) * z)).re ∧
      2 ≤ (Complex.exp ((A.test i).path.freeLog z lf)).re := by
  classical
  let Cb := max A.commonBound 1
  have hCb : 1 ≤ Cb := le_max_right _ _
  have hCbpos : 0 < Cb := by linarith
  let a₀ := min (U.epsilon p / (4 * Real.pi))
    (min (Real.pi / (16 * Cb ^ 2)) (1 / (8 * Cb)))
  have ha₀ : 0 < a₀ := by
    dsimp [a₀]
    exact lt_min (by positivity [U.epsilon_positive p])
      (lt_min (by positivity) (by positivity))
  have ha₀1 : a₀ ≤ U.epsilon p / (4 * Real.pi) := min_le_left _ _
  have ha₀2 : a₀ ≤ Real.pi / (16 * Cb ^ 2) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have ha₀3 : a₀ ≤ 1 / (8 * Cb) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (A.geometry_error.tends_zero.eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (eventually_mul_one_add_pow_le_exp 2 A.bufferBound)
  let gaps := (Finset.univ.filter (fun j : Fin m => j < p)).toList.map
    (fun j => (RateExpression.add (.logarithm j) (.mul (.constant (-1)) (.logarithm p)), (1 : ℝ)))
  let H : RateThreshold m := ⟨(.logarithm p, max 3 L) :: gaps⟩
  refine ⟨a₀, T, H, ha₀, ?_, ?_⟩
  · intro e he
    change e ∈ (.logarithm p, max 3 L) :: gaps at he
    rcases List.mem_cons.mp he with he | he
    · subst e
      obtain ⟨t, ht, heq⟩ := A.logarithm_comparisons p
      exact ⟨t, ht, heq.symm⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
      have hjp : j < p := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
      obtain ⟨t, ht, heq⟩ := A.gap_comparisons j p hjp
      exact ⟨t, ht, heq.symm⟩
  intro i z hcommonZ hz hready hgood
  let geometry := (A.test i).geometry
  let P := (A.test i).path
  have hC : geometry.constant ≤ Cb := (A.geometry_bound i).trans (le_max_left _ _)
  have herr : geometry.error.value z.re ≤ (1 : ℝ) / 2 :=
    (A.geometry_error_bound i z.re ((A.test i).cut_lt_of_commonStart_lt hcommonZ).le).trans (hT z.re hz)
  have hlog : max 3 L ≤ P.referenceLog p z.re :=
    hready (.logarithm p, max 3 L) List.mem_cons_self
  have hf : 3 ≤ P.referenceLog p z.re := (le_max_left _ _).trans hlog
  have hpoly : 2 * (1 + P.referenceLog p z.re) ^ A.bufferBound ≤
      Real.exp (P.referenceLog p z.re) := hL _ ((le_max_right _ _).trans hlog)
  have hgap : ∀ j, j < p → 1 ≤ P.referenceLog j z.re - P.referenceLog p z.re := by
    intro j hj
    have hmem : (RateExpression.add (.logarithm j) (.mul (.constant (-1)) (.logarithm p)), (1 : ℝ)) ∈
        H.comparisons := List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨j, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩), rfl⟩)
    have h := hready _ hmem
    simpa only [RateExpression.eval, neg_one_mul, ← sub_eq_add_neg] using h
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
    (fun hj => hgap j hj) hCb hC hhC
    (le_refl (P.rate p z.re)) (le_refl (0:ℝ))
    (by simpa using (geometry.epsilon_positive p).le)
    (by simpa using Real.pi_pos.le)
    (by simpa using (div_pos Real.pi_pos (show (0:ℝ) < 4 by norm_num)).le) ha₀ (by rw [U.epsilon_fixed i p]; exact ha₀1) ha₀2 ha₀3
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
  have hpoly' : 2 * (1 + P.referenceLog p z.re) ^ geometry.bufferPower ≤
      Real.exp (P.referenceLog p z.re) := by
    have hpow := pow_le_pow_right₀ (by linarith : 1 ≤ 1 + P.referenceLog p z.re)
      (A.buffer_bound i)
    exact (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2)).trans hpoly
  have hfloor : 2 ≤ Real.exp (P.referenceLog p z.re) /
      (1 + P.referenceLog p z.re) ^ geometry.bufferPower :=
    (le_div_iff₀ (pow_pos hbase _)).2 hpoly'
  have hret := geometry.retained_buffer sign j p z hjp hroom
  have hscale := terminal_scale_eq_free geometry hlf sign j hroom
  have hret' : Real.exp (P.referenceLog p z.re) /
      (1 + P.referenceLog p z.re) ^ geometry.bufferPower ≤ (Complex.exp (P.freeLog z lf)).re := by
    rw [← hscale]
    simpa only [FreePath.scale] using hret
  exact ⟨hangle, hreal.trans (herr.trans (by norm_num)), terminalLog_tilt_lower ha₀ hangle htilt,
    hfloor.trans hret'⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
