import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.PieceValues
/-!
# Growth of normalized pieces on their actual band backgrounds

The raw bound and the inward buffer bound every later normalization at
its own band determination. The entering exceptional loss remains explicit.
Source: 03-separation.tex:174–205,270–294,1065–1116,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
open scoped BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A complex exponential adds only its nonnegative real part to the
logarithmic positive norm. -/
theorem probe_logPlusNorm_mul_exp_le (x w : ℂ) :
    logPlusNorm (x * Complex.exp w) ≤ logPlusNorm x + max 0 w.re := by
  let M : ℝ := max 1 ‖x‖
  let t : ℝ := max 0 w.re
  have hM : 0 < M := by dsimp [M]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hnorm : ‖x * Complex.exp w‖ ≤ M * Real.exp t := by
    rw [norm_mul, Complex.norm_exp]
    calc
      ‖x‖ * Real.exp w.re ≤ M * Real.exp w.re :=
        mul_le_mul_of_nonneg_right (le_max_right 1 ‖x‖) (Real.exp_pos _).le
      _ ≤ M * Real.exp t :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_max_right 0 w.re)) hM.le
  have hmax : max 1 ‖x * Complex.exp w‖ ≤ M * Real.exp t := by
    apply max_le
    · calc
        1 ≤ M := le_max_left 1 ‖x‖
        _ = M * 1 := by ring
        _ ≤ M * Real.exp t :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr ht) hM.le
    · exact hnorm
  calc
    logPlusNorm (x * Complex.exp w) = Real.log (max 1 ‖x * Complex.exp w‖) := rfl
    _ ≤ Real.log (M * Real.exp t) := Real.log_le_log (by positivity) hmax
    _ = Real.log M + t := by
      rw [Real.log_mul hM.ne' (Real.exp_pos t).ne', Real.log_exp]
    _ = logPlusNorm x + max 0 w.re := by simp [M, t, logPlusNorm]

/-- One common constant controls every actual coupled piece below its side,
with the original band scale and entering exceptional loss. -/
theorem probe_coupled_piece_growth_bound {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (i : ι) (sign : Bool) (j : Fin m) (hj : j ≤ p)
    {z : ℂ} (hroom : z ∈ ((A.test i).geometry.room sign j).domain)
    (hside : signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re)
    (hready : (A.test i).InWindow G.bounds.threshold z.re) :
    logPlusNorm (((G.packet i sign).piece j hj).jet [] z) ≤
      (G.bounds.constant + ∑ l, |ell l|) *
        (((A.test i).geometry.determination sign j).scale j z).re +
      G.bounds.constant * (A.test i).path.enteringExceptional j := by
  let geom := (A.test i).geometry
  let raw := ((E i).raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z
  let scale (l : Fin m) := (geom.determination sign j).scale l z
  let coeff (l : Fin m) := if j ≤ l ∧ l < p then ell l else 0
  let w : ℂ := ∑ l : Fin m, (coeff l : ℂ) * scale l
  have hregion : z ∈ (A.test i).mainRegion R G.bounds.threshold sign j
      (prefixCoefficients ell j) :=
    ⟨⟨⟨hroom, hside⟩, hready⟩, Or.inl ⟨j, _, rfl, Q.raw_labels sign j hj, hroom, hside⟩⟩
  have hdom := (G.bounds.coverage i z hready).1 sign _ hregion.2
  have hformula : ((G.packet i sign).piece j hj).jet [] z = raw * Complex.exp w := by
    simpa only [raw, w, coeff, scale] using
      probe_coupled_piece_zeroth (E i) sign j p ell _ ((G.packet i sign).piece j hj)
        z ⟨hroom, hdom⟩ hroom
  have hscale_nonneg : ∀ l : Fin m, j ≤ l → 0 ≤ (scale l).re := by
    intro l hjl
    have hbuffer := geom.retained_buffer sign j l z hjl hroom
    have href := geom.reference_positive sign j l z.re hroom.1
    have hden : 0 < (1 + (A.test i).path.referenceLog l z.re) ^ geom.bufferPower := by
      have hbase : 0 < 1 + (A.test i).path.referenceLog l z.re := by linarith
      positivity
    have hlower : 0 ≤ (A.test i).path.scale l z.re /
        (1 + (A.test i).path.referenceLog l z.re) ^ geom.bufferPower := by
      exact div_nonneg (Real.exp_pos _).le hden.le
    linarith
  have hscale_j : 0 ≤ (scale j).re := hscale_nonneg j le_rfl
  have hweight : 2 ≤ geom.sideWeight := by
    have habs : 0 ≤ ∑ l : Fin m, |ell l| := Finset.sum_nonneg fun l _ => abs_nonneg _
    have hdom := (G.packet i sign).normalization_dominance
    linarith
  have hsum_nonneg : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·), (scale l).re := by
    apply Finset.sum_nonneg
    intro l hl
    have hjl : j ≤ l := le_of_lt (Finset.mem_filter.mp hl).2
    exact hscale_nonneg l hjl
  have hinward := geom.inward_buffer sign j z hroom hside
  have hfloor_nonneg : 0 ≤ (A.test i).path.scale j z.re /
      (geom.constant * Real.rpow ((A.test i).path.referenceLog j z.re)
        (geom.sidePower + 1)) := by
    have href := geom.reference_positive sign j j z.re hroom.1
    have hbase : 0 < (A.test i).path.referenceLog j z.re := by linarith
    have hrpow : 0 < Real.rpow ((A.test i).path.referenceLog j z.re)
        (geom.sidePower + 1) := Real.rpow_pos_of_pos hbase _
    have hden : 0 < geom.constant * Real.rpow ((A.test i).path.referenceLog j z.re)
        (geom.sidePower + 1) := mul_pos geom.constant_positive hrpow
    exact div_nonneg (Real.exp_pos _).le hden.le
  have hinward_sum : geom.sideWeight *
      (∑ l ∈ Finset.univ.filter (j < ·), (scale l).re) ≤ (scale j).re := by
    change geom.sideWeight * (∑ l ∈ Finset.univ.filter (j < ·), (scale l).re) +
      (A.test i).path.scale j z.re /
        (geom.constant * Real.rpow ((A.test i).path.referenceLog j z.re)
          (geom.sidePower + 1)) ≤ (scale j).re at hinward
    linarith
  have hscale_le : ∀ l : Fin m, j ≤ l → (scale l).re ≤ (scale j).re := by
    intro l hjl
    by_cases heq : l = j
    · subst l
      exact le_rfl
    · have hjlt : j < l := by omega
      have hmem : l ∈ Finset.univ.filter (j < ·) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩
      have hterm : (scale l).re ≤
          ∑ q ∈ Finset.univ.filter (j < ·), (scale q).re :=
        Finset.single_le_sum
          (f := fun q => (scale q).re)
          (fun q hq => hscale_nonneg q (le_of_lt (Finset.mem_filter.mp hq).2)) hmem
      have hsum_mul :
          (∑ q ∈ Finset.univ.filter (j < ·), (scale q).re) ≤
            geom.sideWeight * (∑ q ∈ Finset.univ.filter (j < ·), (scale q).re) := by
        have hweight' : 1 ≤ geom.sideWeight := by linarith
        exact (le_mul_of_one_le_left hsum_nonneg hweight')
      exact hterm.trans (hsum_mul.trans hinward_sum)
  have hterm_bound : ∀ l : Fin m,
      coeff l * (scale l).re ≤ |ell l| * (scale j).re := by
    intro l
    by_cases hc : j ≤ l ∧ l < p
    · have hscale_nonneg' := hscale_nonneg l hc.1
      have hscale_le' := hscale_le l hc.1
      have hcoeff : coeff l = ell l := by simp [coeff, hc]
      rw [hcoeff]
      calc
        ell l * (scale l).re ≤ |ell l| * (scale l).re :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hscale_nonneg'
        _ ≤ |ell l| * (scale j).re :=
          mul_le_mul_of_nonneg_left hscale_le' (abs_nonneg _)
    · have hright : 0 ≤ |ell l| * (scale j).re :=
        mul_nonneg (abs_nonneg _) hscale_j
      simp [coeff, hc]
      exact hright
  have hreal : w.re = ∑ l : Fin m, coeff l * (scale l).re := by
    simp [w, Complex.mul_re, coeff, scale]
  have hsum_coeff :
      (∑ l : Fin m, coeff l * (scale l).re) ≤
        (∑ l : Fin m, |ell l|) * (scale j).re := by
    calc
      (∑ l : Fin m, coeff l * (scale l).re) ≤
          ∑ l : Fin m, |ell l| * (scale j).re :=
        Finset.sum_le_sum fun l _ => hterm_bound l
      _ = (∑ l : Fin m, |ell l|) * (scale j).re := by rw [Finset.sum_mul]
  have hmax : max 0 w.re ≤ (∑ l : Fin m, |ell l|) * (scale j).re := by
    apply max_le
    · exact mul_nonneg (Finset.sum_nonneg fun l _ => abs_nonneg _) hscale_j
    · rw [hreal]
      exact hsum_coeff
  have hraw := G.bounds.raw_growth i sign j (prefixCoefficients ell j)
    [] Q.zeroth z hregion
  change logPlusNorm raw ≤ _ at hraw
  change logPlusNorm (((G.packet i sign).piece j hj).jet [] z) ≤ _
  rw [hformula]
  calc
    logPlusNorm (raw * Complex.exp w) ≤ logPlusNorm raw + max 0 w.re :=
      probe_logPlusNorm_mul_exp_le raw w
    _ ≤ G.bounds.constant * (scale j).re +
        G.bounds.constant * (A.test i).path.enteringExceptional j +
        (∑ l : Fin m, |ell l|) * (scale j).re := add_le_add hraw hmax
    _ = (G.bounds.constant + ∑ l : Fin m, |ell l|) * (scale j).re +
        G.bounds.constant * (A.test i).path.enteringExceptional j := by ring

/-- The entire preceding collar lies in the usable next band, so the
same growth estimate controls the upper piece of every old join. -/
theorem probe_coupled_next_piece_growth
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (i : ι) (sign : Bool) (j : Fin m)
    (hj : j < p) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).collar)
    (hready : (A.test i).InWindow G.bounds.threshold z.re) :
    logPlusNorm (((G.packet i sign).piece
        ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
        (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z) ≤
      (G.bounds.constant + ∑ l, |ell l|) *
        (((A.test i).geometry.determination sign
          ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩).scale
          ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩ z).re +
      G.bounds.constant * (A.test i).path.enteringExceptional
        ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩ := by
  have huse := probe_fringe_next_usable sign j
    (lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt) z
    (probe_collar_subset_fringe (A.test i).geometry sign j hz)
  exact probe_coupled_piece_growth_bound G Q i sign _ _ huse.1 huse.2 hready

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
