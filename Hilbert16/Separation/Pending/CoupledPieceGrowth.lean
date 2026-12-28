import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.Separation.Pending.CoupledPieceJet
import Hilbert16.Separation.Pending.RootCoupledGrowth
/-!
Raw growth of a coupled band formula below the side of its band: the later
normalization is dominated by the band's own scale.
Source: 03-separation.tex:149–172, 270–277, 443–447.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

private lemma logPlusNorm_mul_exp_le (a w : ℂ) :
    logPlusNorm (a * Complex.exp w) ≤ logPlusNorm a + max 0 w.re := by
  let M : ℝ := max 1 ‖a‖
  let t : ℝ := max 0 w.re
  have hM : 0 < M := by dsimp [M]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hnorm : ‖a * Complex.exp w‖ ≤ M * Real.exp t := by
    rw [norm_mul, Complex.norm_exp]
    calc
      ‖a‖ * Real.exp w.re ≤ M * Real.exp w.re :=
        mul_le_mul_of_nonneg_right (le_max_right 1 ‖a‖) (Real.exp_pos _).le
      _ ≤ M * Real.exp t :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_max_right 0 w.re)) hM.le
  have hmax : max 1 ‖a * Complex.exp w‖ ≤ M * Real.exp t := by
    apply max_le
    · calc
        1 ≤ M := le_max_left 1 ‖a‖
        _ = M * 1 := by ring
        _ ≤ M * Real.exp t :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr ht) hM.le
    · exact hnorm
  calc
    logPlusNorm (a * Complex.exp w) = Real.log (max 1 ‖a * Complex.exp w‖) := rfl
    _ ≤ Real.log (M * Real.exp t) := Real.log_le_log (by positivity) hmax
    _ = Real.log M + t := by
      rw [Real.log_mul hM.ne' (Real.exp_pos t).ne', Real.log_exp]
    _ = logPlusNorm a + max 0 w.re := by simp [M, t, logPlusNorm]

private theorem atom_mem_sum {fs : List (PacketFormula C)} {a : PacketAtom C}
    (h : ∃ f, f ∈ fs ∧ a ∈ f.atoms) : a ∈ (PacketFormula.sum fs).atoms := by
  induction fs with
  | nil =>
    rcases h with ⟨f, hf, _⟩
    simp at hf
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms]
    rcases h with ⟨g, hg, hga⟩
    rcases List.mem_cons.mp hg with hg | hg
    · subst g
      exact List.mem_append.mpr (Or.inl hga)
    · exact List.mem_append.mpr (Or.inr (ih ⟨g, hg, hga⟩))

private theorem coupled_formula_jet_nil_direct {T : PacketTest F n b R}
    (evaluation : PacketEvaluation C T) (sign : Bool) (j p : Fin m) (ell : Space m)
    {D : Set ℂ} (V : FormulaEvaluation evaluation (coupledFormula sign j p ell) D)
    (hD : D ⊆ (T.geometry.room sign j).domain) {z : ℂ} (hz : z ∈ D) :
    V.jet [] z = (evaluation.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z *
      Complex.exp (∑ l : Fin m, (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
        (T.geometry.determination sign j).scale l z) := by
  let atom : PacketAtom C := .raw sign ⟨j.castSucc, prefixCoefficients ell j⟩
  let ν : Space m := fun l => if j ≤ l ∧ l < p then ell l else 0
  have hatom : atom ∈ (coupledFormula sign j p ell).atoms := by
    simp [atom, coupledFormula, PacketFormula.atoms]
  obtain ⟨W, v, hW, hinput, hreps, hregular, hjet⟩ := V.local_formula z hz
  obtain ⟨r, htag, hdomain, heq⟩ := hreps atom hatom
  have hraw := rootGrowth_jet_nil_of_representative (atom.evaluation evaluation)
    (V.atom_domains atom hatom hz) r (hdomain hinput) htag
  have hlog : ∀ l : Fin m,
      v (.logarithm sign j l) (T.input z) =
        (T.geometry.determination sign j).logarithm l z := by
    intro l
    let a : PacketAtom C := .logarithm sign j l
    have hformula_mem :
        (PacketFormula.mul (PacketFormula.constant (ν l : ℂ))
          (PacketFormula.exp (.atom a))) ∈
          List.ofFn (fun i : Fin m =>
            PacketFormula.mul (PacketFormula.constant (ν i : ℂ))
              (PacketFormula.exp (.atom (.logarithm sign j i)))) := by
      simp [a, ν]
    have hformula_atom :
        a ∈ (PacketFormula.mul (PacketFormula.constant (ν l : ℂ))
          (PacketFormula.exp (.atom a))).atoms := by
      simp [PacketFormula.atoms]
    have hanorm : a ∈ (PacketFormula.normalization sign j ν).atoms := by
      exact atom_mem_sum ⟨_, hformula_mem, hformula_atom⟩
    have ha : a ∈ (coupledFormula sign j p ell).atoms := by
      simp only [coupledFormula, PacketFormula.atoms]
      exact List.mem_append.mpr (Or.inr hanorm)
    obtain ⟨r', htag', hdomain', heq'⟩ := hreps a ha
    have hlogrep := rootGrowth_jet_nil_of_representative (a.evaluation evaluation)
      (V.atom_domains a ha hz) r' (hdomain' hinput) htag'
    calc
      v (.logarithm sign j l) (T.input z) = a.function.value r' (T.input z) := by
        exact heq' hinput
      _ = (a.evaluation evaluation).jet [] z := hlogrep.symm
      _ = (T.geometry.determination sign j).logarithm l z := by
        simpa [a, PacketAtom.evaluation] using
          evaluation.logarithm_identity sign j l z (hD hz)
  have hnorm : (PacketFormula.normalization sign j ν).eval v (T.input z) =
      Complex.exp (∑ l : Fin m, (ν l : ℂ) *
        (T.geometry.determination sign j).scale l z) := by
    simp only [PacketFormula.normalization, PacketFormula.eval, rootGrowth_formula_eval_sum,
      List.map_ofFn, List.sum_ofFn, Function.comp_apply, hlog, BandDetermination.scale]
  calc
    V.jet [] z = (coupledFormula sign j p ell).eval v (T.input z) := hjet []
    _ = v atom (T.input z) *
          (PacketFormula.normalization sign j ν).eval v (T.input z) := by
      change v atom (T.input z) * (PacketFormula.normalization sign j ν).eval v
        (T.input z) = _
      rfl
    _ = (evaluation.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z *
          Complex.exp (∑ l : Fin m, (ν l : ℂ) *
            (T.geometry.determination sign j).scale l z) := by
      rw [hnorm, heq hinput, ← hraw]
      simpa [atom, PacketAtom.evaluation]
    _ = _ := by simp [ν]

/- Proof sketch. By `coupled_formula_jet_nil` (with `D` the room) the value is
`raw z * exp w`, `w = ∑ l, c_l Z_{l,j} z`, `c_l = if j ≤ l ∧ l < p then ell l else 0`.
`logPlusNorm (a * exp w) ≤ logPlusNorm a + max 0 w.re`. For `l ≥ j`,
`0 ≤ Re Z_{l,j}` (`retained_buffer`), and for `l > j`, `Re Z_{l,j} ≤ Re Z_{j,j}`
because `inward_buffer` (height ≤ side) gives `sideWeight * ∑_{l > j} Re Z_{l,j} ≤ Re Z_{j,j}`
with `2 ≤ sideWeight`. Hence `w.re ≤ (∑ l, |ell l|) * Re Z_{j,j}`. The raw factor is
bounded by `G.bounds.raw_growth` (label from `Q.raw_labels`, word `[]` from
`Q.zeroth`), or by `SafeColumn.growth` on a safe column. -/
/-- Raw growth of a coupled band formula below the side of its band, in the
forward window and below the entering collar of the next band, and on a safe
column without the entering exceptional term.
Source: 03-separation.tex:91–112,149–172,270–277,443–447. -/
theorem coupled_piece_growth (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (i : ι) (sign : Bool) (j : Fin m) (hj : j ≤ p)
    {z : ℂ} (hroom : z ∈ ((A.test i).geometry.room sign j).domain)
    (hside : signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re)
    (htop : j < p → signedHeight sign z <
      ((A.test i).geometry.room sign j).good z.re +
        ((A.test i).geometry.room sign j).collarWidth z.re)
    (hwin : (A.test i).InWindow G.bounds.threshold z.re) :
    logPlusNorm (((G.packet i sign).piece j hj).jet [] z) ≤
        (G.bounds.constant + ∑ l, |ell l|) *
          (((A.test i).geometry.determination sign j).scale j z).re +
        G.bounds.constant * (A.test i).path.enteringExceptional j ∧
      (SafeColumn (E i) G.bounds.threshold G.bounds.constant z.re →
        logPlusNorm (((G.packet i sign).piece j hj).jet [] z) ≤
          (G.bounds.constant + ∑ l, |ell l|) *
            (((A.test i).geometry.determination sign j).scale j z).re) := by
  let geom := (A.test i).geometry
  let raw := ((E i).raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z
  let scale (l : Fin m) := (geom.determination sign j).scale l z
  let coeff (l : Fin m) := if j ≤ l ∧ l < p then ell l else 0
  let w : ℂ := ∑ l : Fin m, (coeff l : ℂ) * scale l
  have hbelow : z ∈ ((A.test i).geometry.room sign j).belowSide := ⟨hroom, hside⟩
  have hjet := coupled_formula_jet_nil_direct (E i) sign j p ell
    ((G.packet i sign).piece j hj) Set.inter_subset_left
    ⟨hroom, (G.packet i sign).piece_domain j hj z ⟨hbelow, hwin⟩ htop⟩
  have hformula : ((G.packet i sign).piece j hj).jet [] z = raw * Complex.exp w := by
    simpa [raw, w, coeff, scale, coupledFormula] using hjet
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
      have hterm : (scale l).re ≤ ∑ q ∈ Finset.univ.filter (j < ·), (scale q).re :=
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
  constructor
  · have hraw := G.bounds.raw_growth i sign j (prefixCoefficients ell j) [] Q.zeroth z
      ⟨⟨hbelow, hwin⟩, Or.inl ⟨j, _, rfl, Q.raw_labels sign j hj, hbelow⟩⟩
    change logPlusNorm raw ≤ _ at hraw
    change logPlusNorm (((G.packet i sign).piece j hj).jet [] z) ≤ _
    rw [hformula]
    calc
      logPlusNorm (raw * Complex.exp w) ≤ logPlusNorm raw + max 0 w.re :=
        logPlusNorm_mul_exp_le raw w
      _ ≤ G.bounds.constant * (scale j).re +
          G.bounds.constant * (A.test i).path.enteringExceptional j +
          (∑ l : Fin m, |ell l|) * (scale j).re := by
        exact add_le_add hraw hmax
      _ = (G.bounds.constant + ∑ l : Fin m, |ell l|) * (scale j).re +
          G.bounds.constant * (A.test i).path.enteringExceptional j := by ring
  · intro hsafe
    have hraw := hsafe.growth sign j (prefixCoefficients ell j) [] Q.zeroth z hbelow rfl hwin
      (Or.inl ⟨j, _, rfl, Q.raw_labels sign j hj, hbelow⟩)
    change logPlusNorm raw ≤ _ at hraw
    change logPlusNorm (((G.packet i sign).piece j hj).jet [] z) ≤ _
    rw [hformula]
    calc
      logPlusNorm (raw * Complex.exp w) ≤ logPlusNorm raw + max 0 w.re :=
        logPlusNorm_mul_exp_le raw w
      _ ≤ G.bounds.constant * (scale j).re +
          (∑ l : Fin m, |ell l|) * (scale j).re := add_le_add hraw hmax
      _ = (G.bounds.constant + ∑ l : Fin m, |ell l|) * (scale j).re := by ring

end Hilbert16.Separation
