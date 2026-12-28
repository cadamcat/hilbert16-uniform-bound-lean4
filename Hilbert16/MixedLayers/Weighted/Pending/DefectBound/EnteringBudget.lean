import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Pending.Sources.EnteringAffineAux
import Hilbert16.MixedLayers.Weighted.Pending.Sources.RetainedScales
import Hilbert16.OneRateLayers.Pending.EnteringExceptionalLog
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.Thresholds
import Hilbert16.Separation.JoinEnvelope
/-! # The entering allowance on an owning cutoff room -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PrefixLeadModulus Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b} {R : PacketRequest m n k b} {ι : Type}

/-- On a valid dependent source's own room, its entering allowance is bounded by
a fixed affine function of the current real scale, throughout the room domain. -/
theorem owning_entering_budget (E : FlagChartExtension D)
    (T : ControlledPacketTests F b R ι) (hrooms : ∀ i, ChartTestRooms E (T.test i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ H₀ : RateThreshold m,
      (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ H : RateThreshold m, (∀ e ∈ H₀.comparisons, e ∈ H.comparisons) →
        ∀ i sign (j r : Fin m) z, r < j → r ∉ Set.range F.freeNode →
          (∀ l, l < j → F.coefficient r l = 0) →
          z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          (T.test i).path.enteringExceptional j ≤
            C + C * (((T.test i).geometry.determination sign j).scale j z).re := by
  classical
  obtain ⟨Ce, hCe, henter⟩ := controlled_enteringExceptional_le_log T
  obtain ⟨Hr, hHr, hret⟩ := SourceFactory.retained_scale_bounds E T hrooms
  let Hlevel := raiseComparisonThreshold (⟨[]⟩ : RateThreshold m) T.threshold 1
  have hHlevel := raised_expressions T (⟨[]⟩ : RateThreshold m) (by simp) 1
  let B : ℝ := (2 * (T.bufferBound : ℝ) + 2) ^ T.bufferBound
  let S : ℝ := ∑ r : Fin m, ∑ l : Fin m, |F.coefficient r l|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let Q : ℝ := max 1 (S * B ^ 2 + T.commonBound)
  have hQ : 1 ≤ Q := le_max_left _ _
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
  let C : ℝ := 4 * Ce + Ce * Real.log Q
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ⟨Hr.comparisons ++ Hlevel.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHr e he
    · exact hHlevel e he
  intro H hKeep i sign j r z hrj hr hbefore hz hready
  have hKeepR : ∀ e ∈ Hr.comparisons, e ∈ H.comparisons :=
    fun e he => hKeep e (List.mem_append_left _ he)
  have hreadyLevel : Hlevel.Ready (T.test i).path z.re :=
    fun e he => hready e (hKeep e (List.mem_append_right _ he))
  let P := (T.test i).path
  let G := (T.test i).geometry
  let s := ((G.determination sign j).scale j z).re
  let X : ℝ := 2 * s + 1
  have hs : 1 ≤ s := (hret H hKeepR i sign j j le_rfl z hz hready).1
  have hX : 0 ≤ X := by dsimp [X]; linarith
  have hall : ∀ l : Fin m, j ≤ l →
      |((G.determination sign j).scale l z).re| +
        logPlusNorm ((G.determination sign j).scale l z) ≤ X :=
    fun l hl => (hret H hKeepR i sign j l hl z hz hready).2
  have hscale (l : Fin m) (hl : j ≤ l) :
      Real.exp (P.referenceLog l z.re) ≤ B ^ 2 * (1 + X) ^ 2 :=
    SourceFactory.current_scale_sq T i sign j z hz X hX hall l hl
  have hcs : G.commonStart < z.re := by
    simpa only [(T.test i).geometry.common_start] using hz.1
  have hpstart : P.start < z.re := G.path_start.trans_lt hcs
  have hj : 0 < j.val := by have := Fin.lt_def.mp hrj; omega
  let prev : Fin m := ⟨j.val - 1, by omega⟩
  have hprev : P.referenceLog prev z.re ≤ P.referenceLog r z.re := by
    have hrprev : r ≤ prev := Fin.le_def.mpr (by have := Fin.lt_def.mp hrj; dsimp [prev]; omega)
    rcases lt_or_eq_of_le hrprev with hlt | heq
    · have hgap := raised_ready_gap T (⟨[]⟩ : RateThreshold m) hreadyLevel r prev hlt
      change (1 : ℝ) ≤ P.referenceLog r z.re - P.referenceLog prev z.re at hgap
      linarith
    · exact le_of_eq (congrArg (fun q : Fin m => P.referenceLog q z.re) heq.symm)
  have hbg : P.referenceBackground z.re r ≤ T.commonBound := by
    let Bc := T.backgroundControl i sign j r
    have hdom : z ∈ Bc.domain := T.background_domain i sign j r ⟨hz, (T.test i).cut_le_re_of_mem_room hz⟩
    have hline : (z.re : ℂ) + Complex.I * (z.im : ℂ) ∈ Bc.domain := by
      simpa only [mul_comm Complex.I (z.im : ℂ), Complex.re_add_im] using hdom
    have hjet := Bc.real_jet_bound 0 (Nat.zero_le _) z.re ⟨z.im, hline⟩
    have hcon : Bc.constant ≤ T.commonBound := T.background_bound i sign j r
    simp only [realJet, Function.iterate_zero, id_eq] at hjet
    rw [T.background_reference, Complex.norm_real, Real.norm_eq_abs] at hjet
    exact (le_abs_self _).trans (hjet.trans hcon)
  have hcoeff : (∑ l : Fin m, |F.coefficient r l|) ≤ S :=
    Finset.single_le_sum (f := fun q : Fin m => ∑ l : Fin m, |F.coefficient q l|)
      (fun q _ => Finset.sum_nonneg (fun l _ => abs_nonneg (F.coefficient q l)))
      (Finset.mem_univ r)
  have hsum : (∑ l : Fin m, F.coefficient r l * Real.exp (P.referenceLog l z.re)) ≤
      S * (B ^ 2 * (1 + X) ^ 2) := by
    calc
      _ ≤ ∑ l : Fin m, |F.coefficient r l| * (B ^ 2 * (1 + X) ^ 2) := by
        apply Finset.sum_le_sum
        intro l _
        by_cases hjl : j ≤ l
        · exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_left (hscale l hjl) (abs_nonneg _))
        · rw [hbefore l (lt_of_not_ge hjl)]
          simp
      _ = (∑ l : Fin m, |F.coefficient r l|) * (B ^ 2 * (1 + X) ^ 2) :=
        by rw [Finset.sum_mul]
      _ ≤ S * (B ^ 2 * (1 + X) ^ 2) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hpow : 1 ≤ (1 + X) ^ 2 := one_le_pow₀ (by linarith)
  have hLr : P.referenceLog r z.re ≤ Q * (1 + X) ^ 2 := by
    rw [P.dependent_agreement r z.re hpstart hr]
    have hQcoef := le_max_right 1 (S * B ^ 2 + T.commonBound)
    have hMpow := mul_le_mul_of_nonneg_left hpow T.commonBound_positive.le
    have hQpow := mul_le_mul_of_nonneg_right hQcoef (sq_nonneg (1 + X))
    nlinarith
  have hLpos : 0 < P.referenceLog prev z.re :=
    zero_lt_one.trans (G.reference_positive sign j prev z.re hz.1)
  have hlog : Real.log (P.referenceLog prev z.re) ≤ Real.log Q + 2 * X := by
    have hl := Real.log_le_log hLpos (hprev.trans hLr)
    rw [Real.log_mul (by linarith : Q ≠ 0) (by positivity : (1 + X) ^ 2 ≠ 0),
      Real.log_pow] at hl
    have hlogX := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + X)
    norm_num at hl
    linarith
  have hE := henter i j hj z.re hcs
  have hCE := mul_le_mul_of_nonneg_left hlog hCe
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  dsimp [C, X] at *
  nlinarith [mul_nonneg hCe hlogQ, mul_nonneg (mul_nonneg hCe hlogQ) hs0]

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
