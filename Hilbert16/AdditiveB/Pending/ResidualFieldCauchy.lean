import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.AdditivePrimitives.JetCauchy
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldTaylor
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.PrimitiveModels
/-! # Cauchy bounds for the Taylor coefficients of the residual field -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem sum_le_card_mul_max {d : ℕ} (hd : 0 < d) (ν : Fin d → ℕ) :
    ∃ k : Fin d, ∑ i : Fin d, ν i ≤ d * ν k := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' hne ν
  refine ⟨k, ?_⟩
  calc ∑ i : Fin d, ν i ≤ ∑ _i : Fin d, ν k := Finset.sum_le_sum fun i _ => by
         rw [← hk]
         exact Finset.le_sup' ν (Finset.mem_univ i)
    _ = d * ν k := by simp

private theorem nat_factorial_sum_le_pow_mul_prod_factorial_aux {d : ℕ} :
    ∀ (N : ℕ) (ν : Fin d → ℕ), ∑ i : Fin d, ν i = N →
      N.factorial ≤ d ^ N * ∏ i : Fin d, (ν i).factorial := by
  intro N
  refine Nat.strong_induction_on N fun N ih ν hN => ?_
  cases N with
  | zero =>
    have hzero : ∀ i : Fin d, ν i = 0 := by
      intro i
      have : ν i ≤ ∑ j : Fin d, ν j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hprod : ∏ i : Fin d, (ν i).factorial = 1 := by
      rw [Finset.prod_congr rfl (fun i _ => by rw [hzero i, Nat.factorial_zero])]
      simp
    simp [hprod]
  | succ n =>
    have hd : 0 < d := by
      by_contra hc
      have : d = 0 := by omega
      subst this
      have : ∑ i : Fin 0, ν i = 0 := rfl
      omega
    obtain ⟨k, hk⟩ := sum_le_card_mul_max hd ν
    rw [hN] at hk
    have hpos : 0 < ν k := by
      by_contra hc
      have : ν k = 0 := by omega
      rw [this, mul_zero] at hk
      omega
    let ν' : Fin d → ℕ := Function.update ν k (ν k - 1)
    have heq : ∀ i ∈ Finset.univ.erase k, ν' i = ν i := by
      intro i hi
      have : i ≠ k := Finset.ne_of_mem_erase hi
      exact Function.update_of_ne this _ ν
    have hsum_ν' : ∑ i : Fin d, ν' i = n := by
      calc ∑ i : Fin d, ν' i = ν' k + ∑ i ∈ Finset.univ.erase k, ν' i :=
            (Finset.add_sum_erase Finset.univ ν' (Finset.mem_univ k)).symm
        _ = (ν k - 1) + ∑ i ∈ Finset.univ.erase k, ν i := by
            rw [show ν' k = ν k - 1 by simp [ν'], Finset.sum_congr rfl heq]
        _ = n := by
            have h1 := Finset.add_sum_erase Finset.univ ν (Finset.mem_univ k)
            rw [hN] at h1
            omega
    have hih := ih n (by omega) ν' hsum_ν'
    have hprod_ν' : ∏ i : Fin d, (ν' i).factorial =
        (ν k - 1).factorial * ∏ i ∈ Finset.univ.erase k, (ν i).factorial := by
      have h := (Finset.mul_prod_erase Finset.univ (fun i => (ν' i).factorial) (Finset.mem_univ k)).symm
      rw [h]
      congr 1
      · dsimp [ν']; rw [Function.update_self]
      · refine Finset.prod_congr rfl (fun i hi => ?_)
        have : i ≠ k := Finset.ne_of_mem_erase hi
        dsimp [ν']
        rw [Function.update_of_ne this]
    have hprod_ν : ∏ i : Fin d, (ν i).factorial =
        (ν k).factorial * ∏ i ∈ Finset.univ.erase k, (ν i).factorial := by
      exact (Finset.mul_prod_erase Finset.univ (fun i => (ν i).factorial) (Finset.mem_univ k)).symm
    rw [hprod_ν'] at hih
    have hrec : (n + 1).factorial = (n + 1) * n.factorial := rfl
    rw [hrec]
    have hstep1 : (n + 1) * n.factorial ≤
        (n + 1) * (d ^ n * ((ν k - 1).factorial * ∏ i ∈ Finset.univ.erase k, (ν i).factorial)) :=
      Nat.mul_le_mul_left (n + 1) hih
    have hstep2 : (n + 1) * (d ^ n * ((ν k - 1).factorial * ∏ i ∈ Finset.univ.erase k, (ν i).factorial)) =
        d ^ n * ((n + 1) * (ν k - 1).factorial) * ∏ i ∈ Finset.univ.erase k, (ν i).factorial := by
      ring
    have hstep3 : (n + 1) * (ν k - 1).factorial ≤ d * (ν k).factorial := by
      have hfac : (ν k).factorial = ν k * (ν k - 1).factorial := by
        conv_lhs => rw [show ν k = (ν k - 1) + 1 by omega]
        rw [Nat.factorial_succ, show (ν k - 1) + 1 = ν k by omega]
      calc (n + 1) * (ν k - 1).factorial ≤ (d * ν k) * (ν k - 1).factorial :=
            Nat.mul_le_mul_right _ hk
        _ = d * (ν k * (ν k - 1).factorial) := by ring
        _ = d * (ν k).factorial := by rw [← hfac]
    have hstep4 : d ^ n * ((n + 1) * (ν k - 1).factorial) * ∏ i ∈ Finset.univ.erase k, (ν i).factorial ≤
        d ^ n * (d * (ν k).factorial) * ∏ i ∈ Finset.univ.erase k, (ν i).factorial := by
      refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hstep3)
    have hstep5 : d ^ n * (d * (ν k).factorial) * ∏ i ∈ Finset.univ.erase k, (ν i).factorial =
        d ^ (n + 1) * ∏ i : Fin d, (ν i).factorial := by
      rw [hprod_ν]
      ring
    omega

private theorem nat_factorial_sum_le_pow_mul_prod_factorial {d : ℕ} (ν : Fin d → ℕ) :
    (∑ i : Fin d, ν i).factorial ≤ d ^ (∑ i : Fin d, ν i) * ∏ i : Fin d, (ν i).factorial :=
  nat_factorial_sum_le_pow_mul_prod_factorial_aux _ ν rfl

private theorem factorial_sum_le_pow_mul_prod_factorial {d : ℕ} (ν : Fin d → ℕ) :
    ((∑ i : Fin d, ν i).factorial : ℝ) ≤
      (d : ℝ) ^ (∑ i : Fin d, ν i) * ∏ i : Fin d, ((ν i).factorial : ℝ) := by
  have h := nat_factorial_sum_le_pow_mul_prod_factorial ν
  exact_mod_cast h

private theorem pow_self_le_exp_pow_mul_prod_factorial {d : ℕ} (ν : Fin d → ℕ) :
    ((∑ i : Fin d, ν i : ℕ) : ℝ) ^ (∑ i : Fin d, ν i) ≤
      (Real.exp 1 * (d : ℝ)) ^ (∑ i : Fin d, ν i) * ∏ i : Fin d, ((ν i).factorial : ℝ) := by
  let N := ∑ i : Fin d, ν i
  have h1 := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))] at h1
  have hexp : Real.exp (N : ℝ) = Real.exp 1 ^ N := by
    have : (N : ℝ) = (N : ℝ) * 1 := by ring
    rw [this, Real.exp_nat_mul]
  rw [hexp] at h1
  have h2 := factorial_sum_le_pow_mul_prod_factorial ν
  calc (N : ℝ) ^ N
      ≤ Real.exp 1 ^ N * (N.factorial : ℝ) := h1
    _ ≤ Real.exp 1 ^ N * ((d : ℝ) ^ N * ∏ i : Fin d, ((ν i).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (Real.exp 1 * (d : ℝ)) ^ N * ∏ i : Fin d, ((ν i).factorial : ℝ) := by
        rw [mul_pow, mul_assoc]

private theorem jetWord_length {s : ℕ} (ν : Fin s → ℕ) :
    ((List.finRange s).flatMap (fun i => List.replicate (ν i) i)).length = ∑ i, ν i := by
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  have h1 : (∑ i, ν i) = Multiset.sum (Multiset.map ν Finset.univ.val) := rfl
  rw [h1, Finset.val_univ_fin, Multiset.map_coe, Multiset.sum_coe]

private def diagCLM {m : ℕ} (c : ComplexSpace m) : ComplexSpace m →L[ℂ] ComplexSpace m where
  toFun y := fun i => c i * y i
  map_add' x y := by funext i; simp [mul_add]
  map_smul' a x := by funext i; dsimp; ring
  cont := by
    apply continuous_pi
    intro i
    exact continuous_const.mul (continuous_apply i)

@[simp] private theorem diagCLM_apply {m : ℕ} (c y : ComplexSpace m) :
    diagCLM c y = fun i => c i * y i := rfl

private theorem diagCLM_single {m : ℕ} (c : ComplexSpace m) (i : Fin m) :
    diagCLM c (Pi.single i 1) = c i • Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private def wordScale {m : ℕ} (c : ComplexSpace m) (word : List (Fin m)) : ℂ :=
  (word.map c).prod

private theorem jet_comp_diag {m : ℕ} {U V : Set (ComplexSpace m)} (hU : IsOpen U)
    {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f V) (c : ComplexSpace m)
    (hmaps : ∀ y ∈ U, diagCLM c y ∈ V) :
    ∀ (word : List (Fin m)) {z : ComplexSpace m}, z ∈ U →
      Elimination.complexProfileJet word (fun y => f (diagCLM c y)) z =
        wordScale c word * Elimination.complexProfileJet word f (diagCLM c z)
  | [], _, _ => by simp [wordScale, Elimination.complexProfileJet]
  | i :: word, z, hz => by
    change fderiv ℂ (Elimination.complexProfileJet word (fun y => f (diagCLM c y))) z (Pi.single i 1) =
      wordScale c (i :: word) * Elimination.complexProfileJet (i :: word) f (diagCLM c z)
    have heq : Elimination.complexProfileJet word (fun y => f (diagCLM c y)) =ᶠ[nhds z]
        fun y => wordScale c word * Elimination.complexProfileJet word f (diagCLM c y) := by
      filter_upwards [hU.mem_nhds hz] with y hy using jet_comp_diag hU hf c hmaps word hy
    rw [heq.fderiv_eq]
    have hd : DifferentiableAt ℂ (Elimination.complexProfileJet word f) (diagCLM c z) :=
      (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf word _ (hmaps z hz)).differentiableAt
    have hcomp : HasFDerivAt (fun y => Elimination.complexProfileJet word f (diagCLM c y))
        ((fderiv ℂ (Elimination.complexProfileJet word f) (diagCLM c z)).comp (diagCLM c)) z :=
      hd.hasFDerivAt.comp z (diagCLM c).hasFDerivAt
    rw [fderiv_const_mul hcomp.differentiableAt, hcomp.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, diagCLM_single,
      map_smul, smul_eq_mul, wordScale, List.map_cons, List.prod_cons]
    change wordScale c word * (c i * Elimination.complexProfileJet (i :: word) f (diagCLM c z)) =
      (c i * wordScale c word) * Elimination.complexProfileJet (i :: word) f (diagCLM c z)
    ring

private theorem analyticAt_fin_append {m a b : ℕ} {f : ComplexSpace m → ComplexSpace a}
    {g : ComplexSpace m → ComplexSpace b} {y : ComplexSpace m}
    (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y) :
    AnalyticAt ℂ (fun y => Fin.append (f y) (g y)) y := by
  rw [analyticAt_pi_iff] at hf hg ⊢
  intro k
  induction k using Fin.addCases with
  | left i =>
    simp only [Fin.append, Fin.addCases_left]
    exact hf i
  | right j =>
    simp only [Fin.append, Fin.addCases_right]
    exact hg j

private def residualScale (S : AdditiveBSpec) : ComplexSpace (S.left.count + S.right.count + 1) :=
  Fin.append
    (fun _ : Fin (S.left.count + S.right.count) => ((S.profileRadius / 2 : ℝ) : ℂ))
    (fun _ : Fin 1 => ((S.stateRadius / 2 : ℝ) : ℂ))

private def residualArg (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S)
    (y : ComplexSpace (S.left.count + S.right.count + 1)) :
    ComplexSpace (S.slow.count + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (Fin.append (Fin.append
    (fun i => lateralSlowProfiles G S.slow upper q R x.1 (Fin.castAdd 1 i))
    (fun i => y (Fin.castAdd 1 (Fin.castAdd S.right.count i))))
    (fun i => y (Fin.castAdd 1 (Fin.natAdd S.left.count i))))
    (fun _ : Fin 1 => x.2 + y (Fin.last (S.left.count + S.right.count))))
    (fun i => x.1.2.2 (Fin.natAdd (S.slow.count + 1) i))

private theorem analyticAt_residualArg (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S)
    (y : ComplexSpace (S.left.count + S.right.count + 1)) :
    AnalyticAt ℂ (residualArg G S upper q R x) y := by
  refine analyticAt_fin_append (analyticAt_fin_append (analyticAt_fin_append (analyticAt_fin_append ?_ ?_) ?_) ?_) ?_
  · exact analyticAt_const
  · rw [analyticAt_pi_iff]
    intro i
    exact (ContinuousLinearMap.proj (R := ℂ) _).analyticAt y
  · rw [analyticAt_pi_iff]
    intro i
    exact (ContinuousLinearMap.proj (R := ℂ) _).analyticAt y
  · rw [analyticAt_pi_iff]
    intro i
    exact analyticAt_const.add ((ContinuousLinearMap.proj (R := ℂ) _).analyticAt y)
  · exact analyticAt_const

private theorem continuous_residualArg (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S) :
    Continuous (residualArg G S upper q R x) :=
  continuous_iff_continuousAt.2 fun y =>
    (analyticAt_residualArg G S upper q R x y).differentiableAt.continuousAt

private def residualEmbed (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S)
    (y : ComplexSpace (S.left.count + S.right.count + 1)) :
    ComplexSpace (S.slow.count + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  residualArg G S upper q R x (diagCLM (residualScale S) y)

private theorem analyticAt_residualEmbed (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S)
    (y : ComplexSpace (S.left.count + S.right.count + 1)) :
    AnalyticAt ℂ (residualEmbed G S upper q R x) y :=
  (analyticAt_residualArg G S upper q R x (diagCLM (residualScale S) y)).comp
    ((diagCLM (residualScale S)).analyticAt y)

private theorem residualEmbed_mem_domain (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S)
    (hprof : ‖lateralSlowProfiles G S.slow upper q R x.1‖ < S.profileRadius)
    (hu : ‖x.2 - (S.stateCenter : ℂ)‖ < S.stateRadius / 2)
    (hη : ‖(fun i : Fin S.ordinaryDimension => x.1.2.2 (Fin.natAdd (S.slow.count + 1) i)) -
      complexify S.parameterCenter‖ < S.parameterRadius)
    {y : ComplexSpace (S.left.count + S.right.count + 1)}
    (hy : y ∈ Metric.closedBall 0 1) :
    residualEmbed G S upper q R x y ∈ S.field.domain := by
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  have hs_pos := S.stateRadius_positive
  have hp_pos := S.profileRadius_positive
  dsimp [residualEmbed, residualArg]
  refine S.larger_room _ _ _ _ _ ?_ ?_ ?_ ?_ hη
  · have hle : ‖fun i => lateralSlowProfiles G S.slow upper q R x.1 (Fin.castAdd 1 i)‖ ≤
        ‖lateralSlowProfiles G S.slow upper q R x.1‖ := by
      refine pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.mpr fun i => ?_
      exact norm_le_pi_norm _ (Fin.castAdd 1 i)
    exact lt_of_le_of_lt hle hprof
  · have hle : ‖fun i => diagCLM (residualScale S) y (Fin.castAdd 1 (Fin.castAdd S.right.count i))‖ ≤
        S.profileRadius / 2 := by
      refine pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun i => ?_
      simp only [diagCLM_apply]
      have hcast : residualScale S (Fin.castAdd 1 (Fin.castAdd S.right.count i)) =
          ((S.profileRadius / 2 : ℝ) : ℂ) := Fin.append_left _ _ _
      rw [hcast]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hy_i : ‖y (Fin.castAdd 1 (Fin.castAdd S.right.count i))‖ ≤ 1 :=
        (norm_le_pi_norm y _).trans hy
      calc (S.profileRadius / 2) * ‖y _‖ ≤ (S.profileRadius / 2) * 1 :=
            mul_le_mul_of_nonneg_left hy_i (by positivity)
        _ = S.profileRadius / 2 := mul_one _
    exact lt_of_le_of_lt hle (by linarith)
  · have hle : ‖fun i => diagCLM (residualScale S) y (Fin.castAdd 1 (Fin.natAdd S.left.count i))‖ ≤
        S.profileRadius / 2 := by
      refine pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun i => ?_
      simp only [diagCLM_apply]
      have hcast : residualScale S (Fin.castAdd 1 (Fin.natAdd S.left.count i)) =
          ((S.profileRadius / 2 : ℝ) : ℂ) := Fin.append_left _ _ _
      rw [hcast]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hy_i : ‖y (Fin.castAdd 1 (Fin.natAdd S.left.count i))‖ ≤ 1 :=
        (norm_le_pi_norm y _).trans hy
      calc (S.profileRadius / 2) * ‖y _‖ ≤ (S.profileRadius / 2) * 1 :=
            mul_le_mul_of_nonneg_left hy_i (by positivity)
        _ = S.profileRadius / 2 := mul_one _
    exact lt_of_le_of_lt hle (by linarith)
  · have hlast : ‖diagCLM (residualScale S) y (Fin.last (S.left.count + S.right.count))‖ ≤
        S.stateRadius / 2 := by
      simp only [diagCLM_apply]
      have hlast_eq : residualScale S (Fin.last (S.left.count + S.right.count)) =
          ((S.stateRadius / 2 : ℝ) : ℂ) := by
        change residualScale S (Fin.natAdd (S.left.count + S.right.count) (0 : Fin 1)) = _
        exact Fin.append_right _ _ (0 : Fin 1)
      rw [hlast_eq]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hy_last : ‖y (Fin.last _)‖ ≤ 1 := (norm_le_pi_norm y _).trans hy
      calc (S.stateRadius / 2) * ‖y _‖ ≤ (S.stateRadius / 2) * 1 :=
            mul_le_mul_of_nonneg_left hy_last (by positivity)
        _ = S.stateRadius / 2 := mul_one _
    have htri : ‖x.2 + diagCLM (residualScale S) y (Fin.last _) - (S.stateCenter : ℂ)‖ ≤
        ‖x.2 - (S.stateCenter : ℂ)‖ + ‖diagCLM (residualScale S) y (Fin.last _)‖ := by
      have : x.2 + diagCLM (residualScale S) y (Fin.last _) - (S.stateCenter : ℂ) =
          (x.2 - (S.stateCenter : ℂ)) + diagCLM (residualScale S) y (Fin.last _) := by ring
      rw [this]
      exact norm_add_le _ _
    exact lt_of_le_of_lt htri (by linarith)

private theorem prod_map_flatMap_replicate {α β : Type*} [CommMonoid β]
    (l : List α) (c : α → β) (ν : α → ℕ) :
    ((l.flatMap (fun i => List.replicate (ν i) i)).map c).prod =
      (l.map (fun i => (c i) ^ (ν i))).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, List.map_cons, List.prod_cons, ih]

private theorem wordScale_residualScale (S : AdditiveBSpec)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    wordScale (residualScale S)
        ((List.finRange (S.left.count + S.right.count + 1)).flatMap (fun i => List.replicate (α i) i)) =
      ((S.profileRadius / 2 : ℝ) : ℂ) ^ (∑ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i)) *
      ((S.stateRadius / 2 : ℝ) : ℂ) ^ (α (Fin.last (S.left.count + S.right.count))) := by
  dsimp [wordScale]
  rw [prod_map_flatMap_replicate, ← Fin.prod_univ_def]
  rw [Fin.prod_univ_castSucc]
  have hcast : ∀ i : Fin (S.left.count + S.right.count),
      residualScale S (Fin.castSucc i) = ((S.profileRadius / 2 : ℝ) : ℂ) := fun i => Fin.append_left _ _ i
  have hlast : residualScale S (Fin.last (S.left.count + S.right.count)) =
      ((S.stateRadius / 2 : ℝ) : ℂ) := by
    change residualScale S (Fin.natAdd (S.left.count + S.right.count) (0 : Fin 1)) = _
    exact Fin.append_right _ _ (0 : Fin 1)
  have hprod_fast : ∏ i : Fin (S.left.count + S.right.count),
      (residualScale S (Fin.castSucc i)) ^ (α (Fin.castSucc i)) =
      ((S.profileRadius / 2 : ℝ) : ℂ) ^ (∑ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i)) := by
    rw [Finset.prod_congr rfl (fun i _ => by rw [hcast i])]
    exact Finset.prod_pow_eq_pow_sum Finset.univ (fun i => α (Fin.castAdd 1 i)) _
  rw [hprod_fast, hlast]

private theorem norm_wordScale_residualScale (S : AdditiveBSpec)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    ‖wordScale (residualScale S)
        ((List.finRange (S.left.count + S.right.count + 1)).flatMap (fun i => List.replicate (α i) i))‖ =
      (S.profileRadius / 2) ^ (∑ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i)) *
      (S.stateRadius / 2) ^ (α (Fin.last (S.left.count + S.right.count))) := by
  have hp : 0 ≤ S.profileRadius / 2 := by linarith [S.profileRadius_positive]
  have hs : 0 ≤ S.stateRadius / 2 := by linarith [S.stateRadius_positive]
  rw [wordScale_residualScale, norm_mul, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hp, Complex.norm_real, Real.norm_of_nonneg hs]

private theorem norm_wordScale_pos (S : AdditiveBSpec)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    0 < ‖wordScale (residualScale S)
        ((List.finRange (S.left.count + S.right.count + 1)).flatMap (fun i => List.replicate (α i) i))‖ := by
  rw [norm_wordScale_residualScale]
  have hp : 0 < S.profileRadius / 2 := by linarith [S.profileRadius_positive]
  have hs : 0 < S.stateRadius / 2 := by linarith [S.stateRadius_positive]
  exact mul_pos (pow_pos hp _) (pow_pos hs _)

/- Proof sketch. Write `F y := additiveBFieldValue G S upper q R x (fun i => y (Fin.castAdd 1 i))
(x.2 + y (Fin.last _))` (the function in `additiveBFieldTaylor`, with `p := 0`) and rescale:
`φ y := F (D y)` with `D` multiplying the fast coordinates by `ρ/2` and the last one by `r/2`
(`ρ = S.profileRadius`, `r = S.stateRadius`). By `S.larger_room` (profiles `hprof`, fast arguments
of norm `≤ ρ/2 < ρ`, state `‖x.2 + y - c‖ < r/2 + r/2`, parameters `hη`) the closed unit ball
maps into `S.field.domain`, where `S.field.value` is analytic (`S.field.analytic`, composed
with the affine argument map, as in `Hilbert16/OneRateLayers/Pending/LayerFieldTaylorBound.lean`)
and bounded by `S.field.bound`. Then (1) the jet of `φ` along the word of `α` is the product of
the scales times the jet of `F` at `0` (induction on the word: `fderiv` of `G ∘ D` in direction
`eᵢ` is `dᵢ` times `fderiv G` at `D y` in direction `eᵢ`); (2) `norm_complexProfileJet_le` with
`δ = 1` bounds the jet of `φ` by `bound * ℓ ^ ℓ` (`ℓ = Σ α`); (3) `ℓ ^ ℓ ≤ exp ℓ * ℓ!` and
`ℓ! ≤ (L + H + 1) ^ ℓ * ∏ αᵢ!` (multinomial), as in `layerJetGrowth`
(`pow_self_le_exp_pow_mul_prod_factorial`). Dividing by `∏ αᵢ!` gives
`‖g_α‖ ≤ bound * (e (L+H+1))^ℓ (2/ρ)^{|α_fast|} (2/r)^{α_last}`, which is the majorant (its fast part
is nonzero by `hα`). -/
/-- The Taylor coefficients of the residual field at zero fast variables, with at least one
fast derivative, are bounded by the Cauchy majorant on half the fast and state boxes, at every
point whose profiles, state and parameters lie in the field's room.
Source: `06-additive.tex:365–379`. -/
theorem norm_additiveBFieldTaylor_le (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S)
    (hprof : ‖lateralSlowProfiles G S.slow upper q R x.1‖ < S.profileRadius)
    (hu : ‖x.2 - (S.stateCenter : ℂ)‖ < S.stateRadius / 2)
    (hη : ‖(fun i : Fin S.ordinaryDimension => x.1.2.2 (Fin.natAdd (S.slow.count + 1) i)) -
      complexify S.parameterCenter‖ < S.parameterRadius)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ)
    (hα : ∃ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i) ≠ 0) :
    ‖additiveBFieldTaylor G S upper q R x α‖ ≤ residualFieldMajorant S α := by
  let m := S.left.count + S.right.count + 1
  let word := (List.finRange m).flatMap (fun i => List.replicate (α i) i)
  let f : ComplexSpace m → ℂ := fun y =>
    additiveBFieldValue G S upper q R x (fun i => y (Fin.castAdd 1 i))
      (x.2 + y (Fin.last (S.left.count + S.right.count)))
  let φ : ComplexSpace m → ℂ := fun y => f (diagCLM (residualScale S) y)
  have hf_app : (fun X : ComplexSpace m => f (@Fin.append m 0 ℂ X 0)) = f := by
    funext X
    have : @Fin.append m 0 ℂ X 0 = X := by
      funext i
      exact Fin.append_left X 0 i
    rw [this]
  have hφ_eq : φ = S.field.value ∘ residualEmbed G S upper q R x := rfl
  have hφ_anal : AnalyticOnNhd ℂ φ (Metric.closedBall 0 1) := by
    intro y hy
    rw [hφ_eq]
    exact (S.field.analytic _ (residualEmbed_mem_domain G S upper q R x hprof hu hη hy)).comp
      (analyticAt_residualEmbed G S upper q R x y)
  have hφ_bound : ∀ y ∈ Metric.closedBall (0 : ComplexSpace m) 1, ‖φ y‖ ≤ S.field.bound := by
    intro y hy
    rw [hφ_eq]
    exact S.field.bounded _ (residualEmbed_mem_domain G S upper q R x hprof hu hη hy)
  have hjet := Hilbert16.AdditivePrimitives.norm_complexProfileJet_le hφ_anal zero_lt_one Subset.rfl hφ_bound word
  rw [jetWord_length α] at hjet
  rw [div_one] at hjet
  let V := (residualArg G S upper q R x) ⁻¹' S.field.domain
  have hV_open : IsOpen V := S.field.domain_open.preimage (continuous_residualArg G S upper q R x)
  have hf_anal : AnalyticOnNhd ℂ f V := by
    intro y hy
    have h1 : f = S.field.value ∘ residualArg G S upper q R x := rfl
    rw [h1]
    exact (S.field.analytic _ hy).comp (analyticAt_residualArg G S upper q R x y)
  have hmaps : ∀ y ∈ Metric.ball (0 : ComplexSpace m) 1, diagCLM (residualScale S) y ∈ V := by
    intro y hy
    have hcl : y ∈ Metric.closedBall 0 1 := Metric.ball_subset_closedBall hy
    exact residualEmbed_mem_domain G S upper q R x hprof hu hη hcl
  have h0_mem : (0 : ComplexSpace m) ∈ Metric.ball (0 : ComplexSpace m) 1 :=
    Metric.mem_ball_self zero_lt_one
  have hdiag := jet_comp_diag Metric.isOpen_ball hf_anal (residualScale S) hmaps word h0_mem
  rw [map_zero] at hdiag
  have hw_pos : 0 < ‖wordScale (residualScale S) word‖ := norm_wordScale_pos S α
  have hdiag_norm : ‖Elimination.complexProfileJet word φ 0‖ =
      ‖wordScale (residualScale S) word‖ * ‖Elimination.complexProfileJet word f 0‖ := by
    rw [hdiag, norm_mul]
  have hf_jet_norm : ‖Elimination.complexProfileJet word f 0‖ =
      ‖Elimination.complexProfileJet word φ 0‖ / ‖wordScale (residualScale S) word‖ := by
    rw [hdiag_norm, mul_div_cancel_left₀ _ hw_pos.ne']
  let N := ∑ i : Fin m, α i
  let fact := ∏ i : Fin m, ((α i).factorial : ℝ)
  have hfact_pos : 0 < fact :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos (α i))
  have hnorm_fact : ‖∏ i : Fin m, ((α i).factorial : ℂ)‖ = fact := by
    rw [norm_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact Complex.norm_natCast _
  have hpow := pow_self_le_exp_pow_mul_prod_factorial α
  have hdiv_fact : (N : ℝ) ^ N / fact ≤ (Real.exp 1 * (m : ℝ)) ^ N := by
    rw [div_le_iff₀ hfact_pos]
    exact hpow
  have hbound_pos : 0 ≤ S.field.bound := S.field.bound_positive.le
  have hjet_step : ‖Elimination.complexProfileJet word f 0‖ / fact ≤
      S.field.bound * (Real.exp 1 * (m : ℝ)) ^ N / ‖wordScale (residualScale S) word‖ := by
    rw [hf_jet_norm, div_div]
    have h1 : ‖Elimination.complexProfileJet word φ 0‖ / (‖wordScale (residualScale S) word‖ * fact) =
        (‖Elimination.complexProfileJet word φ 0‖ / fact) / ‖wordScale (residualScale S) word‖ := by
      rw [mul_comm, ← div_div]
    rw [h1]
    have h2 : ‖Elimination.complexProfileJet word φ 0‖ / fact ≤ S.field.bound * (Real.exp 1 * (m : ℝ)) ^ N := by
      calc ‖Elimination.complexProfileJet word φ 0‖ / fact
          ≤ (S.field.bound * (N : ℝ) ^ N) / fact :=
            div_le_div_of_nonneg_right hjet hfact_pos.le
        _ = S.field.bound * ((N : ℝ) ^ N / fact) := by rw [mul_div_assoc]
        _ ≤ S.field.bound * (Real.exp 1 * (m : ℝ)) ^ N :=
            mul_le_mul_of_nonneg_left hdiv_fact hbound_pos
    exact div_le_div_of_nonneg_right h2 hw_pos.le
  let s_fast := ∑ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i)
  let s_state := α (Fin.last (S.left.count + S.right.count))
  have hN_split : N = s_fast + s_state := Fin.sum_univ_castSucc α
  have hpow_add : (Real.exp 1 * (m : ℝ)) ^ N =
      (Real.exp 1 * (m : ℝ)) ^ s_fast * (Real.exp 1 * (m : ℝ)) ^ s_state := by
    rw [hN_split, pow_add]
  have h_fast_scale : (Real.exp 1 * (m : ℝ)) / (S.profileRadius / 2) =
      residualCauchyConstant S / S.profileRadius := by
    dsimp [residualCauchyConstant]
    rw [div_div_eq_mul_div]
    ring
  have h_state_scale : (Real.exp 1 * (m : ℝ)) / (S.stateRadius / 2) =
      residualCauchyConstant S / S.stateRadius := by
    dsimp [residualCauchyConstant]
    rw [div_div_eq_mul_div]
    ring
  have h_scale_comb : (Real.exp 1 * (m : ℝ)) ^ N / ‖wordScale (residualScale S) word‖ =
      (residualCauchyConstant S / S.profileRadius) ^ s_fast *
      (residualCauchyConstant S / S.stateRadius) ^ s_state := by
    rw [norm_wordScale_residualScale, hpow_add]
    rw [mul_div_mul_comm, ← div_pow, ← div_pow]
    rw [h_fast_scale, h_state_scale]
  have hnot : ¬ (∀ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i) = 0) := by
    rcases hα with ⟨i, hi⟩
    intro h_all
    exact hi (h_all i)
  have hfinal : S.field.bound * (Real.exp 1 * (m : ℝ)) ^ N / ‖wordScale (residualScale S) word‖ =
      residualFieldMajorant S α := by
    rw [mul_div_assoc, h_scale_comb]
    dsimp [residualFieldMajorant]
    rw [ite_eq_right hnot, ← mul_assoc]
  unfold additiveBFieldTaylor profileTaylorCoefficient
  rw [hf_app, norm_div, hnorm_fact]
  exact hjet_step.trans_eq hfinal

end Hilbert16.AdditiveB
