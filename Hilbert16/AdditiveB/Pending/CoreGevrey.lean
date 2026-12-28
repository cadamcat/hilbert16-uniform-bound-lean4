import Hilbert16.AdditiveA.Pending.GevreyAbsorb
import Hilbert16.AdditiveB.ComparisonDefs
import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.AdditiveB.FormalParts
import Hilbert16.AdditiveB.LateralDefs
import Hilbert16.AdditiveB.Pending.FormalArgumentsRoom
import Hilbert16.AdditiveB.Pending.PartialComparison
import Hilbert16.AdditiveB.Pending.PartialComposition
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowState
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Entry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Gevrey remainders of the actual entries at padded points -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private def residualFormalBeta2 {S : AdditiveBSpec} (F : ResidualFormalSeries S)
    (kind : Bool) (r : AdditiveBTailRequest S) (d : ℕ) (Kp : ℝ)
    (ν : Fin r.dimension → ℕ) : ℝ :=
  ∑' j : ℕ, F.formalMajorant kind r d j ν /
    ((j.factorial : ℝ) * Kp ^ (j + 1))

private lemma residualFormalBeta2_nonneg_summable {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (kind : Bool) (r : AdditiveBTailRequest S) (d : ℕ)
    {ρ Kr Kp : ℝ} (hρ : 0 < ρ) (hρF : ρ ≤ F.fastRadius)
    (hKr : 0 < Kr) (hKp : Kp = 2 * Kr)
    (hKtail : F.tailConstant kind r d ≤ Kr) :
    (∀ ν, 0 ≤ residualFormalBeta2 F kind r d Kp ν) ∧
      (∀ ν, Summable (fun j => F.formalMajorant kind r d j ν /
        ((j.factorial : ℝ) * Kp ^ (j + 1)))) ∧
      Summable (fun ν => residualFormalBeta2 F kind r d Kp ν *
        ρ ^ additiveFastDegree ν) := by
  classical
  let A : ℕ → (Fin r.dimension → ℕ) → ℝ := fun j ν =>
    F.formalMajorant kind r d j ν / ((j.factorial : ℝ) * Kp ^ (j + 1))
  let g : ℕ → (Fin r.dimension → ℕ) → ℝ := fun j ν =>
    A j ν * ρ ^ additiveFastDegree ν
  have hKp_pos : 0 < Kp := by rw [hKp]; positivity
  have hratio : Kr / Kp = (1 / 2 : ℝ) := by rw [hKp]; field_simp [hKr.ne']
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) := by
    simpa [pow_succ] using (summable_geometric_two.mul_right (1 / 2 : ℝ))
  have hden (j : ℕ) : 0 < (j.factorial : ℝ) * Kp ^ (j + 1) := by positivity
  have hratioBound (j : ℕ) :
      F.tailConstant kind r d ^ (j + 1) * (j.factorial : ℝ) /
        ((j.factorial : ℝ) * Kp ^ (j + 1)) ≤ (1 / 2 : ℝ) ^ (j + 1) := by
    calc
      _ ≤ Kr ^ (j + 1) * (j.factorial : ℝ) /
          ((j.factorial : ℝ) * Kp ^ (j + 1)) := by
        apply div_le_div_of_nonneg_right
        · exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (le_of_lt (F.tailConstant_positive kind r d)) hKtail _)
            (Nat.cast_nonneg _)
        · exact le_of_lt (hden j)
      _ = (Kr / Kp) ^ (j + 1) := by
        calc
          Kr ^ (j + 1) * (j.factorial : ℝ) /
              ((j.factorial : ℝ) * Kp ^ (j + 1)) =
            Kr ^ (j + 1) / Kp ^ (j + 1) := by
              field_simp [Nat.factorial_ne_zero, hKp_pos.ne']
          _ = (Kr / Kp) ^ (j + 1) := (div_pow Kr Kp (j + 1)).symm
      _ = (1 / 2 : ℝ) ^ (j + 1) := by rw [hratio]
  have hradius (ν : Fin r.dimension → ℕ) :
      0 < F.fastRadius ^ additiveFastDegree ν := by
    exact pow_pos F.fastRadius_positive _
  have hA_bound (j : ℕ) (ν : Fin r.dimension → ℕ) :
      A j ν ≤ ((1 / 2 : ℝ) ^ (j + 1)) /
        F.fastRadius ^ additiveFastDegree ν := by
    have hsum := F.formal_summable kind r d j
    have hterm : F.formalMajorant kind r d j ν *
        F.fastRadius ^ additiveFastDegree ν ≤
        ∑' μ, F.formalMajorant kind r d j μ *
          F.fastRadius ^ additiveFastDegree μ :=
      hsum.le_tsum ν (fun μ _ => mul_nonneg (F.formalMajorant_nonnegative kind r d j μ)
        (pow_nonneg F.fastRadius_positive.le _))
    have hmajor := (hterm.trans (F.formal_tail_gevrey kind r d j))
    have hfm : F.formalMajorant kind r d j ν ≤
        (F.tailConstant kind r d ^ (j + 1) * (j.factorial : ℝ)) /
          (F.fastRadius ^ additiveFastDegree ν) := by
      exact (le_div_iff₀ (hradius ν)).2 hmajor
    dsimp [A]
    calc
      F.formalMajorant kind r d j ν /
          ((j.factorial : ℝ) * Kp ^ (j + 1)) ≤
        ((F.tailConstant kind r d ^ (j + 1) * (j.factorial : ℝ)) /
          F.fastRadius ^ additiveFastDegree ν) /
          ((j.factorial : ℝ) * Kp ^ (j + 1)) :=
            div_le_div_of_nonneg_right hfm (le_of_lt (hden j))
      _ = (F.tailConstant kind r d ^ (j + 1) * (j.factorial : ℝ) /
          ((j.factorial : ℝ) * Kp ^ (j + 1))) /
          F.fastRadius ^ additiveFastDegree ν := by ring
      _ ≤ ((1 / 2 : ℝ) ^ (j + 1)) /
          F.fastRadius ^ additiveFastDegree ν :=
            div_le_div_of_nonneg_right (hratioBound j) (hradius ν).le
  have hA_summable (ν : Fin r.dimension → ℕ) : Summable (fun j => A j ν) := by
    have hdom : Summable (fun j : ℕ =>
        ((1 / 2 : ℝ) ^ (j + 1)) / (F.fastRadius ^ additiveFastDegree ν)) := by
      simpa [div_eq_mul_inv, mul_comm] using
        hgeom.mul_right ((F.fastRadius ^ additiveFastDegree ν)⁻¹)
    apply Summable.of_nonneg_of_le
      (fun j => div_nonneg (F.formalMajorant_nonnegative kind r d j ν)
        (by positivity [hKp_pos])) (fun j => hA_bound j ν) hdom
  have hg_summable (ν : Fin r.dimension → ℕ) : Summable (fun j => g j ν) := by
    simpa [g] using (hA_summable ν).mul_right (ρ ^ additiveFastDegree ν)
  have hBetaNonneg : ∀ ν, 0 ≤ residualFormalBeta2 F kind r d Kp ν := by
    intro ν
    apply tsum_nonneg
    intro j
    exact div_nonneg (F.formalMajorant_nonnegative kind r d j ν) (by positivity [hKp_pos])
  have hBetaWeighted (ν : Fin r.dimension → ℕ) :
      residualFormalBeta2 F kind r d Kp ν * ρ ^ additiveFastDegree ν =
        ∑' j : ℕ, g j ν := by
    have h := (hA_summable ν).tsum_mul_right (ρ ^ additiveFastDegree ν)
    simpa [residualFormalBeta2, A, g] using h.symm
  have hfiniteSeriesSummable (s : Finset (Fin r.dimension → ℕ)) :
      Summable (fun j : ℕ => ∑ ν ∈ s, g j ν) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert ν s hν ih =>
        simpa [Finset.sum_insert, hν] using (hg_summable ν).add ih
  have hfiniteBound (s : Finset (Fin r.dimension → ℕ)) :
      (∑ ν ∈ s, residualFormalBeta2 F kind r d Kp ν *
        ρ ^ additiveFastDegree ν) ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) := by
    have hcomm :
        (∑ ν ∈ s, residualFormalBeta2 F kind r d Kp ν *
          ρ ^ additiveFastDegree ν) =
        ∑' j : ℕ, ∑ ν ∈ s, g j ν := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert ν s hν ih =>
          calc
            (∑ ν' ∈ insert ν s, residualFormalBeta2 F kind r d Kp ν' *
                ρ ^ additiveFastDegree ν') =
                residualFormalBeta2 F kind r d Kp ν * ρ ^ additiveFastDegree ν +
                  ∑ ν' ∈ s, residualFormalBeta2 F kind r d Kp ν' *
                    ρ ^ additiveFastDegree ν' := by rw [Finset.sum_insert hν]
            _ = (∑' j : ℕ, g j ν) + ∑' j : ℕ, ∑ ν' ∈ s, g j ν' := by
                  rw [hBetaWeighted ν, ih]
            _ = ∑' j : ℕ, (g j ν + ∑ ν' ∈ s, g j ν') :=
                  (hg_summable ν).tsum_add (hfiniteSeriesSummable s) |>.symm
            _ = ∑' j : ℕ, ∑ ν' ∈ insert ν s, g j ν' := by
                  congr 1
                  funext j
                  rw [Finset.sum_insert hν]
    rw [hcomm]
    have hsum_j (j : ℕ) :
        (∑ ν ∈ s, g j ν) ≤ (1 / 2 : ℝ) ^ (j + 1) := by
      let den : ℝ := (j.factorial : ℝ) * Kp ^ (j + 1)
      have hden' : 0 < den := by dsimp [den]; exact hden j
      have hformal := F.formal_summable kind r d j
      have hmajor := F.formal_tail_gevrey kind r d j
      calc
        (∑ ν ∈ s, g j ν) ≤
            (∑ ν ∈ s, F.formalMajorant kind r d j ν *
              F.fastRadius ^ additiveFastDegree ν) / den := by
                calc
                  (∑ ν ∈ s, g j ν) =
                      ∑ ν ∈ s, (F.formalMajorant kind r d j ν *
                        ρ ^ additiveFastDegree ν) / den := by
                          apply Finset.sum_congr rfl
                          intro ν hν
                          dsimp [g, A, den]
                          ring
                  _ ≤ (∑ ν ∈ s, (F.formalMajorant kind r d j ν *
                        F.fastRadius ^ additiveFastDegree ν) / den) := by
                          apply Finset.sum_le_sum
                          intro ν hν
                          apply div_le_div_of_nonneg_right _ (le_of_lt hden')
                          exact mul_le_mul_of_nonneg_left
                            (pow_le_pow_left₀ hρ.le hρF _)
                            (F.formalMajorant_nonnegative kind r d j ν)
                  _ = (∑ ν ∈ s, F.formalMajorant kind r d j ν *
                        F.fastRadius ^ additiveFastDegree ν) / den := by
                          rw [Finset.sum_div]
        _ ≤ (∑' ν, F.formalMajorant kind r d j ν *
              F.fastRadius ^ additiveFastDegree ν) / den := by
                apply div_le_div_of_nonneg_right _ (le_of_lt hden')
                exact hformal.sum_le_tsum s (fun ν hν => mul_nonneg
                  (F.formalMajorant_nonnegative kind r d j ν)
                  (pow_nonneg F.fastRadius_positive.le _))
        _ ≤ (F.tailConstant kind r d ^ (j + 1) * (j.factorial : ℝ)) / den :=
              div_le_div_of_nonneg_right hmajor (le_of_lt hden')
        _ ≤ (1 / 2 : ℝ) ^ (j + 1) := by
              simpa [den] using hratioBound j
    have hsumSummable : Summable (fun j : ℕ => ∑ ν ∈ s, g j ν) := by
      apply Summable.of_nonneg_of_le
        (fun j => Finset.sum_nonneg fun ν hν => mul_nonneg
          (div_nonneg (F.formalMajorant_nonnegative kind r d j ν) (by positivity [hKp_pos]))
          (pow_nonneg hρ.le _))
        hsum_j hgeom
    exact hsumSummable.tsum_le_tsum hsum_j hgeom
  have hsumBound : ∀ s : Finset (Fin r.dimension → ℕ),
      (∑ ν ∈ s, residualFormalBeta2 F kind r d Kp ν *
        ρ ^ additiveFastDegree ν) ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) :=
    hfiniteBound
  exact ⟨hBetaNonneg,
    (fun ν => hA_summable ν),
    summable_of_sum_le (fun ν => mul_nonneg (hBetaNonneg ν) (pow_nonneg hρ.le _))
      hsumBound⟩

private lemma factorial_le_base_pow_sub (J j : ℕ) (hJj : J ≤ j) :
    (j.factorial : ℝ) ≤ (J.factorial : ℝ) * (j : ℝ) ^ (j - J) := by
  let k := j - J
  have hj : J + k = j := by simp [k, Nat.add_sub_of_le hJj]
  have haux : ∀ k : ℕ, (J + k).factorial ≤ J.factorial * (J + k) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k hk =>
        have hstep : (J + (k + 1) : ℕ) = (J + k) + 1 := by omega
        rw [hstep, Nat.factorial_succ]
        calc
          (J + k + 1) * (J + k).factorial ≤
              (J + k + 1) * (J.factorial * (J + k) ^ k) :=
            Nat.mul_le_mul_left _ hk
          _ ≤ (J + k + 1) * (J.factorial * (J + k + 1) ^ k) := by
            exact Nat.mul_le_mul_left _ <| Nat.mul_le_mul_left _ <|
              Nat.pow_le_pow_left (Nat.le_succ (J + k)) k
          _ = J.factorial * (J + k + 1) ^ (k + 1) := by
            rw [pow_succ]
            ring
  have hnat := haux k
  have hnat' : j.factorial ≤ J.factorial * j ^ (j - J) := by simpa [hj, k] using hnat
  exact_mod_cast hnat'

private lemma inverse_pow_le_factorial_ratio {J j : ℕ} (hJj : J ≤ j)
    {x K : ℝ} (hx : 0 < x) (hK : 0 < K) (hKj : K * j ≤ x) :
    (x⁻¹) ^ j ≤ ((J.factorial : ℝ) / ((j.factorial : ℝ) * K ^ (j - J))) *
      (x⁻¹) ^ J := by
  let n := j - J
  have hj : J + n = j := by simp [n, Nat.add_sub_of_le hJj]
  have hfac := factorial_le_base_pow_sub J j hJj
  have hpow : (K * (j : ℝ)) ^ n ≤ x ^ n :=
    pow_le_pow_left₀ (mul_nonneg hK.le (Nat.cast_nonneg _)) hKj n
  have hden : (j.factorial : ℝ) * K ^ n ≤
      (J.factorial : ℝ) * x ^ n := by
    calc
      (j.factorial : ℝ) * K ^ n ≤
          ((J.factorial : ℝ) * (j : ℝ) ^ n) * K ^ n :=
        mul_le_mul_of_nonneg_right hfac (pow_nonneg hK.le _)
      _ = (J.factorial : ℝ) * (K * (j : ℝ)) ^ n := by
        rw [mul_pow]
        ring
      _ ≤ (J.factorial : ℝ) * x ^ n :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  have hxpow : 0 < x ^ n := pow_pos hx n
  have hdenpos : 0 < (j.factorial : ℝ) * K ^ n := by positivity
  have hrecip : (x⁻¹) ^ n ≤
      (J.factorial : ℝ) / ((j.factorial : ℝ) * K ^ n) := by
    rw [inv_pow, inv_eq_one_div]
    exact (div_le_div_iff₀ hxpow hdenpos).2 (by nlinarith [hden])
  calc
    (x⁻¹) ^ j = (x⁻¹) ^ (J + n) := by rw [hj]
    _ = (x⁻¹) ^ J * (x⁻¹) ^ n := by rw [pow_add]
    _ ≤ (x⁻¹) ^ J *
        ((J.factorial : ℝ) / ((j.factorial : ℝ) * K ^ n)) :=
      mul_le_mul_of_nonneg_left hrecip (pow_nonneg (inv_nonneg.mpr hx.le) _)
    _ = ((J.factorial : ℝ) / ((j.factorial : ℝ) * K ^ (j - J))) *
        (x⁻¹) ^ J := by dsimp [n]; ring

private lemma formal_tail_factor_identity {J j : ℕ} (hJj : J ≤ j)
    {A K y : ℝ} (hK : 0 < K) :
    A * (((J.factorial : ℝ) / ((j.factorial : ℝ) * K ^ (j - J))) * y) =
      (A / ((j.factorial : ℝ) * K ^ (j + 1))) *
        (K ^ (J + 1) * (J.factorial : ℝ) * y) := by
  have hexp : (J + 1) + (j - J) = j + 1 := by omega
  have hfacJ : (J.factorial : ℝ) ≠ 0 := by positivity
  have hfacj : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hfacJ, hfacj, hK.ne']
  calc
    A * y * K ^ (j + 1) = A * y * K ^ ((j - J) + (J + 1)) := by
      congr 2
      omega
    _ = A * y * (K ^ (j - J) * K ^ (J + 1)) := by rw [pow_add]
    _ = A * K ^ (j - J) * y * K ^ (J + 1) := by ring

private lemma residualPartialFamily_state_deriv_eq {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (c : AdditiveBFormalArray S)
    (kind : Bool) (J : ℕ) (upper : Bool) (q R : ℝ) (μ : AdditiveFastIndex S)
    (z w : ℂ) (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (u : ℂ) (d : ℕ)
    (hc : ∀ j ∈ Finset.range J, ContDiffAt ℂ d
      (fun v => c kind μ j
        (additiveBFormalArguments T.geometry S upper q R ((z, w, a), v))) u) :
    iteratedDeriv d
        (fun v => residualPartialFamily T c kind J upper q R μ ((z, w, a), v)) u =
      additiveBSlowPartial T c ⟨kind, μ, d⟩ J upper q R ((z, w, a), u) := by
  classical
  let X := additiveBFormalArguments T.geometry S upper q R ((z, w, a), u)
  have hX (v : ℂ) :
      additiveBFormalArguments T.geometry S upper q R ((z, w, a), v) =
        additiveBSlowState S X v := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro i
      simp [X, additiveBFormalArguments, additiveBSlowState]
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro i
        simp [X, additiveBFormalArguments, additiveBSlowState]
      · intro i
        simp [X, additiveBFormalArguments, additiveBSlowState]
  have hcoord : X (Fin.natAdd (S.slow.count + 1)
      (Fin.castAdd S.ordinaryDimension (0 : Fin 1))) = u := by
    simp [X, additiveBFormalArguments]
  have hentry (j : ℕ) :
      iteratedDeriv d
          (fun v => c kind μ j
            (additiveBFormalArguments T.geometry S upper q R ((z, w, a), v))) u =
        additiveBFormalEntry c ⟨kind, μ, d⟩ j X := by
    have hfun :
        (fun v => c kind μ j
          (additiveBFormalArguments T.geometry S upper q R ((z, w, a), v))) =
        (fun v => c kind μ j (additiveBSlowState S X v)) := by
      funext v
      rw [hX]
    rw [hfun]
    simp [additiveBFormalEntry, X, hcoord]
  have hcTerm (j : ℕ) (hj : j ∈ Finset.range J) :
      ContDiffAt ℂ d
        (fun v => Complex.exp (-T.geometry.logarithm upper q R w) ^ j *
          c kind μ j
            (additiveBFormalArguments T.geometry S upper q R ((z, w, a), v))) u := by
    exact (contDiffAt_const.mul (hc j hj))
  change iteratedDeriv d
      (fun v => ∑ j ∈ Finset.range J,
        Complex.exp (-T.geometry.logarithm upper q R w) ^ j *
          c kind μ j (additiveBFormalArguments T.geometry S upper q R ((z, w, a), v))) u =
    ∑ j ∈ Finset.range J,
      Complex.exp (-T.geometry.logarithm upper q R w) ^ j *
        additiveBFormalEntry c ⟨kind, μ, d⟩ j X
  rw [iteratedDeriv_fun_sum hcTerm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [iteratedDeriv_const_mul_field, hentry]

private lemma additiveBFormalEntry_zero_eq {S : AdditiveBSpec}
    (c : AdditiveBFormalArray S) (kind : Bool) (μ : AdditiveFastIndex S)
    (j : ℕ) (x : AdditiveBSlowArguments S) :
    additiveBFormalEntry c ⟨kind, μ, 0⟩ j x = c kind μ j x := by
  simp only [additiveBFormalEntry, iteratedDeriv_zero]
  have hstate : additiveBSlowState S x
      (x (Fin.natAdd (S.slow.count + 1)
        (Fin.castAdd S.ordinaryDimension (0 : Fin 1)))) = x := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro i
      simp [additiveBSlowState]
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        simp [additiveBSlowState]
      · intro i
        simp [additiveBSlowState]
  rw [hstate]

private lemma analyticAt_additiveBFormalArguments_state {S : AdditiveBSpec}
    (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) (z w : ℂ)
    (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (u : ℂ) :
    AnalyticAt ℂ
      (fun v => additiveBFormalArguments G S upper q R ((z, w, a), v)) u := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro i
    simp only [additiveBFormalArguments, Fin.append_left]
    exact analyticAt_const
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro i
      simp only [additiveBFormalArguments, Fin.append_right, Fin.append_left]
      exact analyticAt_id
    · intro i
      simp only [additiveBFormalArguments, Fin.append_right, Fin.append_right]
      exact analyticAt_const

/- Proof sketch. Let `x := additiveBSlowPoint S z w a = ((z, w, a'), u)` (`a'` the profile and
ordinary slots of `a`, `u` its state slot, `‖u - center‖ < ro / 8`, `ro := min T.stateRadius
F.ordinaryRadius`). Entry level = state derivative of the coefficient level:
`T.entry ⟨kind, μ, d⟩ … x = iteratedDeriv d (fun v => residualCoefficientOf T kind … μ (x.1, v)) u` and
`additiveBSlowPartial T c ⟨kind, μ, d⟩ J … x = iteratedDeriv d (fun v => residualPartialFamily T c
kind J … μ (x.1, v)) u` (`additiveBFormalArguments … (x.1, v) = additiveBSlowState S X v`, the sum is
finite and analytic in `v`). Let `K_r := max (F.tailConstant kind r d) 1` and take `W₁ c₁ M` from `residual_partial_comparison`
(kind, r, `Wlow := 4 K_r`).
(a) `‖w‖ ≥ W₁ ≥ 4 K_r`: split `T - P_J = (T - P_{J*}) + (P_{J*} - P_J)`,
`J* := residualOptimalOrder W₁ w ≥ J` (`J ≤ cc ‖w‖ ≤ ‖w‖ / (2 W₁)` forces `J ≤ J*`). First part:
Cauchy in the state on the circle of radius `ro / 8` (inside `ro / 4`): `≤ d! (8 / ro)^d M ν
exp (-(c₁ ‖w‖))`, and `exp (-(c₁ ‖w‖)) ≤ K_a^(J+1) J! ‖w‖^(-J)` for `J ≤ c_a ‖w‖`
(`Hilbert16.AdditiveA.exp_le_gevrey_of_le`). Second part: `Σ_{J ≤ j < J*} ‖w‖^(-j) fm_j ν`
(`F.formal_majorizes`, lateral arguments in the `4`-fold box by `residual_formal_arguments_mem`,
`|exp (-L w)| = ‖w‖⁻¹`); since `‖w‖ ≥ W₁ J* ≥ 2 K' j` for `j < J*` and `j! / J! ≤ j^(j-J)`, each term
is `≤ (fm_j ν / (j! K'^(j+1))) K'^(J+1) J! ‖w‖^(-J)` with `K' := 2 K_r`, and
`β₂ ν := Σ_j fm_j ν / (j! K'^(j+1))` is summable on `F.fastRadius` (`F.formal_tail_gevrey`:
`Σ_j (K_r / K')^(j+1) < ∞`).
(b) `‖w‖ < W₁`: then `J < cc W₁`; `‖T.entry‖ ≤ d! (2 / ro)^d T.majorant` (Cauchy, `T.majorizes`) and
`‖P_J‖ ≤ Σ_{j < cc W₁} (2 / obstacle)^j fm_j ν` (`‖w‖ ≥ obstacle q / 2 ≥ obstacle / 2` on the polygon);
with `‖w‖^(-J) ≥ W₁^(-J)` both are `≤ β₃ ν K₁^(J+1) J! ‖w‖^(-J)` for `K₁ ≥ W₁ (2 / obstacle)`.
Take `β := d! (8 / ro)^d M + β₂ + β₃`, `K₁ := max K_a (max K' (W₁ (2 / obstacle) + 1))`,
`cc := min c_a (1 / (2 W₁))`; summability on `min T.fastRadius F.fastRadius / 2` from the pieces. -/
/-- For each kind, fixed-side request and state order, the actual entries at padded points differ
from the slow partial sums of order `J ≤ cc ‖w‖` of the formal series by
`β ν K₁^(J+1) J! ‖w‖^(-J)`, with `β` summable on half the smaller fast radius, for amplitudes in a
formal fraction of the transformation's box. Source: `06-additive.tex:562–694`. -/
theorem residual_core_gevrey {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    (hFρ : 8 * F.profileRadius ≤ min S.profileRadius (1 / 2))
    (hFo : 8 * F.ordinaryRadius ≤ min S.parameterRadius S.stateRadius)
    (kind : Bool) (r : AdditiveBTailRequest S) (d : ℕ) {ρa ηa : ℝ} (hρa : 0 < ρa)
    (hρaT : ρa ≤ T.profileRadius)
    (hρaF : ρa * min S.profileRadius (1 / 4) < 2 * F.profileRadius * T.profileRadius)
    (hηa : 0 < ηa) (hηaT : ηa ≤ T.parameterRadius) (hηaF : ηa ≤ F.ordinaryRadius) :
    ∃ (K₁ cc : ℝ) (β : (Fin r.dimension → ℕ) → ℝ), 1 ≤ K₁ ∧ 0 < cc ∧ (∀ ν, 0 ≤ β ν) ∧
      Summable (fun ν => β ν * (min T.fastRadius F.fastRadius / 2) ^ additiveFastDegree ν) ∧
      ∀ (upper : Bool) (q R : ℝ), T.geometry.threshold < q → 4 * q < R →
      ∀ (z w : ℂ) (a : AdditiveBSlowArguments S) (J : ℕ),
      z ∈ T.geometry.innerRoom upper q R →
      Metric.ball w (min (T.geometry.padding / 2) (1 / 2) * ‖w‖) ⊆
        additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle T.geometry.tilt
          q R upper →
      a ∈ radialProfileBox S.slow (additiveBSlowCenter S) ρa
        (min ηa (min T.stateRadius F.ordinaryRadius / 8)) R →
      1 ≤ J → (J : ℝ) ≤ cc * ‖w‖ → ∀ ν,
        ‖T.entry ⟨kind, r.index ν, d⟩ upper q R (additiveBSlowPoint S z w a) -
            additiveBSlowPartial T (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩ J upper q R
              (additiveBSlowPoint S z w a)‖ ≤
              β ν * (K₁ ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ))) := by
  classical
  let ro : ℝ := min T.stateRadius F.ordinaryRadius
  have hro : 0 < ro := lt_min T.stateRadius_positive F.ordinaryRadius_positive
  have hroT : ro ≤ T.stateRadius := min_le_left _ _
  have hroF : ro ≤ F.ordinaryRadius := min_le_right _ _
  let ρ₀ : ℝ := min T.fastRadius F.fastRadius / 2
  have hρ₀ : 0 < ρ₀ := by
    dsimp [ρ₀]
    exact div_pos (lt_min T.fastRadius_positive F.fastRadius_positive) (by norm_num)
  have hρ₀F : ρ₀ ≤ F.fastRadius := by
    dsimp [ρ₀]
    have hmin : 0 ≤ min T.fastRadius F.fastRadius :=
      (le_of_lt (lt_min T.fastRadius_positive F.fastRadius_positive))
    have hhalf : min T.fastRadius F.fastRadius / 2 ≤ min T.fastRadius F.fastRadius := by
      nlinarith
    exact hhalf.trans (min_le_right _ _)
  let Kᵣ : ℝ := max 1 (F.tailConstant kind r d)
  have hKᵣ : 0 < Kᵣ := by dsimp [Kᵣ]; positivity
  have hKᵣone : 1 ≤ Kᵣ := le_max_left _ _
  have hKᵣtail : F.tailConstant kind r d ≤ Kᵣ := le_max_right _ _
  let K' : ℝ := 2 * Kᵣ
  have hK' : K' = 2 * Kᵣ := rfl
  have hK'pos : 0 < K' := by rw [hK']; positivity
  obtain ⟨W₁, c, M, hW₁, hWlow, hc, hM, hMsum, hcompare⟩ :=
    residual_partial_comparison T F hF hFρ hFo kind r hρa hρaT hρaF
      hηa hηaT hηaF (4 * Kᵣ)
  have hW₁pos : 0 < W₁ := lt_of_lt_of_le (by positivity : 0 < 4 * Kᵣ) hWlow
  have hW₁largeK : 4 * Kᵣ ≤ W₁ := hWlow
  obtain ⟨cₐ, Kₐ, hcₐ, hKₐ, hexpGev⟩ :=
    Hilbert16.AdditiveA.exp_le_gevrey_of_le (b := c) hc
  let cc : ℝ := min cₐ (1 / (2 * W₁))
  have hcc : 0 < cc := by
    dsimp [cc]
    exact lt_min hcₐ (by positivity)
  have hccA : cc ≤ cₐ := min_le_left _ _
  have hccW : cc ≤ 1 / (2 * W₁) := min_le_right _ _
  let K₁ : ℝ := max 1 (max Kₐ K')
  have hK₁ : 1 ≤ K₁ := le_max_left _ _
  have hK₁A : Kₐ ≤ K₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hK₁' : K' ≤ K₁ := (le_max_right _ _).trans (le_max_right _ _)
  let Cder : ℝ := (d.factorial : ℝ) * (8 / ro) ^ d
  have hCder : 0 ≤ Cder := by dsimp [Cder]; positivity
  have hβ₂spec := residualFormalBeta2_nonneg_summable F kind r d
    hρ₀ hρ₀F hKᵣ hK' hKᵣtail
  rcases hβ₂spec with ⟨hβ₂nonneg, hβ₂series, hβ₂sum⟩
  let β : (Fin r.dimension → ℕ) → ℝ := fun ν => Cder * M ν +
    residualFormalBeta2 F kind r d K' ν
  have hβnonneg : ∀ ν, 0 ≤ β ν := by
    intro ν
    exact add_nonneg (mul_nonneg hCder (hM ν)) (hβ₂nonneg ν)
  have hβsum : Summable (fun ν => β ν * ρ₀ ^ additiveFastDegree ν) := by
    have hMscaled : Summable (fun ν => Cder * M ν *
        ρ₀ ^ additiveFastDegree ν) := by
      simpa [mul_assoc] using hMsum.mul_left Cder
    have hsum := hMscaled.add hβ₂sum
    exact hsum.congr (fun ν => by dsimp [β]; ring)
  refine ⟨K₁, cc, β, hK₁, hcc, hβnonneg, hβsum, ?_⟩
  intro upper q R hq hR z w a J hz hball ha hJ hJcc ν
  have hJone : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hwpos : 0 < ‖w‖ := by
    by_contra hn
    have hwzero : ‖w‖ = 0 := le_antisymm (le_of_not_gt hn) (norm_nonneg _)
    rw [hwzero, mul_zero] at hJcc
    linarith
  have hwlarge : W₁ ≤ ‖w‖ := by
    by_contra hn
    have hwlt : ‖w‖ < W₁ := lt_of_not_ge hn
    have hsmallStrict : (J : ℝ) < 1 / 2 := by
      calc
        (J : ℝ) ≤ cc * ‖w‖ := hJcc
        _ ≤ (1 / (2 * W₁)) * ‖w‖ :=
          mul_le_mul_of_nonneg_right hccW (norm_nonneg _)
        _ < 1 / 2 := by
          have hden : 0 < 2 * W₁ := by positivity
          rw [one_div_mul_eq_div]
          exact (div_lt_iff₀ hden).2 (by nlinarith)
    have hsmall : (J : ℝ) ≤ 1 / 2 := hsmallStrict.le
    linarith
  let η₀ : ℝ := min ηa (ro / 8)
  have hη₀a : η₀ ≤ ηa := min_le_left _ _
  have hη₀ro8 : η₀ ≤ ro / 8 := min_le_right _ _
  have hη₀ro4 : η₀ ≤ ro / 4 := by linarith
  let ordinary : ComplexSpace (1 + S.ordinaryDimension) := fun i =>
    a (Fin.natAdd (S.slow.count + 1) i)
  let ap : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
    Fin.append (fun i => a (Fin.castAdd (1 + S.ordinaryDimension) i))
      (fun i => ordinary (Fin.natAdd 1 i))
  let u₀ : ℂ := a (Fin.natAdd (S.slow.count + 1)
    (Fin.castAdd S.ordinaryDimension (0 : Fin 1)))
  have haProfile :
      ‖fun i : Fin (S.slow.count + 1) => ap (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ < ρa := by
    simpa [ap, radialProfileBox] using ha.1
  have hOrdBox : ‖ordinary - additiveBSlowCenter S‖ < η₀ := by
    simpa [ordinary, radialProfileBox, η₀, ro] using ha.2
  have hparamsBound :
      ‖(fun i : Fin S.ordinaryDimension => ap (Fin.natAdd (S.slow.count + 1) i)) -
          complexify S.parameterCenter‖ ≤ ‖ordinary - additiveBSlowCenter S‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    have hi := norm_le_pi_norm (ordinary - additiveBSlowCenter S)
      (Fin.natAdd 1 i)
    simpa [ap, ordinary, additiveBSlowCenter] using hi
  have haAp : ap ∈ radialProfileBox S.slow (complexify S.parameterCenter) ρa ηa R := by
    change _ < ρa ∧ _ < ηa
    refine ⟨haProfile, ?_⟩
    exact hparamsBound.trans_lt (hOrdBox.trans_le hη₀a)
  have hstateSmall : ‖u₀ - (S.stateCenter : ℂ)‖ < η₀ := by
    have hi := norm_le_pi_norm (ordinary - additiveBSlowCenter S)
      (Fin.castAdd S.ordinaryDimension (0 : Fin 1))
    have hi' : ‖u₀ - (S.stateCenter : ℂ)‖ ≤
        ‖ordinary - additiveBSlowCenter S‖ := by
      simpa [ordinary, u₀, additiveBSlowCenter] using hi
    exact hi'.trans_lt hOrdBox
  have hpoint : additiveBSlowPoint S z w a = ((z, w, ap), u₀) := by
    simp [additiveBSlowPoint, ap, ordinary, u₀]
  let Jstar : ℕ := residualOptimalOrder W₁ w
  have hJhalf : (J : ℝ) ≤ ‖w‖ / (2 * W₁) := by
    calc
      (J : ℝ) ≤ cc * ‖w‖ := hJcc
      _ ≤ (1 / (2 * W₁)) * ‖w‖ :=
        mul_le_mul_of_nonneg_right hccW (norm_nonneg _)
      _ = ‖w‖ / (2 * W₁) := by ring
  have hJratio : (J : ℝ) ≤ ‖w‖ / W₁ := by
    apply hJhalf.trans
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * W₁) hW₁pos).2
    nlinarith [norm_nonneg w]
  have hJle : J ≤ Jstar := by
    dsimp [Jstar, residualOptimalOrder]
    exact Nat.le_floor hJratio
  have hJstarle : (Jstar : ℝ) ≤ ‖w‖ / W₁ := by
    dsimp [Jstar, residualOptimalOrder]
    exact Nat.floor_le (div_nonneg (norm_nonneg w) hW₁pos.le)
  have hW₁Jstar : (Jstar : ℝ) * W₁ ≤ ‖w‖ :=
    (le_div_iff₀ hW₁pos).1 hJstarle
  have hK'leW₁ : K' ≤ W₁ := by
    have h := hW₁largeK
    dsimp [K', Kᵣ] at h ⊢
    nlinarith
  have hpolyFactor :
      0 < min (T.geometry.padding / 2) (1 / 2 : ℝ) := by
    apply lt_min
    · exact div_pos T.geometry.padding_positive (by norm_num)
    · norm_num
  have hpoly : w ∈ additivePolygon T.geometry.factor T.geometry.slope
      T.geometry.obstacle T.geometry.tilt q R upper := by
    apply hball
    exact Metric.mem_ball_self (mul_pos hpolyFactor hwpos)
  have hWdomain : w ∈ T.geometry.domain upper q R := Or.inl (Or.inl hpoly)
  have hη₀T : η₀ ≤ T.parameterRadius := hη₀a.trans hηaT
  have haApT : ap ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      T.profileRadius T.parameterRadius R := by
    change _ < T.profileRadius ∧ _ < T.parameterRadius
    refine ⟨haProfile.trans_le hρaT, ?_⟩
    exact hparamsBound.trans_lt (hOrdBox.trans_le hη₀T)
  have haApSmall : ap ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      ρa η₀ R := by
    change _ < ρa ∧ _ < η₀
    exact ⟨haProfile, hparamsBound.trans_lt hOrdBox⟩
  let U : Set ℂ := Metric.ball (S.stateCenter : ℂ) (ro / 4)
  have hro4T : ro / 4 ≤ T.stateRadius := by
    have hro4 : ro / 4 ≤ ro := by
      calc
        ro / 4 = (1 / 4 : ℝ) * ro := by ring
        _ ≤ 1 * ro := mul_le_mul_of_nonneg_right (by norm_num) hro.le
        _ = ro := by ring
    exact hro4.trans hroT
  have hpointDomain (v : ℂ) (hv : v ∈ U) :
      ((z, w, ap), v) ∈ additiveBParameterDomain T.geometry S
        T.profileRadius T.parameterRadius T.stateRadius upper q R := by
    refine ⟨hz, hWdomain, haApT, ?_⟩
    have hv' : ‖v - (S.stateCenter : ℂ)‖ < ro / 4 := by
      simpa [U, dist_eq_norm] using hv
    exact hv'.trans_le hro4T
  have hformalRoom (v : ℂ) (hv : v ∈ U) :
      additiveBFormalArguments T.geometry S upper q R ((z, w, ap), v) ∈
        additiveBFormalBox S (2 * F.profileRadius) (ro / 4) := by
    have hv' : ‖v - (S.stateCenter : ℂ)‖ < ro / 4 := by
      simpa [U, dist_eq_norm] using hv
    exact residual_formal_arguments_mem T hq hR hρa hρaT hη₀T hro4T
      hρaF hη₀ro4 le_rfl hz hWdomain haApSmall hv'
  have hformalBoxF (v : ℂ) (hv : v ∈ U) :
      additiveBFormalArguments T.geometry S upper q R ((z, w, ap), v) ∈
        additiveBFormalBox S (4 * F.profileRadius) (4 * F.ordinaryRadius) := by
    rcases hformalRoom v hv with ⟨hp, ho⟩
    constructor
    · exact hp.trans_le
        (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4)
          F.profileRadius_positive.le)
    · have hroQuarter : ro / 4 ≤ F.ordinaryRadius / 4 :=
        div_le_div_of_nonneg_right hroF (by norm_num)
      have hquarter : F.ordinaryRadius / 4 ≤ 4 * F.ordinaryRadius := by
        calc
          F.ordinaryRadius / 4 = F.ordinaryRadius * (1 / 4 : ℝ) := by ring
          _ ≤ F.ordinaryRadius * 4 :=
            mul_le_mul_of_nonneg_left (by norm_num) F.ordinaryRadius_positive.le
          _ = 4 * F.ordinaryRadius := by ring
      exact ho.trans_le (hroQuarter.trans hquarter)
  let actualFun : ℂ → ℂ := fun v =>
    residualCoefficientOf T kind upper q R (r.index ν) ((z, w, ap), v)
  let partialFun : ℂ → ℂ := fun v =>
    residualPartialFamily T (residualFormalCoeffs S) kind Jstar upper q R
      (r.index ν) ((z, w, ap), v)
  have hactualAnalytic (v : ℂ) (hv : v ∈ U) : AnalyticAt ℂ actualFun v := by
    let Amap : ℂ → AdditiveBPoint S := fun s => ((z, w, ap), s)
    have hmap : AnalyticAt ℂ Amap v := by
      change AnalyticAt ℂ (fun s => ((z, w, ap), s)) v
      exact analyticAt_const.prod analyticAt_id
    by_cases hk : kind
    · have hT := T.transform_analytic upper q R (r.index ν) hq hR
      have hAt := hT ((z, w, ap), v) (hpointDomain v hv)
      simpa [actualFun, residualCoefficientOf, Amap, Function.comp_def, hk] using
        hAt.comp hmap
    · have hT := T.drift_analytic upper q R (r.index ν) hq hR
      have hAt := hT ((z, w, ap), v) (hpointDomain v hv)
      simpa [actualFun, residualCoefficientOf, Amap, Function.comp_def, hk] using
        hAt.comp hmap
  have hcoeffEq (j : ℕ) : residualFormalCoeffs S kind (r.index ν) j =
      F.coefficient kind (r.index ν) j := by
    exact congrArg (fun f : AdditiveBFormalArray S => f kind (r.index ν) j) hF.symm
  have hformalCoeffAnalytic (j : ℕ) (hj : j < Jstar) (v : ℂ) (hv : v ∈ U) :
      AnalyticAt ℂ
        (fun s => F.coefficient kind (r.index ν) j
          (additiveBFormalArguments T.geometry S upper q R ((z, w, ap), s))) v := by
    let Xv := additiveBFormalArguments T.geometry S upper q R ((z, w, ap), v)
    have hAt := F.analytic ⟨kind, r.index ν, 0⟩ j Xv (hformalBoxF v hv)
    have hmap := analyticAt_additiveBFormalArguments_state
      T.geometry upper q R z w ap v
    have heq : (fun s => F.coefficient kind (r.index ν) j
        (additiveBFormalArguments T.geometry S upper q R ((z, w, ap), s))) =
        (fun s => additiveBFormalEntry F.coefficient ⟨kind, r.index ν, 0⟩ j
          (additiveBFormalArguments T.geometry S upper q R ((z, w, ap), s))) := by
      funext s
      exact (additiveBFormalEntry_zero_eq F.coefficient kind (r.index ν) j
        (additiveBFormalArguments T.geometry S upper q R ((z, w, ap), s))).symm
    have hcomp := hAt.comp hmap
    exact hcomp.congr (Filter.Eventually.of_forall fun s => (congrFun heq s).symm)
  have hpartialEq : partialFun = fun v =>
      residualPartialFamily T F.coefficient kind Jstar upper q R
        (r.index ν) ((z, w, ap), v) := by
    funext v
    unfold partialFun residualPartialFamily
    apply Finset.sum_congr rfl
    intro j hj
    rw [← hcoeffEq j]
  have hpartialAnalytic (v : ℂ) (hv : v ∈ U) : AnalyticAt ℂ partialFun v := by
    rw [hpartialEq]
    unfold residualPartialFamily
    simp only [Prod.fst, Prod.snd]
    apply Finset.analyticAt_fun_sum
    intro j hj
    exact (analyticAt_const).mul
      (hformalCoeffAnalytic j (Finset.mem_range.mp hj) v hv)
  let G : ℂ → ℂ := fun v => actualFun v - partialFun v
  have hUopen : IsOpen U := by simp [U]
  have hdiff : DifferentiableOn ℂ G U := by
    intro v hv
    exact ((hactualAnalytic v hv).sub (hpartialAnalytic v hv)).differentiableAt.differentiableWithinAt
  have hu₀Radius : ‖u₀ - (S.stateCenter : ℂ)‖ < ro / 8 :=
    hstateSmall.trans_le hη₀ro8
  have hu₀U : u₀ ∈ U := by
    have hquarter : ro / 8 < ro / 4 := by
      have hpos : 0 < ro / 8 := div_pos hro (by norm_num)
      linarith
    have hdist8 : dist u₀ (S.stateCenter : ℂ) < ro / 8 := by
      simpa [dist_eq_norm] using hu₀Radius
    have hdist : dist u₀ (S.stateCenter : ℂ) < ro / 4 := hdist8.trans hquarter
    simpa [U] using hdist
  let δ : ℝ := ro / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hclosed : Metric.closedBall u₀ δ ⊆ U := by
    intro v hv
    have hvDist : dist v u₀ ≤ δ := Metric.mem_closedBall.mp hv
    have huDist : dist u₀ (S.stateCenter : ℂ) < ro / 8 := by
      simpa [dist_eq_norm] using hu₀Radius
    apply Metric.mem_ball.mpr
    calc
      dist v (S.stateCenter : ℂ) ≤ dist v u₀ + dist u₀ (S.stateCenter : ℂ) :=
        dist_triangle _ _ _
      _ ≤ δ + dist u₀ (S.stateCenter : ℂ) := add_le_add hvDist le_rfl
      _ < ro / 4 := by dsimp [δ]; linarith
  have hsphere (v : ℂ) (hv : v ∈ Metric.sphere u₀ δ) :
      ‖G v‖ ≤ M ν * Real.exp (-(c * ‖w‖)) := by
    have hvU : v ∈ U := hclosed (Metric.sphere_subset_closedBall hv)
    have hvstate : ‖v - (S.stateCenter : ℂ)‖ < ro / 4 := by
      simpa [U, dist_eq_norm] using hvU
    have hcompAt := hcompare upper q R hq hR z w ap v hwlarge hz hball haAp hvstate ν
    simpa [G, actualFun, partialFun] using hcompAt
  have hCauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le d hδ
    (hdiff.diffContOnCl_ball hclosed) hsphere
  have hactualCont : ContDiffAt ℂ d actualFun u₀ := (hactualAnalytic u₀ hu₀U).contDiffAt
  have hpartialCont : ContDiffAt ℂ d partialFun u₀ := (hpartialAnalytic u₀ hu₀U).contDiffAt
  have hGderiv : iteratedDeriv d G u₀ =
      iteratedDeriv d actualFun u₀ - iteratedDeriv d partialFun u₀ := by
    change iteratedDeriv d (fun v => actualFun v - partialFun v) u₀ = _
    exact iteratedDeriv_sub hactualCont hpartialCont
  have hcoeffSmooth (j : ℕ) (hj : j < Jstar) :
      ContDiffAt ℂ d
        (fun v => residualFormalCoeffs S kind (r.index ν) j
          (additiveBFormalArguments T.geometry S upper q R ((z, w, ap), v))) u₀ := by
    have hAt := hformalCoeffAnalytic j hj u₀ hu₀U
    have hEq : (fun v => F.coefficient kind (r.index ν) j
        (additiveBFormalArguments T.geometry S upper q R ((z, w, ap), v))) =
        (fun v => residualFormalCoeffs S kind (r.index ν) j
          (additiveBFormalArguments T.geometry S upper q R ((z, w, ap), v))) := by
      funext v
      exact (congrFun (hcoeffEq j).symm) _
    exact (hAt.congr (Filter.Eventually.of_forall fun v => congrFun hEq v)).contDiffAt
  have hpartialStateDeriv := residualPartialFamily_state_deriv_eq T
    (residualFormalCoeffs S) kind Jstar upper q R (r.index ν) z w ap u₀ d
    (fun j hj => hcoeffSmooth j (Finset.mem_range.mp hj))
  have hentryActual : T.entry ⟨kind, r.index ν, d⟩ upper q R
      (additiveBSlowPoint S z w a) = iteratedDeriv d actualFun u₀ := by
    rw [hpoint]
    simp [actualFun, AdditiveBResidualTransformation.entry, residualCoefficientOf]
  have hentryPartial : additiveBSlowPartial T (residualFormalCoeffs S)
      ⟨kind, r.index ν, d⟩ Jstar upper q R (additiveBSlowPoint S z w a) =
        iteratedDeriv d partialFun u₀ := by
    rw [hpoint]
    exact hpartialStateDeriv.symm
  have hCauchyEntry :
      ‖T.entry ⟨kind, r.index ν, d⟩ upper q R (additiveBSlowPoint S z w a) -
        additiveBSlowPartial T (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩
          Jstar upper q R (additiveBSlowPoint S z w a)‖ ≤
        (d.factorial : ℝ) * (M ν * Real.exp (-(c * ‖w‖))) / δ ^ d := by
    have heq :
        T.entry ⟨kind, r.index ν, d⟩ upper q R (additiveBSlowPoint S z w a) -
          additiveBSlowPartial T (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩
            Jstar upper q R (additiveBSlowPoint S z w a) = iteratedDeriv d G u₀ := by
      rw [hentryActual, hentryPartial, ← hGderiv]
    rw [heq]
    exact hCauchy
  let X₀ := additiveBFormalArguments T.geometry S upper q R ((z, w, ap), u₀)
  have hX₀box : X₀ ∈ additiveBFormalBox S
      (4 * F.profileRadius) (4 * F.ordinaryRadius) := hformalBoxF u₀ hu₀U
  have hlogexp := T.geometry.exponential upper q R w hq hR hWdomain
  have hExpInv : Complex.exp (-T.geometry.logarithm upper q R w) = w⁻¹ := by
    rw [Complex.exp_neg, hlogexp]
  have hnormExp : ‖Complex.exp (-T.geometry.logarithm upper q R w)‖ = ‖w‖⁻¹ := by
    rw [hExpInv, norm_inv]
  have hformalMajorant (j : ℕ) :
      ‖additiveBFormalEntry (residualFormalCoeffs S)
        ⟨kind, r.index ν, d⟩ j X₀‖ ≤ F.formalMajorant kind r d j ν := by
    rw [← hF]
    exact F.formal_majorizes kind r d j ν X₀ hX₀box
  let tailTerm : ℕ → ℂ := fun j =>
    Complex.exp (-T.geometry.logarithm upper q R w) ^ j *
      additiveBFormalEntry (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩ j X₀
  have htailTermNorm (j : ℕ) :
      ‖tailTerm j‖ ≤ F.formalMajorant kind r d j ν * (‖w‖⁻¹) ^ j := by
    dsimp [tailTerm]
    rw [norm_mul, norm_pow, hnormExp]
    calc
      (‖w‖⁻¹) ^ j *
          ‖additiveBFormalEntry (residualFormalCoeffs S)
            ⟨kind, r.index ν, d⟩ j X₀‖ =
        ‖additiveBFormalEntry (residualFormalCoeffs S)
          ⟨kind, r.index ν, d⟩ j X₀‖ * (‖w‖⁻¹) ^ j := by ring
      _ ≤ F.formalMajorant kind r d j ν * (‖w‖⁻¹) ^ j :=
        mul_le_mul_of_nonneg_right (hformalMajorant j)
          (pow_nonneg (inv_nonneg.mpr (norm_nonneg w)) _)
  have htailTermBound (j : ℕ) (hj : j ∈ Finset.Ico J Jstar) :
      ‖tailTerm j‖ ≤
        (F.formalMajorant kind r d j ν /
          ((j.factorial : ℝ) * K' ^ (j + 1))) *
          (K' ^ (J + 1) * (J.factorial : ℝ) * (‖w‖⁻¹) ^ J) := by
    rcases Finset.mem_Ico.mp hj with ⟨hJj, hjStar⟩
    have hjStar' : (j : ℝ) ≤ (Jstar : ℝ) := by
      exact_mod_cast (Nat.le_of_lt hjStar)
    have hKj : K' * (j : ℝ) ≤ ‖w‖ := by
      calc
        K' * (j : ℝ) ≤ W₁ * (j : ℝ) :=
          mul_le_mul_of_nonneg_right hK'leW₁ (Nat.cast_nonneg _)
        _ ≤ W₁ * (Jstar : ℝ) := mul_le_mul_of_nonneg_left hjStar' hW₁pos.le
        _ ≤ ‖w‖ := by simpa [mul_comm] using hW₁Jstar
    have hratio := inverse_pow_le_factorial_ratio hJj hwpos hK'pos hKj
    calc
      ‖tailTerm j‖ ≤ F.formalMajorant kind r d j ν * (‖w‖⁻¹) ^ j :=
        htailTermNorm j
      _ ≤ F.formalMajorant kind r d j ν *
          (((J.factorial : ℝ) / ((j.factorial : ℝ) * K' ^ (j - J))) *
            (‖w‖⁻¹) ^ J) :=
          mul_le_mul_of_nonneg_left hratio
            (F.formalMajorant_nonnegative kind r d j ν)
      _ = (F.formalMajorant kind r d j ν /
            ((j.factorial : ℝ) * K' ^ (j + 1))) *
          (K' ^ (J + 1) * (J.factorial : ℝ) * (‖w‖⁻¹) ^ J) :=
          formal_tail_factor_identity hJj
            (A := F.formalMajorant kind r d j ν) (K := K')
            (y := (‖w‖⁻¹) ^ J) hK'pos
  have htailGnonneg :
      0 ≤ K' ^ (J + 1) * (J.factorial : ℝ) * (‖w‖⁻¹) ^ J := by positivity
  have htailSum :
      ‖∑ j ∈ Finset.Ico J Jstar, tailTerm j‖ ≤
        residualFormalBeta2 F kind r d K' ν *
          (K' ^ (J + 1) * (J.factorial : ℝ) * (‖w‖⁻¹) ^ J) := by
    calc
      ‖∑ j ∈ Finset.Ico J Jstar, tailTerm j‖ ≤
          ∑ j ∈ Finset.Ico J Jstar, ‖tailTerm j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Ico J Jstar,
          (F.formalMajorant kind r d j ν /
            ((j.factorial : ℝ) * K' ^ (j + 1))) *
            (K' ^ (J + 1) * (J.factorial : ℝ) * (‖w‖⁻¹) ^ J) :=
          Finset.sum_le_sum fun j hj => htailTermBound j hj
      _ = (∑ j ∈ Finset.Ico J Jstar,
          F.formalMajorant kind r d j ν /
            ((j.factorial : ℝ) * K' ^ (j + 1))) *
            (K' ^ (J + 1) * (J.factorial : ℝ) * (‖w‖⁻¹) ^ J) := by
          rw [Finset.sum_mul]
      _ ≤ residualFormalBeta2 F kind r d K' ν *
          (K' ^ (J + 1) * (J.factorial : ℝ) * (‖w‖⁻¹) ^ J) := by
          apply mul_le_mul_of_nonneg_right _ htailGnonneg
          exact (hβ₂series ν).sum_le_tsum (Finset.Ico J Jstar) fun j hj =>
            div_nonneg (F.formalMajorant_nonnegative kind r d j ν) (by positivity)
  have hpartialGap :
      additiveBSlowPartial T (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩ Jstar
          upper q R (additiveBSlowPoint S z w a) -
        additiveBSlowPartial T (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩ J
          upper q R (additiveBSlowPoint S z w a) =
        ∑ j ∈ Finset.Ico J Jstar, tailTerm j := by
    rw [hpoint]
    unfold additiveBSlowPartial
    dsimp [tailTerm, X₀]
    rw [← Finset.sum_range_add_sum_Ico tailTerm hJle]
    ring
  have hJca : (J : ℝ) ≤ cₐ * ‖w‖ := by
    calc
      (J : ℝ) ≤ cc * ‖w‖ := hJcc
      _ ≤ cₐ * ‖w‖ := mul_le_mul_of_nonneg_right hccA (norm_nonneg _)
  have hExpGev := hexpGev ‖w‖ J hwpos hJ hJca
  have hδinv : δ⁻¹ = 8 / ro := by
    dsimp [δ]
    field_simp [hro.ne']
  have hδpowInv : (δ ^ d)⁻¹ = (8 / ro) ^ d := by
    calc
      (δ ^ d)⁻¹ = (δ⁻¹) ^ d := (inv_pow δ d).symm
      _ = (8 / ro) ^ d := by rw [hδinv]
  have hCauchyConst :
      (d.factorial : ℝ) * (M ν * Real.exp (-(c * ‖w‖))) / δ ^ d =
        (Cder * M ν) * Real.exp (-(c * ‖w‖)) := by
    rw [div_eq_mul_inv, hδpowInv]
    dsimp [Cder]
    ring
  have hKₐpow : Kₐ ^ (J + 1) ≤ K₁ ^ (J + 1) :=
    pow_le_pow_left₀ (by linarith [hKₐ]) hK₁A _
  have hK'pow : K' ^ (J + 1) ≤ K₁ ^ (J + 1) :=
    pow_le_pow_left₀ hK'pos.le hK₁' _
  have hpowJ : ‖w‖ ^ (-(J : ℝ)) = (‖w‖⁻¹) ^ J := by
    rw [Real.rpow_neg hwpos.le, Real.rpow_natCast, inv_pow]
  have hGevNonneg :
      0 ≤ K₁ ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ)) := by
    positivity
  have hfirstBound :
      ‖T.entry ⟨kind, r.index ν, d⟩ upper q R (additiveBSlowPoint S z w a) -
        additiveBSlowPartial T (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩
          Jstar upper q R (additiveBSlowPoint S z w a)‖ ≤
        (Cder * M ν) *
          (K₁ ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ))) := by
    calc
      _ ≤ (d.factorial : ℝ) * (M ν * Real.exp (-(c * ‖w‖))) / δ ^ d :=
        hCauchyEntry
      _ = (Cder * M ν) * Real.exp (-(c * ‖w‖)) := hCauchyConst
      _ ≤ (Cder * M ν) *
          (Kₐ ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ))) := by
        exact mul_le_mul_of_nonneg_left hExpGev
          (mul_nonneg hCder (hM ν))
      _ ≤ (Cder * M ν) *
          (K₁ ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCder (hM ν))
        calc
          Kₐ ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ)) =
              (Kₐ ^ (J + 1) * (J.factorial : ℝ)) *
                ‖w‖ ^ (-(J : ℝ)) := by ring
          _ ≤ (K₁ ^ (J + 1) * (J.factorial : ℝ)) *
                ‖w‖ ^ (-(J : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hKₐpow (Nat.cast_nonneg _))
              (Real.rpow_nonneg (norm_nonneg w) _)
          _ = K₁ ^ (J + 1) * (J.factorial : ℝ) *
                ‖w‖ ^ (-(J : ℝ)) := by ring
  have htailK₁ :
      ‖∑ j ∈ Finset.Ico J Jstar, tailTerm j‖ ≤
        residualFormalBeta2 F kind r d K' ν *
          (K₁ ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ))) := by
    rw [hpowJ]
    calc
      ‖∑ j ∈ Finset.Ico J Jstar, tailTerm j‖ ≤
          residualFormalBeta2 F kind r d K' ν *
            (K' ^ (J + 1) * (J.factorial : ℝ) * (‖w‖⁻¹) ^ J) := htailSum
      _ ≤ residualFormalBeta2 F kind r d K' ν *
          (K₁ ^ (J + 1) * (J.factorial : ℝ) * (‖w‖⁻¹) ^ J) := by
        apply mul_le_mul_of_nonneg_left _ (hβ₂nonneg ν)
        calc
          K' ^ (J + 1) * (J.factorial : ℝ) * (‖w‖⁻¹) ^ J =
              (K' ^ (J + 1) * (J.factorial : ℝ)) * (‖w‖⁻¹) ^ J := by ring
          _ ≤ (K₁ ^ (J + 1) * (J.factorial : ℝ)) * (‖w‖⁻¹) ^ J :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK'pow (Nat.cast_nonneg _))
              (pow_nonneg (inv_nonneg.mpr (norm_nonneg w)) _)
          _ = K₁ ^ (J + 1) * (J.factorial : ℝ) * (‖w‖⁻¹) ^ J := by ring
  have hsplit :
      T.entry ⟨kind, r.index ν, d⟩ upper q R (additiveBSlowPoint S z w a) -
          additiveBSlowPartial T (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩ J upper q R
            (additiveBSlowPoint S z w a) =
        (T.entry ⟨kind, r.index ν, d⟩ upper q R (additiveBSlowPoint S z w a) -
            additiveBSlowPartial T (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩
              Jstar upper q R (additiveBSlowPoint S z w a)) +
          (additiveBSlowPartial T (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩
              Jstar upper q R (additiveBSlowPoint S z w a) -
            additiveBSlowPartial T (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩ J upper q R
              (additiveBSlowPoint S z w a)) := by ring
  calc
    ‖T.entry ⟨kind, r.index ν, d⟩ upper q R (additiveBSlowPoint S z w a) -
        additiveBSlowPartial T (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩ J upper q R
          (additiveBSlowPoint S z w a)‖ =
      ‖(T.entry ⟨kind, r.index ν, d⟩ upper q R (additiveBSlowPoint S z w a) -
          additiveBSlowPartial T (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩
            Jstar upper q R (additiveBSlowPoint S z w a)) +
        (additiveBSlowPartial T (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩
            Jstar upper q R (additiveBSlowPoint S z w a) -
          additiveBSlowPartial T (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩ J upper q R
            (additiveBSlowPoint S z w a))‖ := by rw [hsplit]
    _ ≤ ‖T.entry ⟨kind, r.index ν, d⟩ upper q R (additiveBSlowPoint S z w a) -
          additiveBSlowPartial T (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩
            Jstar upper q R (additiveBSlowPoint S z w a)‖ +
        ‖additiveBSlowPartial T (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩
            Jstar upper q R (additiveBSlowPoint S z w a) -
          additiveBSlowPartial T (residualFormalCoeffs S) ⟨kind, r.index ν, d⟩ J upper q R
            (additiveBSlowPoint S z w a)‖ := norm_add_le _ _
    _ ≤ (Cder * M ν) *
          (K₁ ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ))) +
        residualFormalBeta2 F kind r d K' ν *
          (K₁ ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ))) :=
      add_le_add hfirstBound (by rw [hpartialGap]; exact htailK₁)
    _ = β ν * (K₁ ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ))) := by
      dsimp [β]
      ring

end Hilbert16.AdditiveB
