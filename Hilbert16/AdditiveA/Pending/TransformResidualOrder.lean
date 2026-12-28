import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalTransform
import Hilbert16.AdditiveA.FormalTransformResidual
import Hilbert16.AdditiveA.Pending.FiberInvIdentity
import Hilbert16.AdditiveA.Pending.FormalGraphAnalytic
import Hilbert16.AdditiveA.Pending.FormalGraphOrder
import Hilbert16.AdditiveA.Pending.FormalTransformAnalytic
import Hilbert16.AdditiveA.Pending.FormalTransformZero
import Hilbert16.AdditiveA.Pending.TransformConsistency
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-! # The residual of the formal fiber change vanishes to the truncation order -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private def formalHCoef (n : ℕ) (f : ℂ → ℂ) : ℂ :=
  iteratedDeriv n f 0 / (n.factorial : ℂ)

private lemma formalHCoef_add {n : ℕ} {f g : ℂ → ℂ}
    (hf : ContDiffAt ℂ n f 0) (hg : ContDiffAt ℂ n g 0) :
    formalHCoef n (f + g) = formalHCoef n f + formalHCoef n g := by
  simp [formalHCoef, iteratedDeriv_add hf hg, add_div]

private lemma formalHCoef_sub {n : ℕ} {f g : ℂ → ℂ}
    (hf : ContDiffAt ℂ n f 0) (hg : ContDiffAt ℂ n g 0) :
    formalHCoef n (f - g) = formalHCoef n f - formalHCoef n g := by
  simp [formalHCoef, iteratedDeriv_sub hf hg, sub_div]

private lemma formalHCoef_mul {n : ℕ} {f g : ℂ → ℂ}
    (hf : ContDiffAt ℂ n f 0) (hg : ContDiffAt ℂ n g 0) :
    formalHCoef n (f * g) =
      ∑ i ∈ Finset.range (n + 1), formalHCoef i f * formalHCoef (n - i) g := by
  classical
  unfold formalHCoef
  rw [iteratedDeriv_mul hf hg, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfact : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hfn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hfi : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hfr : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - i)
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  field_simp
  rw [← hfact]
  ring

private lemma formalHCoef_mul_id {n : ℕ} {f : ℂ → ℂ}
    (hf : ContDiffAt ℂ (n + 1) f 0) :
    formalHCoef (n + 1) (fun z => z * f z) = formalHCoef n f := by
  have hid : formalHCoef 0 (fun z : ℂ => z) = 0 := by
    simp [formalHCoef]
  have hid'' : ∀ i ≥ 2, formalHCoef i (fun z : ℂ => z) = 0 := by
    intro i hi
    have hne : i ≠ 1 := by omega
    simp [formalHCoef, iteratedDeriv_fun_id_zero, hne]
  change formalHCoef (n + 1) ((fun z : ℂ => z) * f) = formalHCoef n f
  rw [formalHCoef_mul (by fun_prop) hf]
  rw [Finset.sum_eq_single 1]
  · simp [formalHCoef]
  · intro i hi hne
    by_cases hzero : i = 0
    · simp [hzero, hid]
    · have htwo : 2 ≤ i := by omega
      simp [hid'' i htwo]
  · intro hnot
    exact (hnot (by simp)).elim

private lemma formalTransformPartial_hcoef (S : AdditiveASpec) (J : ℕ)
    (Y : FormalPoint S) (u : ℂ) {n : ℕ} (hn : n < J) :
    formalHCoef n (fun h => formalTransformPartial S J Y u h) = formalTransform S n Y u := by
  classical
  have hfun : (fun h => formalTransformPartial S J Y u h) =
      ∑ j ∈ Finset.range J, (fun h => formalTransform S j Y u * h ^ j) := by
    funext h
    simp [formalTransformPartial]
  have hsum : iteratedDeriv n (fun h => formalTransformPartial S J Y u h) 0 =
      ∑ j ∈ Finset.range J,
        iteratedDeriv n (fun h => formalTransform S j Y u * h ^ j) 0 := by
    rw [hfun]
    apply iteratedDeriv_sum
    intro j hj
    fun_prop
  unfold formalHCoef
  rw [hsum, Finset.sum_eq_single n]
  · simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    simp [Nat.factorial_ne_zero]
  · intro j hj hne
    simp only [iteratedDeriv_const_mul_field]
    rw [iteratedDeriv_fun_pow_zero]
    simp [Ne.symm hne]
  · intro hnot
    exact (hnot (by simpa using hn)).elim

private lemma formalHCoef_sum_monomials {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (d : ι → ℕ) (n : ℕ) :
    formalHCoef n (fun h => ∑ i ∈ s, a i * h ^ d i) =
      ∑ i ∈ s, if n = d i then a i else 0 := by
  classical
  have hfun : (fun h => ∑ i ∈ s, a i * h ^ d i) =
      ∑ i ∈ s, (fun h => a i * h ^ d i) := by
    funext h
    simp
  have hsum : iteratedDeriv n (fun h => ∑ i ∈ s, a i * h ^ d i) 0 =
      ∑ i ∈ s, iteratedDeriv n (fun h => a i * h ^ d i) 0 := by
    rw [hfun]
    apply iteratedDeriv_sum
    intro i hi
    fun_prop
  unfold formalHCoef
  rw [hsum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hEq : n = d i
  · subst n
    simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    simp [Nat.factorial_ne_zero]
  · simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    simp [hEq]

private lemma formalHCoef_range_monomials {J n : ℕ} (hn : n < J) (a : ℕ → ℂ) :
    formalHCoef n (fun h => ∑ i ∈ Finset.range J, a i * h ^ i) = a n := by
  rw [formalHCoef_sum_monomials]
  rw [Finset.sum_eq_single n]
  · simp
  · intro i hi hne
    simp [Ne.symm hne]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr hn)).elim

private lemma formalHCoef_succRange_monomials {J n : ℕ} (hn : n < J) (a : ℕ → ℂ) :
    formalHCoef (n + 1) (fun h => ∑ i ∈ Finset.range J, a i * h ^ (i + 1)) = a n := by
  rw [formalHCoef_sum_monomials]
  rw [Finset.sum_eq_single n]
  · simp
  · intro i hi hne
    have hni : n ≠ i := Ne.symm hne
    simp [hni]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr hn)).elim

private lemma formalSlopeTrunc_hcoef (S : AdditiveASpec) (J : ℕ)
    (Y : FormalPoint S) {n : ℕ} (hn : n < J) :
    formalHCoef n (fun h => formalSlopeTrunc S J Y h) = formalSlope S n Y := by
  unfold formalSlopeTrunc
  rw [formalHCoef_range_monomials hn]

private lemma formalHCoef_const_mul {n : ℕ} (c : ℂ) (f : ℂ → ℂ) :
    formalHCoef n (fun h => c * f h) = c * formalHCoef n f := by
  unfold formalHCoef
  rw [iteratedDeriv_const_mul_field]
  ring

private lemma formalHCoef_add_analytic {n : ℕ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    formalHCoef n (f + g) = formalHCoef n f + formalHCoef n g :=
  formalHCoef_add hf.contDiffAt hg.contDiffAt

private lemma formalHCoef_sub_analytic {n : ℕ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    formalHCoef n (f - g) = formalHCoef n f - formalHCoef n g :=
  formalHCoef_sub hf.contDiffAt hg.contDiffAt

private lemma formalHCoef_mul_analytic {n : ℕ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    formalHCoef n (f * g) =
      ∑ i ∈ Finset.range (n + 1), formalHCoef i f * formalHCoef (n - i) g :=
  formalHCoef_mul hf.contDiffAt hg.contDiffAt

private lemma formalTransform_analyticAt (S : AdditiveASpec) {ρ₀ η₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2)
    (hη₀ : 0 < η₀) (hηS : η₀ ≤ S.parameterRadius)
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ₀ η₀) {u : ℂ}
    (hu : ‖u‖ < S.stateRadius / 4) (j : ℕ) :
    AnalyticAt ℂ (formalTransform S j Y) u := by
  have hjoint : AnalyticAt ℂ
      (fun p : FormalPoint S × ℂ => formalTransform S j p.1 p.2) (Y, u) :=
    (formal_transform_analytic S hρ₀ hρS hρ1 hη₀ hηS j).1 (Y, u) ⟨hY, by simpa using hu⟩
  have hline : AnalyticAt ℂ (fun z : ℂ => (Y, z)) u := by fun_prop
  change AnalyticAt ℂ
    ((fun p : FormalPoint S × ℂ => formalTransform S j p.1 p.2) ∘ fun z : ℂ => (Y, z)) u
  exact hjoint.comp hline

private lemma formalTransformPartial_u_deriv (S : AdditiveASpec)
    {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρS : ρ₀ ≤ S.profileRadius)
    (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀) (hηS : η₀ ≤ S.parameterRadius)
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ₀ η₀) {u h : ℂ}
    (hu : ‖u‖ < S.stateRadius / 4) (J : ℕ) :
    deriv (fun u' => formalTransformPartial S J Y u' h) u =
      ∑ j ∈ Finset.range J,
        deriv (formalTransform S j Y) u * h ^ j := by
  have hfun : (fun u' => formalTransformPartial S J Y u' h) =
      ∑ j ∈ Finset.range J,
        (fun u' => formalTransform S j Y u' * h ^ j) := by
    funext u'
    simp [formalTransformPartial]
  rw [hfun, deriv_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    simp only [deriv_mul_const_field]
  · intro j hj
    exact (formalTransform_analyticAt S hρ₀ hρS hρ1 hη₀ hηS hY hu j).differentiableAt.mul_const _

private lemma formalTransformPartial_u_deriv_hcoef (S : AdditiveASpec)
    {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρS : ρ₀ ≤ S.profileRadius)
    (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀) (hηS : η₀ ≤ S.parameterRadius)
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ₀ η₀) (u : ℂ)
    (hu : ‖u‖ < S.stateRadius / 4) (J : ℕ) {n : ℕ} (hn : n < J) :
    formalHCoef n (fun h => u * deriv (fun u' => formalTransformPartial S J Y u' h) u) =
      u * deriv (formalTransform S n Y) u := by
  have hfun : (fun h => u * deriv (fun u' => formalTransformPartial S J Y u' h) u) =
      ∑ j ∈ Finset.range J,
        (fun h => (u * deriv (formalTransform S j Y) u) * h ^ j) := by
    funext h
    rw [formalTransformPartial_u_deriv S hρ₀ hρS hρ1 hη₀ hηS hY hu J]
    simp only [Finset.mul_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hconvert : (∑ j ∈ Finset.range J,
      (fun h => (u * deriv (formalTransform S j Y) u) * h ^ j)) =
      (fun h => ∑ j ∈ Finset.range J,
        (u * deriv (formalTransform S j Y) u) * h ^ j) := by
    funext h
    simp
  rw [hfun, hconvert, formalHCoef_range_monomials hn]

private lemma deriv_comp_eventually {F p : ℂ → ℂ}
    (hF : AnalyticAt ℂ F (p 0)) (hp : AnalyticAt ℂ p 0) :
    deriv (F ∘ p) =ᶠ[𝓝 0] (deriv F ∘ p) * deriv p := by
  obtain ⟨rF, hrF, hFball⟩ := hF.exists_ball_analyticOnNhd
  obtain ⟨rp, hrp, hpball⟩ := hp.exists_ball_analyticOnNhd
  have hpnear : ∀ᶠ z in 𝓝 (0 : ℂ), p z ∈ Metric.ball (p 0) rF :=
    hp.continuousAt.eventually (Metric.ball_mem_nhds _ hrF)
  have hpnear0 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball (0 : ℂ) rp :=
    Metric.ball_mem_nhds _ hrp
  filter_upwards [hpnear, hpnear0] with z hzF hzp
  exact (hFball (p z) hzF).differentiableAt.hasDerivAt.comp z
    (hpball z hzp).differentiableAt.hasDerivAt |>.deriv

private lemma iteratedDeriv_comp_jet_congr {F p q : ℂ → ℂ} {n : ℕ}
    (hF : AnalyticAt ℂ F (p 0)) (hp : AnalyticAt ℂ p 0) (hq : AnalyticAt ℂ q 0)
    (hpq : p 0 = q 0)
    (hjet : ∀ i ≤ n, iteratedDeriv i p 0 = iteratedDeriv i q 0) :
    ∀ m ≤ n, iteratedDeriv m (F ∘ p) 0 = iteratedDeriv m (F ∘ q) 0 := by
  induction n generalizing F p q with
  | zero =>
      intro m hm
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst m
      simp [hpq]
  | succ n ih =>
      intro m hm
      cases m with
      | zero => simp [hpq]
      | succ m =>
          have hm' : m ≤ n := by omega
          have hFq : AnalyticAt ℂ F (q 0) := by simpa [hpq] using hF
          have hchainP := deriv_comp_eventually hF hp
          have hchainQ := deriv_comp_eventually hFq hq
          rw [iteratedDeriv_succ']
          rw [iteratedDeriv_succ']
          rw [hchainP.iteratedDeriv_eq m, hchainQ.iteratedDeriv_eq m]
          have hprodP : AnalyticAt ℂ (deriv F ∘ p) 0 := hF.deriv.comp hp
          have hprodQ : AnalyticAt ℂ (deriv F ∘ q) 0 := hFq.deriv.comp hq
          have hpder : AnalyticAt ℂ (deriv p) 0 := hp.deriv
          have hqder : AnalyticAt ℂ (deriv q) 0 := hq.deriv
          rw [iteratedDeriv_mul hprodP.contDiffAt hpder.contDiffAt,
            iteratedDeriv_mul hprodQ.contDiffAt hqder.contDiffAt]
          apply Finset.sum_congr rfl
          intro i hi
          have hii : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have houter : iteratedDeriv i (deriv F ∘ p) 0 =
              iteratedDeriv i (deriv F ∘ q) 0 :=
            ih (F := deriv F) hF.deriv hp hq hpq
              (fun j hj => hjet j (by omega)) i (by omega)
          have hinner : iteratedDeriv (m - i) (deriv p) 0 =
              iteratedDeriv (m - i) (deriv q) 0 := by
            rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
            exact hjet (m - i + 1) (by omega)
          rw [houter, hinner]

private lemma formalField_analyticAt (S : AdditiveASpec) {ρ₀ η₀ : ℝ}
    (hρS : ρ₀ ≤ S.profileRadius) (hηS : η₀ ≤ S.parameterRadius)
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ₀ η₀) {u : ℂ}
    (hu : ‖u‖ < S.stateRadius) : AnalyticAt ℂ (formalField S Y) u := by
  let X : ComplexSpace S.slow.count := fun i =>
    Y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))
  let X' : ComplexSpace (S.slow.count + 1) := fun i =>
    Y (Fin.castAdd S.ordinaryDimension i)
  let η : ComplexSpace S.ordinaryDimension := fun i =>
    Y (Fin.natAdd (S.slow.count + 1) i)
  have hXle : ‖X‖ ≤ ‖X'‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm X' (Fin.castAdd 1 i)
  have hX : ‖X‖ < S.profileRadius := hXle.trans_lt (hY.1.trans_le hρS)
  have hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius :=
    hY.2.trans_le hηS
  have hargs : formalFieldArgs S Y u ∈ S.field.domain := by
    change Fin.append (Fin.append X (fun _ : Fin 1 => u)) η ∈ S.field.domain
    exact S.larger_room X u η hX hu hη
  have harg : AnalyticAt ℂ (fun v : ℂ => formalFieldArgs S Y v) u := by
    apply AnalyticAt.pi
    intro i
    induction i using Fin.addCases with
    | left i =>
        induction i using Fin.addCases with
        | left i =>
            simpa [formalFieldArgs] using
              (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ =>
                Y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))) u)
        | right i =>
            have hi : i = 0 := Fin.eq_zero i
            subst i
            have hid : AnalyticAt ℂ (fun v : ℂ => v) u := by fun_prop
            simpa [formalFieldArgs] using hid
    | right i =>
        simpa [formalFieldArgs] using
          (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ =>
            Y (Fin.natAdd (S.slow.count + 1) i)) u)
  change AnalyticAt ℂ (fun v : ℂ => S.field.value (formalFieldArgs S Y v)) u
  exact (S.field.analytic _ hargs).comp harg

private lemma formalTransformPartial_zero (S : AdditiveASpec) (J : ℕ)
    (hJ : 0 < J) (Y : FormalPoint S) (u : ℂ) :
    formalTransformPartial S J Y u 0 = u := by
  unfold formalTransformPartial
  rw [Finset.sum_eq_single 0]
  · simp [formalTransform_zero]
  · intro j hj hj0
    have hjpos : 0 < j := Nat.pos_of_ne_zero (by simpa [eq_comm] using hj0)
    simp [Nat.ne_of_gt hjpos]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr hJ)).elim

private lemma formalField_transformPartial_hcoef_eq (S : AdditiveASpec)
    {ρ₀ η₀ : ℝ} (hρS : ρ₀ ≤ S.profileRadius) (hηS : η₀ ≤ S.parameterRadius)
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ₀ η₀) (u : ℂ)
    (hu : ‖u‖ < S.stateRadius) {J N k : ℕ} (hN : 0 < N) (hNJ : N ≤ J)
    (hk : k < N) :
    formalHCoef k (fun h => formalField S Y (formalTransformPartial S J Y u h)) =
      formalHCoef k (fun h => formalField S Y (formalTransformPartial S N Y u h)) := by
  let p : ℂ → ℂ := fun h => formalTransformPartial S J Y u h
  let q : ℂ → ℂ := fun h => formalTransformPartial S N Y u h
  have hp0 : p 0 = u := formalTransformPartial_zero S J (by omega) Y u
  have hq0 : q 0 = u := formalTransformPartial_zero S N hN Y u
  have hp : AnalyticAt ℂ p 0 := by
    change AnalyticAt ℂ (fun h => formalTransformPartial S J Y u h) 0
    fun_prop [formalTransformPartial]
  have hq : AnalyticAt ℂ q 0 := by
    change AnalyticAt ℂ (fun h => formalTransformPartial S N Y u h) 0
    fun_prop [formalTransformPartial]
  have hfield := formalField_analyticAt S hρS hηS hY hu
  have hjet : ∀ i ≤ k, iteratedDeriv i p 0 = iteratedDeriv i q 0 := by
    intro i hi
    have hiN : i < N := lt_of_le_of_lt hi hk
    have hJ' : i < J := lt_of_lt_of_le hiN hNJ
    have hleft := formalTransformPartial_hcoef S J Y u hJ'
    have hright := formalTransformPartial_hcoef S N Y u hiN
    unfold formalHCoef at hleft hright
    have hfact : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    calc
      iteratedDeriv i p 0 =
          (iteratedDeriv i p 0 / (i.factorial : ℂ)) * (i.factorial : ℂ) := by
            field_simp [hfact]
      _ = (iteratedDeriv i q 0 / (i.factorial : ℂ)) * (i.factorial : ℂ) := by
            rw [hleft, hright]
      _ = iteratedDeriv i q 0 := by field_simp [hfact]
  have hfield' : AnalyticAt ℂ (formalField S Y) (p 0) := by simpa [hp0] using hfield
  have hcomp_all := iteratedDeriv_comp_jet_congr hfield' hp hq (by simp [hp0, hq0]) hjet
  have hcomp := hcomp_all k le_rfl
  unfold formalHCoef
  change iteratedDeriv k (formalField S Y ∘ p) 0 / (k.factorial : ℂ) =
      iteratedDeriv k (formalField S Y ∘ q) 0 / (k.factorial : ℂ)
  rw [hcomp]

private lemma formalTransformResidual_hcoef_succ (S : AdditiveASpec)
    {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρS : ρ₀ ≤ S.profileRadius)
    (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀) (hηS : η₀ ≤ S.parameterRadius)
    (J : ℕ) {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ₀ η₀) {u : ℂ}
    (hu : ‖u‖ < S.stateRadius / 4) {n : ℕ} (hJ : n + 1 < J) :
    formalHCoef (n + 1) (fun h => formalTransformResidual S J Y u h) =
      (formalEuler S (fun Y' => formalTransform S n Y' u) Y -
          (n : ℂ) * formalTransform S n Y u) +
        formalDiagonal S Y * (u * deriv (formalTransform S (n + 1) Y) u) +
        (∑ l ∈ Finset.range (n + 1),
          formalSlope S (n - l) Y * (u * deriv (formalTransform S l Y) u)) -
        formalDiagonal S Y * formalTransform S (n + 1) Y u -
        formalForcing S (fun Y' h => formalTransformTrunc (formalTransform S) n Y' u h) n Y := by
  let P : ℂ → ℂ := fun h => formalTransformPartial S J Y u h
  let V : ℂ → ℂ := fun h => u * deriv (fun u' => formalTransformPartial S J Y u' h) u
  let F : ℂ → ℂ := fun h => formalField S Y (P h)
  let A : ℂ → ℂ := fun h =>
    ∑ j ∈ Finset.range J, h ^ (j + 1) *
      (formalEuler S (fun Y' => formalTransform S j Y' u) Y -
        (j : ℂ) * formalTransform S j Y u)
  let C : ℂ → ℂ := fun h => h * (formalSlopeTrunc S J Y h * V h)
  have huState : ‖u‖ < S.stateRadius := by
    nlinarith [hu, S.stateRadius_positive]
  have hP0 : P 0 = u := formalTransformPartial_zero S J (by omega) Y u
  have hPana : AnalyticAt ℂ P 0 := by
    change AnalyticAt ℂ (fun h => formalTransformPartial S J Y u h) 0
    fun_prop [formalTransformPartial]
  have hField : AnalyticAt ℂ (formalField S Y) u :=
    formalField_analyticAt S hρS hηS hY huState
  have hFieldP : AnalyticAt ℂ (formalField S Y) (P 0) := by simpa [hP0] using hField
  have hFana : AnalyticAt ℂ F 0 := by
    change AnalyticAt ℂ (formalField S Y ∘ P) 0
    exact hFieldP.comp hPana
  have hVeq : V = fun h =>
      ∑ j ∈ Finset.range J, (u * deriv (formalTransform S j Y) u) * h ^ j := by
    funext h
    dsimp [V]
    rw [formalTransformPartial_u_deriv S hρ₀ hρS hρ1 hη₀ hηS hY hu J]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hPana' : AnalyticAt ℂ P 0 := hPana
  have hVana : AnalyticAt ℂ V 0 := by
    rw [hVeq]
    fun_prop
  have hSlope : AnalyticAt ℂ (fun h => formalSlopeTrunc S J Y h) 0 := by
    fun_prop [formalSlopeTrunc]
  have hAana : AnalyticAt ℂ A 0 := by
    dsimp [A]
    fun_prop
  have hCana : AnalyticAt ℂ C 0 := by
    change AnalyticAt ℂ (fun h => h * (formalSlopeTrunc S J Y h * V h)) 0
    exact (by fun_prop : AnalyticAt ℂ (fun h : ℂ => h) 0).mul (hSlope.mul hVana)
  have hdiagVana : AnalyticAt ℂ (fun h => formalDiagonal S Y * V h) 0 :=
    analyticAt_const.mul hVana
  have hdiagPana : AnalyticAt ℂ (fun h => formalDiagonal S Y * P h) 0 :=
    analyticAt_const.mul hPana'
  have hfieldTermAna : AnalyticAt ℂ (fun h => h * F h) 0 := by
    exact (by fun_prop : AnalyticAt ℂ (fun h : ℂ => h) 0).mul hFana
  have hresEq : (fun h => formalTransformResidual S J Y u h) =
      (fun h => A h + formalDiagonal S Y * V h + C h -
        formalDiagonal S Y * P h - h * F h) := by
    funext h
    simp [formalTransformResidual, A, C, F, P, V]
    ring
  let a : ℕ → ℂ := fun j =>
    formalEuler S (fun Y' => formalTransform S j Y' u) Y -
      (j : ℂ) * formalTransform S j Y u
  have hAform : A = fun h => ∑ j ∈ Finset.range J, a j * h ^ (j + 1) := by
    funext h
    dsimp [A, a]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hAcoef : formalHCoef (n + 1) A = a n := by
    rw [hAform, formalHCoef_succRange_monomials (by omega)]
  have hPcoef (m : ℕ) (hm : m < J) :
      formalHCoef m P = formalTransform S m Y u := by
    exact formalTransformPartial_hcoef S J Y u hm
  have hVcoef (m : ℕ) (hm : m < J) :
      formalHCoef m V = u * deriv (formalTransform S m Y) u := by
    rw [hVeq, formalHCoef_range_monomials hm]
  have hdiagVcoef : formalHCoef (n + 1) (fun h => formalDiagonal S Y * V h) =
      formalDiagonal S Y * (u * deriv (formalTransform S (n + 1) Y) u) := by
    rw [formalHCoef_const_mul, formalTransformPartial_u_deriv_hcoef
      S hρ₀ hρS hρ1 hη₀ hηS hY u hu J (by omega)]
  have hdiagPcoef : formalHCoef (n + 1) (fun h => formalDiagonal S Y * P h) =
      formalDiagonal S Y * formalTransform S (n + 1) Y u := by
    rw [formalHCoef_const_mul, hPcoef (n + 1) (by omega)]
  have hCcoef : formalHCoef (n + 1) C =
      ∑ l ∈ Finset.range (n + 1),
        formalSlope S (n - l) Y * (u * deriv (formalTransform S l Y) u) := by
    change formalHCoef (n + 1) (fun h => h *
      (formalSlopeTrunc S J Y h * V h)) = _
    have hshift := formalHCoef_mul_id (n := n)
      (f := fun h => formalSlopeTrunc S J Y h * V h)
      (hSlope.mul hVana).contDiffAt
    rw [hshift]
    change formalHCoef n ((fun h => formalSlopeTrunc S J Y h) * V) = _
    rw [formalHCoef_mul_analytic hSlope hVana]
    calc
      (∑ i ∈ Finset.range (n + 1),
          formalHCoef i (fun h => formalSlopeTrunc S J Y h) *
            formalHCoef (n - i) V) =
          ∑ i ∈ Finset.range (n + 1),
            formalSlope S i Y * (u * deriv (formalTransform S (n - i) Y) u) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [formalSlopeTrunc_hcoef S J Y (by omega), hVcoef (n - i) (by omega)]
      _ = ∑ l ∈ Finset.range (n + 1),
          formalSlope S (n - l) Y * (u * deriv (formalTransform S l Y) u) := by
        rw [← Finset.sum_range_reflect]
        apply Finset.sum_congr rfl
        intro l hl
        have hl_le : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hsub : n - (n - l) = l := by omega
        simp [hsub]
  have hFieldcoef : formalHCoef (n + 1) (fun h => h * F h) =
      formalForcing S (fun Y' h => formalTransformTrunc (formalTransform S) n Y' u h) n Y := by
    rw [formalHCoef_mul_id hFana.contDiffAt]
    have hcmp := formalField_transformPartial_hcoef_eq S hρS hηS hY u huState
      (J := J) (N := n + 1) (k := n) (by omega) (by omega) (by omega)
    rw [hcmp]
    unfold formalForcing formalHCoef formalTransformPartial formalTransformTrunc
    rfl
  have hsumAB : AnalyticAt ℂ (A + fun h => formalDiagonal S Y * V h) 0 :=
    hAana.add hdiagVana
  have hsumABC : AnalyticAt ℂ (A + (fun h => formalDiagonal S Y * V h) + C) 0 :=
    hsumAB.add hCana
  have hsumABCD : AnalyticAt ℂ
      (A + (fun h => formalDiagonal S Y * V h) + C - (fun h => formalDiagonal S Y * P h)) 0 :=
    hsumABC.sub hdiagPana
  have hsumFun : (fun h => A h + formalDiagonal S Y * V h + C h -
      formalDiagonal S Y * P h - h * F h) =
      A + (fun h => formalDiagonal S Y * V h) + C -
        (fun h => formalDiagonal S Y * P h) - (fun h => h * F h) := by
    funext h
    rfl
  rw [hresEq, hsumFun]
  rw [formalHCoef_sub_analytic hsumABCD hfieldTermAna,
    formalHCoef_sub_analytic hsumABC hdiagPana,
    formalHCoef_add_analytic hsumAB hCana,
    formalHCoef_add_analytic hAana hdiagVana,
    hAcoef, hdiagVcoef, hCcoef, hdiagPcoef, hFieldcoef]

private lemma formalDiagonal_ne_zero_on_room (S : AdditiveASpec) {ρ₀ η₀ : ℝ}
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ₀ η₀) (hρ1 : ρ₀ ≤ 1 / 2) :
    formalDiagonal S Y ≠ 0 := by
  let z := Y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))
  have hz : ‖z‖ < 1 := by
    calc
      ‖z‖ ≤ ‖fun i : Fin (S.slow.count + 1) =>
          Y (Fin.castAdd S.ordinaryDimension i)‖ :=
        norm_le_pi_norm
          (fun i : Fin (S.slow.count + 1) => Y (Fin.castAdd S.ordinaryDimension i))
          (Fin.last S.slow.count)
      _ < ρ₀ := hY.1
      _ ≤ 1 / 2 := hρ1
      _ < 1 := by norm_num
  have hsum : (1 : ℂ) + z ≠ 0 := by
    intro h
    have hzneg : z = -1 := eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h)
    rw [hzneg] at hz
    norm_num at hz
  have hsign : (S.sign : ℂ) ≠ 0 := by
    rcases S.sign_choice with h | h <;> simp [h]
  unfold formalDiagonal
  exact mul_ne_zero hsign hsum

private lemma formalRoom_isOpen_residual (S : AdditiveASpec) (ρ₀ η₀ : ℝ) :
    IsOpen (formalRoom S ρ₀ η₀) := by
  have hslow : Continuous (fun Y : FormalPoint S =>
      ‖fun i : Fin (S.slow.count + 1) => Y (Fin.castAdd S.ordinaryDimension i)‖) := by
    fun_prop
  have hparameter : Continuous (fun Y : FormalPoint S =>
      ‖(fun i : Fin S.ordinaryDimension =>
          Y (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖) := by
    fun_prop
  rw [formalRoom]
  exact (hslow.isOpen_preimage (Iio ρ₀) isOpen_Iio).inter
    (hparameter.isOpen_preimage (Iio η₀) isOpen_Iio)

/- Proof sketch. `h ↦ formalTransformResidual S J Y u h` is a polynomial in `h` plus
`h * formalField S Y (P (h))`, analytic near `0`. Its `h^0` coefficient is
`diag (u ∂_u T̂_0 - T̂_0) = diag (u - u) = 0` (`formalTransform_zero`). For `k + 1 < J` its
`h^(k+1)` coefficient is `(D - k) T̂_k + diag (u ∂_u - 1) T̂_{k+1} + ∑_{i+l=k} s_i u ∂_u T̂_l
- [h^k] g (Y, P_J)`; by `formalTransform_succ`, `fiberInv_identity` and
`formal_transform_consistency`, `diag (u ∂_u - 1) T̂_{k+1} = formalTransformRHS … k Y u`, and
`[h^k] g (Y, P_J) = [h^k] g (Y, ∑_{i ≤ k} T̂_i h ^ i)` (`P_J - Ptr_k = O (h^(k+1))`, as in
`formal_graph_residual_order`), so the coefficient is `0` by the definition of
`formalTransformRHS`. Taylor coefficients at `0` are `iteratedDeriv k / k!`. At `u = 0` the
residual is the graph residual (`formal_transform_at_zero`: `T̂_j Y 0 = a_j Y` on the open
room, so the Euler terms agree, and the `u`-derivative term carries the factor `u = 0`). -/
/-- For fiber coordinates in a quarter of the state disk, the residual of the
fiber truncation of order `J` vanishes to order `J` in `h`; at zero fiber
coordinate it is the residual of the graph truncation. -/
theorem formal_transform_residual_order (S : AdditiveASpec) {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) (J : ℕ) {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ₀ η₀) :
    (∀ u : ℂ, ‖u‖ < S.stateRadius / 4 →
      ∀ k < J, iteratedDeriv k (fun h => formalTransformResidual S J Y u h) 0 = 0) ∧
    ∀ h : ℂ, formalTransformResidual S J Y 0 h = formalGraphResidual S J Y h := by
  constructor
  · intro u hu k hk
    cases k with
    | zero =>
        have hJ : 0 < J := hk
        have hP0 : formalTransformPartial S J Y u 0 = u :=
          formalTransformPartial_zero S J hJ Y u
        have hderiv0 : deriv (fun u' => formalTransformPartial S J Y u' 0) u = 1 := by
          have hfun : (fun u' => formalTransformPartial S J Y u' 0) = id := by
            funext u'
            exact formalTransformPartial_zero S J hJ Y u'
          rw [hfun]
          simp
        simp [iteratedDeriv_zero, formalTransformResidual, hP0, hderiv0]
    | succ n =>
        have hJ : n + 1 < J := by simpa using hk
        let R : ℂ → ℂ := formalTransformRHS S (formalTransform S) n Y
        have hRanalytic : AnalyticOnNhd ℂ R (Metric.ball 0 (S.stateRadius / 4)) := by
          intro z hz
          have hjoint :=
            (formal_transform_analytic S hρ₀ hρS hρ1 hη₀ hηS n).2 (Y, z) ⟨hY, hz⟩
          have hline : AnalyticAt ℂ (fun v : ℂ => (Y, v)) z := by fun_prop
          change AnalyticAt ℂ
            ((fun p : FormalPoint S × ℂ => formalTransformRHS S (formalTransform S) n p.1 p.2) ∘
              fun v : ℂ => (Y, v)) z
          exact hjoint.comp hline
        have hRdiff : DifferentiableOn ℂ R (Metric.ball 0 (S.stateRadius / 4)) :=
          hRanalytic.differentiableOn
        have hρ : 0 < S.stateRadius / 4 := div_pos S.stateRadius_positive (by norm_num)
        have hInvData := fiberInv_identity hρ hRdiff
        have hCons : deriv R 0 = 0 := by
          exact formal_transform_consistency S hρ₀ hρS hρ1 hη₀ hηS n hY
        have huBall : u ∈ Metric.ball (0 : ℂ) (S.stateRadius / 4) := by
          simpa [Metric.mem_ball] using hu
        have hInv : u * deriv (fiberInv R) u - fiberInv R u = R u := by
          have h := hInvData.2.1 u huBall
          rw [hCons] at h
          simpa using h
        have hdiag : formalDiagonal S Y ≠ 0 :=
          formalDiagonal_ne_zero_on_room S hY hρ1
        have hTfun : formalTransform S (n + 1) Y =
            fun v => (formalDiagonal S Y)⁻¹ * fiberInv R v := by
          funext v
          simpa [R] using formalTransform_succ S n Y v
        have hderivT : deriv (formalTransform S (n + 1) Y) u =
            (formalDiagonal S Y)⁻¹ * deriv (fiberInv R) u := by
          rw [hTfun]
          simp
        have hdiagInv : formalDiagonal S Y * (formalDiagonal S Y)⁻¹ = 1 :=
          mul_inv_cancel₀ hdiag
        have hdiagOp : formalDiagonal S Y *
            (u * deriv (formalTransform S (n + 1) Y) u -
              formalTransform S (n + 1) Y u) = R u := by
          rw [hderivT, hTfun]
          calc
            formalDiagonal S Y *
                (u * ((formalDiagonal S Y)⁻¹ * deriv (fiberInv R) u) -
                  (formalDiagonal S Y)⁻¹ * fiberInv R u) =
                (formalDiagonal S Y * (formalDiagonal S Y)⁻¹) *
                  (u * deriv (fiberInv R) u - fiberInv R u) := by ring
            _ = R u := by rw [hdiagInv, one_mul, hInv]
        let eulerTerm : ℂ :=
          formalEuler S (fun Y' => formalTransform S n Y' u) Y -
            (n : ℂ) * formalTransform S n Y u
        let slopeSum : ℂ :=
          ∑ l ∈ Finset.range (n + 1),
            formalSlope S (n - l) Y * (u * deriv (formalTransform S l Y) u)
        have hRHS : formalTransformRHS S (formalTransform S) n Y u =
            formalForcing S (fun Y' h => formalTransformTrunc (formalTransform S) n Y' u h) n Y -
              eulerTerm - slopeSum := by
          rfl
        have hcoef : formalHCoef (n + 1)
            (fun h => formalTransformResidual S J Y u h) = 0 := by
          rw [formalTransformResidual_hcoef_succ S hρ₀ hρS hρ1 hη₀ hηS J hY hu hJ]
          calc
            eulerTerm + formalDiagonal S Y *
                (u * deriv (formalTransform S (n + 1) Y) u) + slopeSum -
                  formalDiagonal S Y * formalTransform S (n + 1) Y u -
                  formalForcing S (fun Y' h => formalTransformTrunc (formalTransform S) n Y' u h)
                    n Y =
                eulerTerm + formalDiagonal S Y *
                  (u * deriv (formalTransform S (n + 1) Y) u -
                    formalTransform S (n + 1) Y u) + slopeSum -
                  formalForcing S (fun Y' h => formalTransformTrunc (formalTransform S) n Y' u h)
                    n Y := by ring
            _ = eulerTerm + R u + slopeSum -
                formalForcing S (fun Y' h => formalTransformTrunc (formalTransform S) n Y' u h)
                  n Y := by rw [hdiagOp]
            _ = 0 := by
              change eulerTerm + formalTransformRHS S (formalTransform S) n Y u + slopeSum -
                formalForcing S (fun Y' h => formalTransformTrunc (formalTransform S) n Y' u h)
                  n Y = 0
              rw [hRHS]
              ring
        have hfact : ((n + 1).factorial : ℂ) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero (n + 1)
        unfold formalHCoef at hcoef
        rcases (div_eq_zero_iff.mp hcoef) with hzero | hzero
        · exact hzero
        · exact (hfact hzero).elim
  · intro h
    have hroomOpen : IsOpen (formalRoom S ρ₀ η₀) :=
      formalRoom_isOpen_residual S ρ₀ η₀
    have hzero (j : ℕ) : formalTransform S j Y 0 = formalGraph S j Y :=
      (formal_transform_at_zero S hρ₀ hρS hρ1 hη₀ hηS j Y hY).1
    have hfunEq (j : ℕ) :
        (fun Y' => formalTransform S j Y' 0) =ᶠ[𝓝 Y] formalGraph S j := by
      filter_upwards [hroomOpen.mem_nhds hY] with Y' hY'
      exact (formal_transform_at_zero S hρ₀ hρS hρ1 hη₀ hηS j Y' hY').1
    have hEuler (j : ℕ) :
        formalEuler S (fun Y' => formalTransform S j Y' 0) Y =
          formalEuler S (formalGraph S j) Y := by
      have hderiv : fderiv ℂ (fun Y' => formalTransform S j Y' 0) Y =
          fderiv ℂ (formalGraph S j) Y := (hfunEq j).fderiv_eq
      unfold formalEuler
      rw [hderiv]
    have hpartial : formalTransformPartial S J Y 0 h = formalGraphTrunc S J Y h := by
      unfold formalTransformPartial formalGraphTrunc
      apply Finset.sum_congr rfl
      intro j hj
      rw [hzero j]
    have hfirst :
        (∑ j ∈ Finset.range J, h ^ (j + 1) *
          (formalEuler S (fun Y' => formalTransform S j Y' 0) Y -
            (j : ℂ) * formalTransform S j Y 0)) =
        (∑ j ∈ Finset.range J, h ^ (j + 1) *
          (formalEuler S (formalGraph S j) Y - (j : ℂ) * formalGraph S j Y)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hEuler j, hzero j]
    unfold formalTransformResidual formalGraphResidual
    rw [hfirst, hpartial]
    simp

end Hilbert16.AdditiveA
