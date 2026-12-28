import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalGraphGevrey
import Hilbert16.AdditiveA.Pending.FormalSlopeAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
/-! # The slope truncation residual vanishes to the truncation order -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `φ h = formalStateSlope S Y (P_J h) - ∑_{j<J} s_j h ^ j` with
`P_J = formalGraphTrunc S J Y` and `s_j = formalSlope S j Y =
iteratedDeriv j (h ↦ formalStateSlope S Y (P_{j+1} h)) 0 / j!`, where
`P_{j+1} = (formalGraphState S j).1 Y` (`formalGraphState_fst`). For `k < J`:
`P_J - P_{k+1} = O (h ^ (k+1))` (a polynomial with no monomials of degree `≤ k`), and
`v ↦ formalStateSlope S Y v` is analytic near `0` (derivative of the analytic field, as in
`formal_slope_analytic`), so `formalStateSlope S Y (P_J h) - formalStateSlope S Y (P_{k+1} h)
= O (h ^ (k+1))` (mean value / analytic composition), and its `k`-th derivative at `0` vanishes.
Hence `iteratedDeriv k (h ↦ formalStateSlope S Y (P_J h)) 0 = k! s_k`, which is the `k`-th
derivative of the polynomial `∑_{j<J} s_j h ^ j` at `0`. -/

private theorem iteratedDeriv_comp_congr (n : ℕ) (g p q : ℂ → ℂ)
    (hg : AnalyticAt ℂ g (p 0)) (hp : AnalyticAt ℂ p 0) (hq : AnalyticAt ℂ q 0)
    (hpq0 : p 0 = q 0)
    (hjet : ∀ i ≤ n, iteratedDeriv i p 0 = iteratedDeriv i q 0) :
    ∀ i ≤ n, iteratedDeriv i (g ∘ p) 0 = iteratedDeriv i (g ∘ q) 0 := by
  revert hg hp hq hpq0 hjet
  induction n generalizing g p q with
  | zero =>
      intro hg hp hq hpq0 hjet
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      simpa only [iteratedDeriv_zero, Function.comp_apply] using congrArg g hpq0
  | succ n ih =>
      intro hg hp hq hpq0 hjet
      have hjet' : ∀ i ≤ n, iteratedDeriv i p 0 = iteratedDeriv i q 0 := by
        intro i hi
        exact hjet i (by omega)
      have houter : ∀ i ≤ n, iteratedDeriv i (deriv g ∘ p) 0 =
          iteratedDeriv i (deriv g ∘ q) 0 := by
        simpa [Function.comp_def] using
          (ih (deriv g) p q hg.deriv hp hq hpq0 hjet')
      have hinner : ∀ i ≤ n, iteratedDeriv i (deriv p) 0 = iteratedDeriv i (deriv q) 0 := by
        intro i hi
        simpa only [iteratedDeriv_succ'] using hjet (i + 1) (by omega)
      have hgAtQ : AnalyticAt ℂ g (q 0) := by
        rw [← hpq0]
        exact hg
      obtain ⟨Ug, hUg, hgUg⟩ := hg.exists_mem_nhds_analyticOnNhd
      have hgp : ∀ᶠ z in nhds (0 : ℂ), p z ∈ Ug := hp.continuousAt.eventually hUg
      obtain ⟨Uq, hUq, hgqUq⟩ := hgAtQ.exists_mem_nhds_analyticOnNhd
      have hgq : ∀ᶠ z in nhds (0 : ℂ), q z ∈ Uq := hq.continuousAt.eventually hUq
      have hderivP : deriv (g ∘ p) =ᶠ[nhds (0 : ℂ)]
          fun z => deriv g (p z) * deriv p z := by
        filter_upwards [hp.eventually_analyticAt, hgp] with z hpz hgz
        exact deriv_comp (h := p) (h₂ := g) (x := z)
          (hgUg (p z) hgz).differentiableAt hpz.differentiableAt
      have hderivQ : deriv (g ∘ q) =ᶠ[nhds (0 : ℂ)]
          fun z => deriv g (q z) * deriv q z := by
        filter_upwards [hq.eventually_analyticAt, hgq] with z hqz hgz
        exact deriv_comp (h := q) (h₂ := g) (x := z)
          (hgqUq (q z) hgz).differentiableAt hqz.differentiableAt
      have houterP : AnalyticAt ℂ (fun z => deriv g (p z)) 0 := hg.deriv.comp hp
      have houterQ : AnalyticAt ℂ (fun z => deriv g (q z)) 0 := hgAtQ.deriv.comp hq
      have hinnerP : AnalyticAt ℂ (deriv p) 0 := hp.deriv
      have hinnerQ : AnalyticAt ℂ (deriv q) 0 := hq.deriv
      have hprod : iteratedDeriv n (fun z => deriv g (p z) * deriv p z) 0 =
          iteratedDeriv n (fun z => deriv g (q z) * deriv q z) 0 := by
        calc
          iteratedDeriv n (fun z => deriv g (p z) * deriv p z) 0 =
              ∑ i ∈ Finset.range (n + 1), n.choose i *
                iteratedDeriv i (fun z => deriv g (p z)) 0 *
                iteratedDeriv (n - i) (deriv p) 0 :=
              iteratedDeriv_mul houterP.contDiffAt hinnerP.contDiffAt
          _ = ∑ i ∈ Finset.range (n + 1), n.choose i *
                iteratedDeriv i (fun z => deriv g (q z)) 0 *
                iteratedDeriv (n - i) (deriv q) 0 := by
              apply Finset.sum_congr rfl
              intro i hi
              have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have houteri : iteratedDeriv i (fun z => deriv g (p z)) 0 =
                  iteratedDeriv i (fun z => deriv g (q z)) 0 := by
                simpa only [Function.comp_def] using houter i hin
              rw [houteri, hinner (n - i) (Nat.sub_le _ _)]
          _ = iteratedDeriv n (fun z => deriv g (q z) * deriv q z) 0 :=
              (iteratedDeriv_mul houterQ.contDiffAt hinnerQ.contDiffAt).symm
      intro i hi
      by_cases hin : i ≤ n
      · exact ih g p q hg hp hq hpq0 hjet' i hin
      · have hii : i = n + 1 := by omega
        subst i
        calc
          iteratedDeriv (n + 1) (g ∘ p) 0 = iteratedDeriv n (deriv (g ∘ p)) 0 := by
            rw [iteratedDeriv_succ']
          _ = iteratedDeriv n (fun z => deriv g (p z) * deriv p z) 0 :=
            hderivP.iteratedDeriv_eq n
          _ = iteratedDeriv n (fun z => deriv g (q z) * deriv q z) 0 := hprod
          _ = iteratedDeriv n (deriv (g ∘ q)) 0 := (hderivQ.iteratedDeriv_eq n).symm
          _ = iteratedDeriv (n + 1) (g ∘ q) 0 := by rw [iteratedDeriv_succ']

private theorem iteratedDeriv_powerSum_of_lt (c : ℕ → ℂ) (k J : ℕ) (hk : k < J) :
    iteratedDeriv k (fun z : ℂ => ∑ j ∈ Finset.range J, c j * z ^ j) 0 =
      (k.factorial : ℂ) * c k := by
  calc
    iteratedDeriv k (fun z : ℂ => ∑ j ∈ Finset.range J, c j * z ^ j) 0 =
        ∑ j ∈ Finset.range J, iteratedDeriv k (fun z : ℂ => c j * z ^ j) 0 := by
      apply iteratedDeriv_fun_sum
      intro j hj
      fun_prop
    _ = (k.factorial : ℂ) * c k := by
      simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      rw [Finset.sum_eq_single k]
      · simp
        ring
      · intro j hj hne
        have hkj : k ≠ j := fun he => hne he.symm
        simp [hkj]
      · intro hk'
        exact (hk' (Finset.mem_range.mpr hk)).elim

private theorem iteratedDeriv_formalGraphTrunc_of_lt (S : AdditiveASpec) (J : ℕ)
    (Y : FormalPoint S) (k : ℕ) (hk : k < J) :
    iteratedDeriv k (fun h => formalGraphTrunc S J Y h) 0 =
      (k.factorial : ℂ) * formalGraph S k Y := by
  simpa [formalGraphTrunc] using
    (iteratedDeriv_powerSum_of_lt (fun j => formalGraph S j Y) k J hk)

/-- The slope of the field along the formal graph truncation of order `J`
agrees with the slope truncation of order `J` up to order `J` in `h`. -/
theorem formal_slope_residual_order (S : AdditiveASpec) {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) (J : ℕ) {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ₀ η₀) :
    ∀ k < J, iteratedDeriv k (fun h => formalStateSlope S Y (formalGraphTrunc S J Y h) -
      ∑ j ∈ Finset.range J, formalSlope S j Y * h ^ j) 0 = 0 := by
  intro k hk
  let p : ℂ → ℂ := fun h => formalGraphTrunc S J Y h
  let q : ℂ → ℂ := fun h => formalGraphTrunc S (k + 1) Y h
  have hp : AnalyticAt ℂ p 0 := by
    dsimp [p, formalGraphTrunc]
    fun_prop
  have hq : AnalyticAt ℂ q 0 := by
    dsimp [q, formalGraphTrunc]
    fun_prop
  have hp0 : p 0 = 0 := by
    change ∑ j ∈ Finset.range J, formalGraph S j Y * (0 : ℂ) ^ j = 0
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hj0 : j = 0
    · subst j
      simp [formalGraph_zero]
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      simp [formalGraph_zero, hj0, zero_pow (by omega : j ≠ 0)]
  have hq0 : q 0 = 0 := by
    change ∑ j ∈ Finset.range (k + 1), formalGraph S j Y * (0 : ℂ) ^ j = 0
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hj0 : j = 0
    · subst j
      simp [formalGraph_zero]
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      simp [formalGraph_zero, hj0, zero_pow (by omega : j ≠ 0)]
  have hjet : ∀ i ≤ k, iteratedDeriv i p 0 = iteratedDeriv i q 0 := by
    intro i hi
    have hp' := iteratedDeriv_formalGraphTrunc_of_lt S J Y i (by omega)
    have hq' := iteratedDeriv_formalGraphTrunc_of_lt S (k + 1) Y i (by omega)
    simpa [p, q] using hp'.trans hq'.symm
  let X : ComplexSpace S.slow.count := fun i =>
    Y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))
  let X' : ComplexSpace (S.slow.count + 1) := fun i =>
    Y (Fin.castAdd S.ordinaryDimension i)
  let η : ComplexSpace S.ordinaryDimension := fun i =>
    Y (Fin.natAdd (S.slow.count + 1) i)
  have hXle : ‖X‖ ≤ ‖X'‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm X' (Fin.castAdd 1 i)
  have hX : ‖X‖ < S.profileRadius := hXle.trans_lt (hY.1.trans_le hρS)
  have hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius := hY.2.trans_le hηS
  have hargs0 : formalFieldArgs S Y 0 ∈ S.field.domain := by
    change Fin.append (Fin.append X (fun _ : Fin 1 => (0 : ℂ))) η ∈ S.field.domain
    exact S.larger_room X 0 η hX (by simpa using S.stateRadius_positive) hη
  let e : FormalPoint S := Fin.append
    (Fin.append (fun _ : Fin S.slow.count => (0 : ℂ)) (fun _ : Fin 1 => (1 : ℂ)))
    (fun _ : Fin S.ordinaryDimension => (0 : ℂ))
  have hargs_affine (v : ℂ) :
      formalFieldArgs S Y v = formalFieldArgs S Y 0 + v • e := by
    funext i
    cases i using Fin.addCases with
    | left i =>
      cases i using Fin.addCases with
      | left i => simp [formalFieldArgs, e, Fin.append]
      | right i => simp [formalFieldArgs, e, Fin.append]
    | right i => simp [formalFieldArgs, e, Fin.append]
  have hargs : AnalyticAt ℂ (fun v : ℂ => formalFieldArgs S Y v) 0 := by
    have heq : (fun v : ℂ => formalFieldArgs S Y v) =
        fun v => formalFieldArgs S Y 0 + v • e := by
      funext v
      exact hargs_affine v
    rw [heq]
    fun_prop
  have hfield : AnalyticAt ℂ (fun v : ℂ => formalField S Y v) 0 := by
    have h := (S.field.analytic _ hargs0).comp hargs
    simpa [formalField, Function.comp_def] using h
  have hslope : AnalyticAt ℂ (formalStateSlope S Y) 0 := by
    change AnalyticAt ℂ (deriv (formalField S Y)) 0
    exact hfield.deriv
  have hgp : AnalyticAt ℂ (formalStateSlope S Y) (p 0) := by
    rw [hp0]
    exact hslope
  have hpq0 : p 0 = q 0 := hp0.trans hq0.symm
  have hcompAll :=
    iteratedDeriv_comp_congr k (formalStateSlope S Y) p q hgp hp hq hpq0 hjet
  have hcomp : iteratedDeriv k (fun h => formalStateSlope S Y (p h)) 0 =
      iteratedDeriv k (fun h => formalStateSlope S Y (q h)) 0 := by
    simpa [Function.comp_def] using
      hcompAll k le_rfl
  have hcompSlope : iteratedDeriv k (fun h => formalStateSlope S Y (p h)) 0 =
      (k.factorial : ℂ) * formalSlope S k Y := by
    calc
      iteratedDeriv k (fun h => formalStateSlope S Y (p h)) 0 =
          iteratedDeriv k (fun h => formalStateSlope S Y (q h)) 0 := hcomp
      _ = iteratedDeriv k
          (fun h => formalStateSlope S Y ((formalGraphState S k).1 Y h)) 0 := by
        congr 1
        funext h
        simp [q, formalGraphTrunc, formalGraphState_fst]
      _ = (k.factorial : ℂ) * formalSlope S k Y := by
        unfold formalSlope
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  have hpoly := iteratedDeriv_powerSum_of_lt (fun j => formalSlope S j Y) k J hk
  have hresCont : ContDiffAt ℂ (k : WithTop ℕ∞)
      (fun h => formalStateSlope S Y (p h)) 0 := (hgp.comp hp).contDiffAt
  have hpolyCont : ContDiffAt ℂ (k : WithTop ℕ∞)
      (fun h => ∑ j ∈ Finset.range J, formalSlope S j Y * h ^ j) 0 := by
    fun_prop
  change iteratedDeriv k
      ((fun h => formalStateSlope S Y (p h)) -
        (fun h => ∑ j ∈ Finset.range J, formalSlope S j Y * h ^ j)) 0 = 0
  rw [iteratedDeriv_sub hresCont hpolyCont, hcompSlope, hpoly]
  ring

end Hilbert16.AdditiveA
