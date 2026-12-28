import Hilbert16.Blueprint.Elimination.CommonDomains.RootCenter
import Hilbert16.Blueprint.Elimination.CommonDomains.RootPerturbation
import Hilbert16.Blueprint.Elimination.CommonDomains.RootReplay
import Hilbert16.Blueprint.Elimination.CommonDomains.RootTube
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.EliminationNumerics.InverseDerivatives
import Hilbert16.EliminationNumerics.PowerBounds
import Hilbert16.EliminationNumerics.ReplayBranch
import Hilbert16.EliminationNumerics.ReplayCompare
import Hilbert16.EliminationNumerics.ReplayInverse
import Hilbert16.EliminationNumerics.ReplayMap
/-!
# Regular root replay on common power neighborhoods

For every member of a family of center roots and every sufficiently accurate
perturbation, the perturbed root is reconstructed on a source ball and a
trial tube whose power exponents are fixed in advance. The reconstructed root
is analytic, unique in the trial tube, regular, and agrees with the center
root to the requested power in every derivative through order `k`.
-/

noncomputable section

namespace Hilbert16.EliminationNumerics

open Set Filter Metric
open scoped Topology Nat
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The explicit per-step quantities of a replay, as sequences. -/
structure ReplayScales where
  C' : ℝ
  Kε : ℝ
  c : ℕ
  β : ℕ
  δ : ℕ
  T : ℕ
  N1 : ℕ
  Kp : ℕ
  CΨ : ℝ

namespace ReplayScales

variable (S : ReplayScales) (r : NumericalWidth)

def lJ (q : ℕ) : ℝ := S.C' * (r.value q ^ S.c)⁻¹
def ΛΦ (q : ℕ) : ℝ := S.C' * (r.value q ^ S.β)⁻¹
def ΛR (q : ℕ) : ℝ := S.C' * (r.value q ^ S.δ)⁻¹
def ε (q : ℕ) : ℝ := S.Kε * r.value q ^ S.T
def ρ (q : ℕ) : ℝ := r.value q ^ S.N1
def ΛG (q : ℕ) : ℝ := 1 + S.ΛΦ r q + S.ε r q
def lG (q : ℕ) : ℝ := 1 + 2 * S.lJ r q * (1 + S.ΛΦ r q + S.ε r q)
def H1 (q : ℕ) : ℝ := inverseKappa S.CΨ 1 * (S.lG r q * S.ΛG r q)
def hB (q : ℕ) : ℝ := S.ΛR r q + S.ρ r q +
  ∑ l ∈ Finset.range (S.Kp + 1), (inverseKappa S.CΨ l * (S.lG r q * S.ΛG r q) ^ l) ^ l
def ΛsB (q : ℕ) : ℝ := 1 + 2 ^ (S.Kp + 1) * (S.Kp ! * (1 + S.ΛR r q) ^ S.Kp)
def cc (q : ℕ) : ℝ := S.Kp ! * S.hB r q * S.ΛsB r q ^ S.Kp

theorem pb_lJ : PowerBounded r (S.lJ r) S.c := PowerBounded.invPow r S.C' S.c
theorem pb_ΛΦ : PowerBounded r (S.ΛΦ r) S.β := PowerBounded.invPow r S.C' S.β
theorem pb_ΛR : PowerBounded r (S.ΛR r) S.δ := PowerBounded.invPow r S.C' S.δ
theorem pb_ε : PowerBounded r (S.ε r) 0 := PowerBounded.mulPow r S.Kε S.T
theorem pb_ρ : PowerBounded r (S.ρ r) 0 := by
  have h : PowerBounded r (fun q => r.value q ^ S.N1) 0 := by
    simpa using PowerBounded.mulPow r 1 S.N1
  exact h

theorem pb_ΛG : PowerBounded r (S.ΛG r) S.β :=
  (((PowerBounded.const r 1).mono (Nat.zero_le _)).add (S.pb_ΛΦ r)).add
    ((S.pb_ε r).mono (Nat.zero_le _))

theorem pb_lG : PowerBounded r (S.lG r) (S.c + S.β) := by
  have h1 : PowerBounded r (fun q => 2 * S.lJ r q * (1 + S.ΛΦ r q + S.ε r q)) (S.c + S.β) :=
    ((S.pb_lJ r).const_mul 2).mul (S.pb_ΛG r)
  exact ((PowerBounded.const r 1).mono (Nat.zero_le _)).add h1

theorem pb_lGΛG : PowerBounded r (fun q => S.lG r q * S.ΛG r q) (S.c + S.β + S.β) :=
  (S.pb_lG r).mul (S.pb_ΛG r)

theorem pb_H1 : PowerBounded r (S.H1 r) (S.c + S.β + S.β) :=
  (S.pb_lGΛG r).const_mul _

theorem pb_hB : PowerBounded r (S.hB r) (S.δ + (S.c + S.β + S.β) * (S.Kp * S.Kp)) := by
  have hsum : PowerBounded r (fun q => ∑ l ∈ Finset.range (S.Kp + 1),
      (inverseKappa S.CΨ l * (S.lG r q * S.ΛG r q) ^ l) ^ l)
      (S.δ + (S.c + S.β + S.β) * (S.Kp * S.Kp)) := by
    refine PowerBounded.sum _ fun l hl => ?_
    have hl' : l ≤ S.Kp := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have h1 := (((S.pb_lGΛG r).pow l).const_mul (inverseKappa S.CΨ l)).pow l
    refine h1.mono ?_
    have : (S.c + S.β + S.β) * l * l ≤ (S.c + S.β + S.β) * (S.Kp * S.Kp) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hl' hl')
    omega
  exact (((S.pb_ΛR r).mono (by omega)).add ((S.pb_ρ r).mono (Nat.zero_le _))).add hsum

theorem pb_ΛsB : PowerBounded r (S.ΛsB r) (S.δ * S.Kp) := by
  have h1 : PowerBounded r (fun q => 1 + S.ΛR r q) S.δ :=
    ((PowerBounded.const r 1).mono (Nat.zero_le _)).add (S.pb_ΛR r)
  have h2 := ((h1.pow S.Kp).const_mul (S.Kp ! : ℝ)).const_mul ((2 : ℝ) ^ (S.Kp + 1))
  exact ((PowerBounded.const r 1).mono (Nat.zero_le _)).add h2

theorem pb_cc : PowerBounded r (S.cc r)
    (S.δ + (S.c + S.β + S.β) * (S.Kp * S.Kp) + S.δ * S.Kp * S.Kp) :=
  ((S.pb_hB r).const_mul (S.Kp ! : ℝ)).mul ((S.pb_ΛsB r).pow S.Kp)

end ReplayScales

end Hilbert16.EliminationNumerics

namespace Hilbert16.EliminationNumerics

open Set Filter Metric
open scoped Topology Nat
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- One replay step at a fixed index of the sequence, from explicit inequalities. -/
theorem replay_at {n p k a e c : ℕ} {b d : ℕ → ℕ} {r : NumericalWidth}
    (Cn : RootCenter n p k a e c b d r) {T : ℕ} (Pt : RootPerturbation Cn T)
    (β δ N1 sE tE acc : ℕ) {CΨ : ℝ} (hCΨ : 1 ≤ CΨ)
    (hΨ : ∀ i, i ≤ max k 2 + 1 →
      ∀ M ∈ closedBall (1 : Space (n + p) →L[ℝ] Space (n + p)) (1 / 2),
      ‖iteratedFDerivWithin ℝ i ContinuousLinearMap.inverse
        (ball (1 : Space (n + p) →L[ℝ] Space (n + p)) 1) M‖ ≤ CΨ)
    (hbβ : ∀ j, j ≤ max k 2 + 1 → b j ≤ β) (hdδ : ∀ j, j ≤ max k 2 + 1 → d j ≤ δ)
    (q : ℕ)
    (hest : ∀ z, z ∈ rootTube (Cn.anchor q) (Cn.root q)
        (min Cn.sourceConstant Pt.sourceConstant * r.value q ^ a)
        (min Cn.unknownConstant Pt.unknownConstant * r.value q ^ e) →
      z ∈ Pt.domain q ∧ ∀ j, j ≤ max k 2 + 1 →
        ‖iteratedFDeriv ℝ j (fun y => Pt.field q y - Cn.field q y) z‖ ≤
          Pt.constant * r.value q ^ T)
    (S : ReplayScales) (hS : S = ⟨max Cn.constant 1, Pt.constant, c, β, δ, T, N1, max k 2 + 1, CΨ⟩)
    (h1 : S.ρ r q ≤ min Cn.sourceConstant Pt.sourceConstant * r.value q ^ a)
    (h2 : S.ρ r q * (1 + S.ΛR r q) ≤ min Cn.unknownConstant Pt.unknownConstant * r.value q ^ e)
    (h3 : S.lJ r q * S.ε r q ≤ 1 / 2)
    (h4 : S.ρ r q * S.lG r q * S.ΛG r q ≤ 1 / 2)
    (h5 : r.value q ^ sE ≤ S.ρ r q / (4 * S.lG r q))
    (h6 : 3 * S.ε r q < S.ρ r q / (4 * S.lG r q))
    (h7 : r.value q ^ sE + S.ΛR r q * r.value q ^ sE < S.ρ r q)
    (h8 : r.value q ^ tE + S.ΛR r q * r.value q ^ sE < S.ρ r q)
    (h9 : r.value q ^ tE ≤ min Cn.unknownConstant Pt.unknownConstant * r.value q ^ e)
    (h10 : S.H1 r q * S.ε r q < r.value q ^ tE)
    (h11 : S.lJ r q * (S.ε r q + S.ΛΦ r q * (S.H1 r q * S.ε r q)) ≤ 1 / 2)
    (h12 : S.ε r q ≤ 1)
    (h13 : S.cc r q * S.ε r q ≤ r.value q ^ acc) :
    Nonempty (RootReplay Cn Pt q (1 * r.value q ^ sE) (1 * r.value q ^ tE)
      (2 * max Cn.constant 1 + 1) acc d) := by
  subst hS
  set rq := r.value q with hrq
  have hr0 : 0 < rq := r.positive q
  have hr1 : rq ≤ 1 := r.small q
  set C' := max Cn.constant 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hCC' : Cn.constant ≤ C' := le_max_left _ _
  set s0 := min Cn.sourceConstant Pt.sourceConstant
  set u0 := min Cn.unknownConstant Pt.unknownConstant
  have hs0 : 0 < s0 := lt_min Cn.sourceConstant_positive Pt.sourceConstant_positive
  have hu0 : 0 < u0 := lt_min Cn.unknownConstant_positive Pt.unknownConstant_positive
  have hball : ball (Cn.anchor q) (s0 * rq ^ a) ⊆ ball (Cn.anchor q) (Cn.sourceConstant * rq ^ a) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_pos hr0 a).le)
  have htube : rootTube (Cn.anchor q) (Cn.root q) (s0 * rq ^ a) (u0 * rq ^ e) ⊆
      rootTube (Cn.anchor q) (Cn.root q) (Cn.sourceConstant * rq ^ a)
        (Cn.unknownConstant * rq ^ e) :=
    rootTube_mono (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_pos hr0 a).le)
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_pos hr0 e).le)
  have hinvpow : ∀ m m', m ≤ m' → (rq ^ m)⁻¹ ≤ (rq ^ m')⁻¹ := fun m m' h =>
    inv_anti₀ (pow_pos hr0 _) (pow_le_pow_of_le_one hr0.le hr1 h)
  have hone : ∀ m, 1 ≤ (rq ^ m)⁻¹ := fun m =>
    (one_le_inv₀ (pow_pos hr0 m)).2 (pow_le_one₀ hr0.le hr1)
  let I : ReplayInput n p (max k 2 + 1) := {
    x₀ := Cn.anchor q
    root := Cn.root q
    Φ := Cn.field q
    Ψ := Pt.field q
    domΦ := Cn.domain q
    domΨ := Pt.domain q
    domΦ_open := Cn.domain_open q
    domΨ_open := Pt.domain_open q
    Φ_analytic := Cn.field_analytic q
    Ψ_analytic := Pt.field_analytic q
    Sx := s0 * rq ^ a
    Su := u0 * rq ^ e
    Sx_pos := by positivity
    Su_pos := by positivity
    root_analytic := (Cn.root_analytic q).mono hball
    tubeΦ := htube.trans (Cn.tube_inside q)
    tubeΨ := fun z hz => (hest z hz).1
    root_eq := fun x hx => Cn.root_equation q x (hball hx)
    J := Cn.jacobian q
    J_eq := fun x hx => Cn.jacobian_identity q x (hball hx)
    lJ := C' * (rq ^ c)⁻¹
    ΛΦ := C' * (rq ^ β)⁻¹
    ΛR := C' * (rq ^ δ)⁻¹
    ε := Pt.constant * rq ^ T
    lJ_ge := one_le_mul_of_one_le_of_one_le hC'1 (hone c)
    ΛΦ_ge := one_le_mul_of_one_le_of_one_le hC'1 (hone β)
    ΛR_ge := one_le_mul_of_one_le_of_one_le hC'1 (hone δ)
    ε_pos := mul_pos Pt.constant_positive (pow_pos hr0 T)
    J_bound := fun x hx => (Cn.inverse_bound q x (hball hx)).trans
      (mul_le_mul_of_nonneg_right hCC' (hone c |>.trans' zero_le_one))
    Φ_bound := fun j h1 h2 z hz => (Cn.field_bound q j h1 h2 z (htube hz)).trans
      (mul_le_mul hCC' (hinvpow _ _ (hbβ j h2)) (inv_pos.2 (pow_pos hr0 _)).le
        (by linarith))
    R_bound := fun j hj1 hj x hx => (Cn.root_bound q j hj1 hj x (hball hx)).trans
      (mul_le_mul hCC' (hinvpow _ _ (hdδ j hj)) (inv_pos.2 (pow_pos hr0 _)).le
        (by linarith))
    E_bound := fun j hj z hz => (hest z hz).2 j hj }
  have hρ : 0 < rq ^ N1 := pow_pos hr0 N1
  obtain ⟨H⟩ := exists_graphInverse I hCΨ hΨ (by omega) hρ h1 h2 h3 h4
  have hσ : 0 < rq ^ sE := pow_pos hr0 sE
  have hζ : inverseKappa CΨ 1 * (I.lG * I.ΛG) * I.ε < rq ^ tE := h10
  obtain ⟨Br, hrep⟩ := exists_branch I H (by omega) hρ h1 h2 hσ h5 h6 h7 h8 h9 hζ h11
  have hcomp := branch_comparison I H (k := k) (by omega) hρ h1 hσ h5 h6 h12
    fun y hy => (hrep y hy).2.1
  have hcc : compareConst I CΨ (rq ^ N1) * I.ε ≤ rq ^ acc := h13
  have hrad : ∀ R : ℝ, 1 * R = R := fun R => one_mul R
  have hcompB : ∀ j, j ≤ k → ∀ x ∈ ball (Cn.anchor q) (rq ^ sE),
      ‖iteratedFDeriv ℝ j (fun y => Br.B y - Cn.root q y) x‖ ≤ rq ^ acc := by
    intro j hj x hx
    have hev : (fun y => Br.B y - Cn.root q y) =ᶠ[𝓝 x]
        (fun y => unknownBlock (H.h (Fin.append y 0)) - I.root y) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      rw [(hrep y hy).1]
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    exact (hcomp x hx j hj).trans hcc
  have hσS : rq ^ sE ≤ s0 * rq ^ a := by
    have hlG : 1 ≤ I.lG := I.one_le_lG
    have : rq ^ N1 / (4 * I.lG) ≤ rq ^ N1 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    exact h5.trans (this.trans h1)
  refine ⟨{
    branch := Br.B
    analytic := by rw [hrad]; exact Br.analytic
    domain := fun x hx => I.tubeΨ (Br.in_tube x (by rwa [hrad] at hx))
    equation := fun x hx => Br.equation x (by rwa [hrad] at hx)
    inside_trial_tube := fun x hx => by
      rw [hrad]; exact lt_of_le_of_lt (Br.close x (by rwa [hrad] at hx)) hζ
    unique := fun x hx v hv hΨv => Br.unique x (by rwa [hrad] at hx) v (by rwa [hrad] at hv) hΨv
    comparison := fun j hj x hx => by
      rw [hrad] at hx
      refine (hcompB j hj x hx).trans ?_
      have : 0 ≤ rq ^ acc := (pow_pos hr0 acc).le
      nlinarith
    actual_bounds := fun j hj1 hj x hx => by
      rw [hrad] at hx
      have hxS : x ∈ ball I.x₀ I.Sx := ball_subset_ball hσS hx
      have hR : ContDiffAt ℝ j (Cn.root q) x :=
        (I.root_contDiffOn j).contDiffAt (isOpen_ball.mem_nhds hxS)
      have hB : ContDiffAt ℝ j Br.B x := (Br.analytic x hx).contDiffAt
      have hsplit : Br.B = fun y => Cn.root q y + (Br.B y - Cn.root q y) := by
        funext y; abel
      rw [hsplit, fun_iteratedFDeriv_add_apply hR (hB.sub hR)]
      have h1 := Cn.root_bound q j hj1 (by omega) x (hball hxS)
      have h2 := hcompB j hj x hx
      have h3 : rq ^ acc ≤ (rq ^ d j)⁻¹ := (pow_le_one₀ hr0.le hr1).trans (hone (d j))
      have h4 : Cn.constant * (rq ^ d j)⁻¹ ≤ C' * (rq ^ d j)⁻¹ :=
        mul_le_mul_of_nonneg_right hCC' (inv_pos.2 (pow_pos hr0 _)).le
      have h5 := hone (d j)
      calc _ ≤ ‖iteratedFDeriv ℝ j (Cn.root q) x‖ +
            ‖iteratedFDeriv ℝ j (fun y => Br.B y - Cn.root q y) x‖ := norm_add_le _ _
        _ ≤ C' * (rq ^ d j)⁻¹ + (rq ^ d j)⁻¹ := by linarith
        _ ≤ (2 * C' + 1) * (rq ^ d j)⁻¹ := by nlinarith
    jacobian_regular := fun x hx => by
      obtain ⟨J', hJ', hJs⟩ := Br.jacobian x (by rwa [hrad] at hx)
      refine ⟨J', hJ', hJs.trans ?_⟩
      have : 2 * I.lJ = 2 * C' * (rq ^ c)⁻¹ := by simp [I]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_pos.2 (pow_pos hr0 c)).le }⟩

end Hilbert16.EliminationNumerics

namespace Hilbert16.EliminationNumerics

open Set Filter Metric
open scoped Topology Nat
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem pow_split (x : ℝ) {Y X : ℕ} (h : Y ≤ X) : x ^ X = x ^ Y * x ^ (X - Y) := by
  rw [← pow_add]; congr 1; omega

theorem eventually_pow_le (r : NumericalWidth) {g : ℕ} (hg : 0 < g) {M : ℝ} (hM : 0 < M) :
    ∀ᶠ q in atTop, r.value q ^ g ≤ M := by
  filter_upwards [(PowerBounded.const r 1).eventually_mul_pow_le hg hM] with q hq
  simpa using hq

end Hilbert16.EliminationNumerics

namespace Hilbert16.Blueprint.Packages

open Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics Filter Metric Set
open scoped Topology Nat

theorem regular_replay_common_domains_proof {ι : Type} {n p k a e c : ℕ}
    {b d : ℕ → ℕ} (r : NumericalWidth)
    (centers : ι → RootCenter n p k a e c b d r)
    (perturbations : ∀ i T, RootPerturbation (centers i) T) :
    ∃ (sourceExponent trialExponent : ℕ) (derivativeExponent : ℕ → ℕ)
      (neededAccuracy : ℕ → ℕ),
      a < sourceExponent ∧ e < trialExponent ∧
      ∀ (accuracy : ℕ) (i : ι) (T : ℕ), neededAccuracy accuracy ≤ T →
        ∃ (sourceConstant trialConstant constant : ℝ),
          0 < sourceConstant ∧ 0 < trialConstant ∧ 0 < constant ∧
          ∀ᶠ q in atTop,
            Metric.ball ((centers i).anchor q) (sourceConstant * r.value q ^ sourceExponent) ⊆
              Metric.ball ((centers i).anchor q)
                (min (centers i).sourceConstant (perturbations i T).sourceConstant *
                  r.value q ^ a) ∧
            trialConstant * r.value q ^ trialExponent ≤
              min (centers i).unknownConstant (perturbations i T).unknownConstant *
                r.value q ^ e ∧
            Nonempty (RootReplay (centers i) (perturbations i T) q
              (sourceConstant * r.value q ^ sourceExponent)
              (trialConstant * r.value q ^ trialExponent) constant accuracy
                derivativeExponent) := by
  set Kp := max k 2 + 1 with hKp
  set β := ∑ j ∈ Finset.range (Kp + 1), b j with hβ
  set δ := ∑ j ∈ Finset.range (Kp + 1), d j with hδ
  have hbβ : ∀ j, j ≤ Kp → b j ≤ β := fun j hj =>
    Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  have hdδ : ∀ j, j ≤ Kp → d j ≤ δ := fun j hj =>
    Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  set N1 := a + e + c + 2 * β + δ + 1 with hN1
  set sE := N1 + c + β + δ + 1 with hsE
  set tE := N1 + 1 with htE
  set Pc := δ + (c + β + β) * (Kp * Kp) + δ * Kp * Kp with hPc
  obtain ⟨CΨ, hCΨ, hΨ⟩ := inverse_derivative_bounds (E := Space (n + p)) Kp
  refine ⟨sE, tE, d, fun acc => acc + Pc + tE + N1 + 2 * c + 3 * β + 2, by omega, by omega, ?_⟩
  intro acc i T hT
  have hT' : acc + Pc + tE + N1 + 2 * c + 3 * β + 2 ≤ T := hT
  clear hT
  set Cn := centers i
  set Pt := perturbations i T
  set C' := max Cn.constant 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  set s0 := min Cn.sourceConstant Pt.sourceConstant
  set u0 := min Cn.unknownConstant Pt.unknownConstant
  have hs0 : 0 < s0 := lt_min Cn.sourceConstant_positive Pt.sourceConstant_positive
  have hu0 : 0 < u0 := lt_min Cn.unknownConstant_positive Pt.unknownConstant_positive
  have hKε := Pt.constant_positive
  set S : ReplayScales := ⟨C', Pt.constant, c, β, δ, T, N1, Kp, CΨ⟩ with hSdef
  refine ⟨1, 1, 2 * C' + 1, one_pos, one_pos, by positivity, ?_⟩
  have hSc : S.c = c := rfl
  have hSβ : S.β = β := rfl
  have hSδ : S.δ = δ := rfl
  have hSKp : S.Kp = Kp := rfl
  -- Power bounds for the auxiliary sequences.
  have pbR1 : PowerBounded r (fun q => 1 + S.ΛR r q) δ :=
    ((PowerBounded.const r 1).mono (Nat.zero_le _)).add (S.pb_ΛR r)
  -- Eventual inequalities.
  have e1 := eventually_pow_le r (g := N1 - a) (by omega) hs0
  have e2 := pbR1.eventually_mul_pow_le (g := N1 - e) (by omega) hu0
  have e3 := ((S.pb_lJ r).const_mul Pt.constant).eventually_mul_pow_le (g := T) (by omega)
    (by norm_num : (0 : ℝ) < 1 / 2)
  have e4 := (S.pb_lGΛG r).eventually_mul_pow_le (g := N1) (by omega)
    (by norm_num : (0 : ℝ) < 1 / 2)
  have e5 := ((S.pb_lG r).const_mul 4).eventually_mul_pow_le (g := sE - N1) (by omega) one_pos
  have e6 := (((S.pb_lG r).const_mul Pt.constant).const_mul 12).eventually_mul_pow_lt
    (g := T - N1) (by omega) one_pos
  have e7 := pbR1.eventually_mul_pow_lt (g := sE - N1) (by omega) one_pos
  have e8a := eventually_pow_le r (g := tE - N1) (by omega) (by norm_num : (0 : ℝ) < 1 / 3)
  have e8b := (S.pb_ΛR r).eventually_mul_pow_le (g := sE - N1) (by omega)
    (by norm_num : (0 : ℝ) < 1 / 3)
  have e9 := eventually_pow_le r (g := tE - e) (by omega) hu0
  have e10 := ((S.pb_H1 r).const_mul Pt.constant).eventually_mul_pow_lt (g := T - tE)
    (by omega) one_pos
  have pb11 : PowerBounded r (fun q => Pt.constant * (S.lJ r q * (1 + S.ΛΦ r q * S.H1 r q)))
      (c + (β + (c + β + β))) :=
    ((S.pb_lJ r).mul (((PowerBounded.const r 1).mono (Nat.zero_le _)).add
      ((S.pb_ΛΦ r).mul (S.pb_H1 r)))).const_mul _
  have e11 := pb11.eventually_mul_pow_le (g := T) (by omega) (by norm_num : (0 : ℝ) < 1 / 2)
  have e12 := (PowerBounded.const r Pt.constant).eventually_mul_pow_le (g := T) (by omega)
    one_pos
  have pbcc : PowerBounded r (S.cc r) Pc := by
    have h := S.pb_cc r
    rw [hSc, hSβ, hSδ, hSKp] at h
    exact h
  have e13 := (pbcc.const_mul Pt.constant).eventually_mul_pow_le (g := T - acc)
    (by omega) one_pos
  have e14 := eventually_pow_le r (g := sE - a) (by omega) hs0
  filter_upwards [Pt.estimates, e1, e2, e3, e4, e5, e6, e7, e8a, e8b, e9, e10, e11, e12, e13,
    e14] with q hest h1 h2 h3 h4 h5 h6 h7 h8a h8b h9 h10 h11 h12 h13 h14
  set rq := r.value q with hrq
  have hr0 : 0 < rq := r.positive q
  have hρ : S.ρ r q = rq ^ N1 := rfl
  have hε : S.ε r q = Pt.constant * rq ^ T := rfl
  have hlG1 : 1 ≤ S.lG r q := by
    have : 0 ≤ 2 * S.lJ r q * (1 + S.ΛΦ r q + S.ε r q) := by
      unfold ReplayScales.lJ ReplayScales.ΛΦ ReplayScales.ε; positivity
    unfold ReplayScales.lG; linarith
  have hσ14 : rq ^ sE ≤ s0 * rq ^ a := by
    rw [pow_split rq (show a ≤ sE by omega)]
    have := mul_le_mul_of_nonneg_left h14 (pow_pos hr0 a).le
    simpa [mul_comm] using this
  have hτ9 : rq ^ tE ≤ u0 * rq ^ e := by
    rw [pow_split rq (show e ≤ tE by omega)]
    have := mul_le_mul_of_nonneg_left h9 (pow_pos hr0 e).le
    simpa [mul_comm] using this
  refine ⟨ball_subset_ball (by rw [one_mul]; exact hσ14), by rw [one_mul]; exact hτ9, ?_⟩
  refine replay_at Cn Pt β δ N1 sE tE acc hCΨ hΨ hbβ hdδ q hest S rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hτ9 ?_ ?_ ?_ ?_
  · -- ρ ≤ s0 r^a
    rw [hρ, pow_split rq (show a ≤ N1 by omega)]
    have := mul_le_mul_of_nonneg_left h1 (pow_pos hr0 a).le
    simpa [mul_comm] using this
  · -- ρ (1 + ΛR) ≤ u0 r^e
    rw [hρ, pow_split rq (show e ≤ N1 by omega)]
    have := mul_le_mul_of_nonneg_left h2 (pow_pos hr0 e).le
    nlinarith
  · -- lJ ε ≤ 1/2
    rw [hε]; nlinarith
  · -- ρ lG ΛG ≤ 1/2
    rw [hρ]; nlinarith
  · -- σ ≤ ρ / (4 lG)
    rw [hρ, le_div_iff₀ (by positivity), pow_split rq (show N1 ≤ sE by omega)]
    have := mul_le_mul_of_nonneg_left h5 (pow_pos hr0 N1).le
    nlinarith
  · -- 3 ε < ρ / (4 lG)
    rw [hρ, lt_div_iff₀ (by positivity), hε, pow_split rq (show N1 ≤ T by omega)]
    have := mul_lt_mul_of_pos_left h6 (pow_pos hr0 N1)
    have hq : 3 * (Pt.constant * (rq ^ N1 * rq ^ (T - N1))) * (4 * S.lG r q) =
        rq ^ N1 * (12 * (Pt.constant * S.lG r q) * rq ^ (T - N1)) := by ring
    rw [hq]; linarith
  · -- σ + ΛR σ < ρ
    rw [hρ, pow_split rq (show N1 ≤ sE by omega)]
    have := mul_lt_mul_of_pos_left h7 (pow_pos hr0 N1)
    have hq : rq ^ N1 * rq ^ (sE - N1) + S.ΛR r q * (rq ^ N1 * rq ^ (sE - N1)) =
        rq ^ N1 * ((1 + S.ΛR r q) * rq ^ (sE - N1)) := by ring
    rw [hq]; linarith
  · -- τ + ΛR σ < ρ
    rw [hρ, pow_split rq (show N1 ≤ sE by omega), pow_split rq (show N1 ≤ tE by omega)]
    have ha := mul_le_mul_of_nonneg_left h8a (pow_pos hr0 N1).le
    have hb := mul_le_mul_of_nonneg_left h8b (pow_pos hr0 N1).le
    have hp := pow_pos hr0 N1
    have hq : S.ΛR r q * (rq ^ N1 * rq ^ (sE - N1)) =
        rq ^ N1 * (S.ΛR r q * rq ^ (sE - N1)) := by ring
    rw [hq]; linarith
  · -- H1 ε < τ
    rw [hε, pow_split rq (show tE ≤ T by omega)]
    have := mul_lt_mul_of_pos_left h10 (pow_pos hr0 tE)
    have hq : S.H1 r q * (Pt.constant * (rq ^ tE * rq ^ (T - tE))) =
        rq ^ tE * (Pt.constant * S.H1 r q * rq ^ (T - tE)) := by ring
    rw [hq]; linarith
  · -- Jacobian smallness
    rw [hε]
    have hq : S.lJ r q * (Pt.constant * rq ^ T + S.ΛΦ r q * (S.H1 r q * (Pt.constant * rq ^ T))) =
        Pt.constant * (S.lJ r q * (1 + S.ΛΦ r q * S.H1 r q)) * rq ^ T := by ring
    rw [hq]; exact h11
  · -- ε ≤ 1
    rw [hε]; exact h12
  · -- comparison accuracy
    rw [hε, pow_split rq (show acc ≤ T by omega)]
    have := mul_le_mul_of_nonneg_left h13 (pow_pos hr0 acc).le
    have hq : S.cc r q * (Pt.constant * (rq ^ acc * rq ^ (T - acc))) =
        rq ^ acc * (Pt.constant * S.cc r q * rq ^ (T - acc)) := by ring
    rw [hq]; linarith

#print axioms regular_replay_common_domains_proof

end Hilbert16.Blueprint.Packages
