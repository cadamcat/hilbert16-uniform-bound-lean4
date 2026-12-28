import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-!
# The entering speed of a band along a path that follows the free-node rules
-/

set_option maxHeartbeats 1000000

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- An exponential beats a linear term and a polynomial in the exponent, beyond an explicit threshold. -/
private theorem freeRulesAuxExpPoly (A c : ℝ) (hA : 0 ≤ A) (N : ℕ) :
    ∃ F0 : ℝ, 1 ≤ F0 ∧ ∀ F : ℝ, F0 ≤ F →
      Real.log (2 + A * Real.exp F * (1 + F) ^ N) + F + c ≤ Real.exp F / (1 + F) ^ N := by
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = Real.log (2 + A) + c := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = |K0| + N + 2 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hfac : (0 : ℝ) < ((N + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  refine ⟨max 1 (C * 2 ^ (N + 1) * ((N + 2).factorial : ℝ)), le_max_left _ _, ?_⟩
  intro F hF
  have hFF : C * 2 ^ (N + 1) * ((N + 2).factorial : ℝ) ≤ F := le_trans (le_max_right _ _) hF
  have hF1 : 1 ≤ F := le_trans (le_max_left _ _) hF
  have hF0 : 0 ≤ F := by linarith
  have h1F : (1 : ℝ) ≤ 1 + F := by linarith
  have hexp1 : 1 ≤ Real.exp F := by linarith [Real.add_one_le_exp F]
  have hpow1 : (1 : ℝ) ≤ (1 + F) ^ N := one_le_pow₀ h1F
  have hpowpos : 0 < (1 + F) ^ N := by positivity
  have h2A : (0 : ℝ) < 2 + A := by linarith
  have hYle : 2 + A * Real.exp F * (1 + F) ^ N ≤ (2 + A) * Real.exp F * (1 + F) ^ N := by
    have hep : 1 ≤ Real.exp F * (1 + F) ^ N := one_le_mul_of_one_le_of_one_le hexp1 hpow1
    have e1 : (2 + A) * Real.exp F * (1 + F) ^ N
        = 2 * (Real.exp F * (1 + F) ^ N) + A * Real.exp F * (1 + F) ^ N := by ring
    rw [e1]
    linarith
  have hYpos : 0 < 2 + A * Real.exp F * (1 + F) ^ N := by
    have : 0 ≤ A * Real.exp F * (1 + F) ^ N :=
      mul_nonneg (mul_nonneg hA (Real.exp_pos F).le) hpowpos.le
    linarith
  have hlogY : Real.log (2 + A * Real.exp F * (1 + F) ^ N) ≤
      Real.log (2 + A) + F + N * Real.log (1 + F) := by
    have h := Real.log_le_log hYpos hYle
    have e2 : Real.log ((2 + A) * Real.exp F * (1 + F) ^ N) =
        Real.log (2 + A) + F + N * Real.log (1 + F) := by
      rw [Real.log_mul (mul_pos h2A (Real.exp_pos F)).ne' hpowpos.ne',
        Real.log_mul h2A.ne' (Real.exp_pos F).ne', Real.log_exp, Real.log_pow]
    linarith
  have hlog1 : Real.log (1 + F) ≤ F := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + F by linarith)
    linarith
  have hNlog : (N : ℝ) * Real.log (1 + F) ≤ N * F :=
    mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg N)
  have hK0le : K0 ≤ |K0| * (1 + F) := by
    have h1 : |K0| ≤ |K0| * (1 + F) := le_mul_of_one_le_right (abs_nonneg _) h1F
    linarith [le_abs_self K0]
  have hNF : (N : ℝ) * F ≤ (N : ℝ) * (1 + F) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)
  have hlin : K0 + ((N : ℝ) * F + 2 * F) ≤ C * (1 + F) := by
    have e3 : C * (1 + F) = |K0| * (1 + F) + ((N : ℝ) * (1 + F) + 2 * (1 + F)) := by
      rw [hC]; ring
    rw [e3]
    linarith
  have h2F : 1 + F ≤ 2 * F := by linarith
  have hpow : (1 + F) ^ (N + 1) ≤ 2 ^ (N + 1) * F ^ (N + 1) := by
    calc (1 + F) ^ (N + 1) ≤ (2 * F) ^ (N + 1) := pow_le_pow_left₀ (by linarith) h2F _
      _ = 2 ^ (N + 1) * F ^ (N + 1) := mul_pow _ _ _
  have key : C * 2 ^ (N + 1) * F ^ (N + 1) * ((N + 2).factorial : ℝ) ≤ F ^ (N + 2) := by
    calc C * 2 ^ (N + 1) * F ^ (N + 1) * ((N + 2).factorial : ℝ)
        = (C * 2 ^ (N + 1) * ((N + 2).factorial : ℝ)) * F ^ (N + 1) := by ring
      _ ≤ F * F ^ (N + 1) := mul_le_mul_of_nonneg_right hFF (by positivity)
      _ = F ^ (N + 2) := by ring
  have hexp : F ^ (N + 2) / ((N + 2).factorial : ℝ) ≤ Real.exp F :=
    Real.pow_div_factorial_le_exp F hF0 (N + 2)
  have hmid : C * 2 ^ (N + 1) * F ^ (N + 1) ≤ F ^ (N + 2) / ((N + 2).factorial : ℝ) := by
    rw [le_div_iff₀ hfac]
    exact key
  have hmid2 : C * 2 ^ (N + 1) * F ^ (N + 1) ≤ Real.exp F := le_trans hmid hexp
  have hCpow : C * (1 + F) ^ (N + 1) ≤ Real.exp F := by
    have h3 : C * (1 + F) ^ (N + 1) ≤ C * (2 ^ (N + 1) * F ^ (N + 1)) :=
      mul_le_mul_of_nonneg_left hpow hC0
    have e4 : C * (2 ^ (N + 1) * F ^ (N + 1)) = C * 2 ^ (N + 1) * F ^ (N + 1) := by ring
    linarith
  have hfinal : C * (1 + F) ≤ Real.exp F / (1 + F) ^ N := by
    rw [le_div_iff₀ hpowpos]
    calc C * (1 + F) * (1 + F) ^ N = C * (1 + F) ^ (N + 1) := by ring
      _ ≤ Real.exp F := hCpow
  have hlhs : Real.log (2 + A * Real.exp F * (1 + F) ^ N) + F + c ≤
      K0 + ((N : ℝ) * F + 2 * F) := by
    rw [hK0]
    linarith
  linarith

/-- A polynomial-in-logarithm growth bound for a quantity dominated by an exponential sum. -/
private theorem freeRulesAuxPolyGrowth (K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M) (pw : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ f : ℝ, 0 ≤ f → ∀ x : ℝ, 1 ≤ x → x ≤ K * Real.exp f + M →
      x * (1 + Real.log x) ^ pw ≤ A * Real.exp f * (1 + f) ^ pw := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (K + M + 1) := ⟨_, rfl⟩
  have hKM1 : (1 : ℝ) ≤ K + M + 1 := by linarith
  have hL0 : 0 ≤ L := by rw [hL]; exact Real.log_nonneg hKM1
  have hC1 : (1 : ℝ) ≤ 1 + L := by linarith
  refine ⟨(K + M + 1) * (1 + L) ^ pw, ?_, ?_⟩
  · have h2 : (1 : ℝ) ≤ (1 + L) ^ pw := one_le_pow₀ hC1
    exact one_le_mul_of_one_le_of_one_le hKM1 h2
  intro f hf x hx1 hxle
  have hexp1 : 1 ≤ Real.exp f := by linarith [Real.add_one_le_exp f]
  have hexpos : 0 < Real.exp f := Real.exp_pos f
  have hMe : M ≤ M * Real.exp f := le_mul_of_one_le_right hM hexp1
  have hxK : x ≤ (K + M + 1) * Real.exp f := by
    have e1 : (K + M + 1) * Real.exp f = K * Real.exp f + M * Real.exp f + Real.exp f := by ring
    linarith
  have hxpos : 0 < x := by linarith
  have hlogx : Real.log x ≤ L + f := by
    have h := Real.log_le_log hxpos hxK
    rw [Real.log_mul (show (0 : ℝ) < K + M + 1 by linarith).ne' hexpos.ne', Real.log_exp, ← hL] at h
    exact h
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hbase : 1 + Real.log x ≤ (1 + L) * (1 + f) := by nlinarith [mul_nonneg hL0 hf]
  have hbase0 : 0 ≤ 1 + Real.log x := by linarith
  have hpow : (1 + Real.log x) ^ pw ≤ (1 + L) ^ pw * (1 + f) ^ pw := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hbase0 hbase pw
  have hxpow : x * (1 + Real.log x) ^ pw ≤
      ((K + M + 1) * Real.exp f) * ((1 + L) ^ pw * (1 + f) ^ pw) :=
    mul_le_mul hxK hpow (pow_nonneg hbase0 pw) (mul_nonneg (by linarith) hexpos.le)
  calc x * (1 + Real.log x) ^ pw ≤ ((K + M + 1) * Real.exp f) * ((1 + L) ^ pw * (1 + f) ^ pw) := hxpow
    _ = (K + M + 1) * (1 + L) ^ pw * Real.exp f * (1 + f) ^ pw := by ring

/-- Iterates of the exponential are positive after the first step. -/
private theorem freeRulesAuxExpIterPos (n : ℕ) (y : ℝ) : 0 < Real.exp^[n + 1] y := by
  rw [Function.iterate_succ_apply']
  exact Real.exp_pos _

/-- The exponential iterate undoes the logarithm iterate on positive values. -/
private theorem freeRulesAuxExpIterLog (n : ℕ) (x : ℝ) (hx : ∀ k, k ≤ n → 0 < Real.log^[k] x) :
    Real.exp^[n] (Real.log^[n] x) = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 < Real.log^[n] x := hx n (by omega)
    have h1 : Real.log^[n + 1] x = Real.log (Real.log^[n] x) :=
      Function.iterate_succ_apply' Real.log n x
    rw [h1, Function.iterate_succ_apply, Real.exp_log hpos]
    exact ih (fun k hk => hx k (by omega))

/-- Exponential iterates increase along the index for every starting value. -/
private theorem freeRulesAuxExpIterMono (c : ℝ) :
    ∀ b a : ℕ, a ≤ b → Real.exp^[a] c ≤ Real.exp^[b] c := by
  intro b
  induction b with
  | zero =>
    intro a ha
    obtain rfl : a = 0 := by omega
    exact le_rfl
  | succ b ih =>
    intro a ha
    rcases Nat.lt_or_ge a (b + 1) with h | h
    · have h1 := ih a (by omega)
      have h2 : Real.exp^[b] c ≤ Real.exp (Real.exp^[b] c) := by
        linarith [Real.add_one_le_exp (Real.exp^[b] c)]
      rw [Function.iterate_succ_apply']
      linarith
    · obtain rfl : a = b + 1 := by omega
      exact le_rfl

/-- Lower bound on the starting value of a logarithm iterate in terms of an exponential iterate. -/
private theorem freeRulesAuxLogIterGe (c : ℝ) :
    ∀ (a : ℕ) (x : ℝ), Real.exp^[a] c ≤ x → c ≤ Real.log^[a] x := by
  intro a
  induction a with
  | zero =>
    intro x hx
    simpa using hx
  | succ a ih =>
    intro x hx
    rw [Function.iterate_succ_apply'] at hx
    have h1 : Real.exp^[a] c ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx
      rwa [Real.log_exp] at this
    have h2 := ih (Real.log x) h1
    rw [Function.iterate_succ_apply]
    exact h2

/-- Logarithm bounds along an exponential chain: if each term is exponentially controlled by the
next, the logarithm iterates of the starting value dominate, with a factor two. -/
private theorem freeRulesAuxChainBound (s : ℕ → ℝ) (N : ℕ) (c2 c3 M : ℝ) (hc2 : 0 < c2)
    (hM : 0 ≤ M) (hc3 : c2 * (2 + M) ≤ c3) (hc3one : 1 ≤ c3)
    (hlink : ∀ a, a < N → Real.exp (s (a + 1)) ≤ c2 * (s a + M))
    (hlamb : ∀ a, a ≤ N → c3 ≤ Real.log^[a] (s 0)) (hs0 : 0 ≤ s 0) :
    ∀ a, a ≤ N → s a ≤ 2 * Real.log^[a] (s 0) := by
  intro a
  induction a with
  | zero =>
    intro _
    simp only [Function.iterate_zero, id_eq]
    linarith
  | succ a ih =>
    intro hle
    have hIH : s a ≤ 2 * Real.log^[a] (s 0) := ih (by omega)
    have hlamge : c3 ≤ Real.log^[a] (s 0) := hlamb a (by omega)
    have hlam1 : 1 ≤ Real.log^[a] (s 0) := le_trans hc3one hlamge
    have hlam0 : 0 < Real.log^[a] (s 0) := by linarith
    have hstep : Real.exp (s (a + 1)) ≤ c2 * (2 + M) * Real.log^[a] (s 0) := by
      have h1 := hlink a (by omega)
      have h2 : c2 * (s a + M) ≤ c2 * (2 * Real.log^[a] (s 0) + M) :=
        mul_le_mul_of_nonneg_left (by linarith) hc2.le
      have h3 : 2 * Real.log^[a] (s 0) + M ≤ (2 + M) * Real.log^[a] (s 0) := by nlinarith
      have h4 : c2 * (2 * Real.log^[a] (s 0) + M) ≤ c2 * ((2 + M) * Real.log^[a] (s 0)) :=
        mul_le_mul_of_nonneg_left h3 hc2.le
      have h5 : c2 * ((2 + M) * Real.log^[a] (s 0)) = c2 * (2 + M) * Real.log^[a] (s 0) := by
        ring
      linarith
    have hpos : 0 < c2 * (2 + M) := mul_pos hc2 (by linarith)
    have hlog1 : s (a + 1) ≤ Real.log (c2 * (2 + M) * Real.log^[a] (s 0)) := by
      have := Real.log_le_log (Real.exp_pos _) hstep
      rwa [Real.log_exp] at this
    have hlog2 : Real.log (c2 * (2 + M) * Real.log^[a] (s 0)) ≤
        2 * Real.log (Real.log^[a] (s 0)) := by
      rw [Real.log_mul hpos.ne' hlam0.ne']
      have h6 : Real.log (c2 * (2 + M)) ≤ Real.log (Real.log^[a] (s 0)) :=
        Real.log_le_log hpos (le_trans hc3 hlamge)
      linarith
    have hiter : Real.log^[a + 1] (s 0) = Real.log (Real.log^[a] (s 0)) :=
      Function.iterate_succ_apply' Real.log a (s 0)
    rw [hiter]
    linarith

/-- An exponential beats a fixed multiple of a linear function, beyond an explicit threshold,
after division by a polynomial. -/
private theorem freeRulesAuxLinExp (K c : ℝ) (N : ℕ) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ F : ℝ, X ≤ F → K * F + c ≤ Real.exp F / (1 + F) ^ N := by
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ, Γ = 2 ^ N * ((N + 2).factorial : ℝ) := ⟨_, rfl⟩
  have hfac : (0 : ℝ) < ((N + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hΓpos : 0 < Γ := by rw [hΓ]; positivity
  refine ⟨max 1 (Γ * (|K| + |c| + 1)), le_max_left _ _, ?_⟩
  intro F hF
  have hF1 : 1 ≤ F := le_trans (le_max_left _ _) hF
  have hFX : Γ * (|K| + |c| + 1) ≤ F := le_trans (le_max_right _ _) hF
  have hF0 : 0 ≤ F := by linarith
  have hexp := Real.pow_div_factorial_le_exp F hF0 (N + 2)
  have hexp' : F ^ (N + 2) ≤ Real.exp F * ((N + 2).factorial : ℝ) := (div_le_iff₀ hfac).1 hexp
  have hpow : (1 + F) ^ N ≤ 2 ^ N * F ^ N := by
    calc (1 + F) ^ N ≤ (2 * F) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = 2 ^ N * F ^ N := mul_pow _ _ _
  have h1 : F ^ 2 * (1 + F) ^ N ≤ 2 ^ N * F ^ (N + 2) := by
    calc F ^ 2 * (1 + F) ^ N ≤ F ^ 2 * (2 ^ N * F ^ N) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 2 ^ N * F ^ (N + 2) := by ring
  have h2 : 2 ^ N * F ^ (N + 2) ≤ 2 ^ N * (Real.exp F * ((N + 2).factorial : ℝ)) :=
    mul_le_mul_of_nonneg_left hexp' (by positivity)
  have hkey : F ^ 2 / Γ ≤ Real.exp F / (1 + F) ^ N := by
    rw [div_le_div_iff₀ hΓpos (pow_pos (by linarith) N)]
    have e1 : 2 ^ N * (Real.exp F * ((N + 2).factorial : ℝ)) = Real.exp F * Γ := by
      rw [hΓ]; ring
    linarith
  have hΓKF : Γ * (K * F + c) ≤ F ^ 2 := by
    have hcF : |c| ≤ |c| * F := le_mul_of_one_le_right (abs_nonneg _) hF1
    have hKF : K * F ≤ |K| * F := mul_le_mul_of_nonneg_right (le_abs_self K) hF0
    have hsum1 : Γ * (K * F + c) ≤ Γ * (|K| * F + |c|) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self c]) hΓpos.le
    have hsum2 : Γ * (|K| * F + |c|) ≤ Γ * (|K| + |c|) * F := by
      nlinarith [abs_nonneg K, abs_nonneg c]
    have hsum3 : Γ * (|K| + |c|) ≤ F := by nlinarith [abs_nonneg K, abs_nonneg c]
    have hsum4 : Γ * (|K| + |c|) * F ≤ F * F := mul_le_mul_of_nonneg_right hsum3 hF0
    nlinarith
  have hlin : K * F + c ≤ F ^ 2 / Γ := by
    rw [le_div_iff₀ hΓpos]
    nlinarith [hΓKF]
  linarith

/-- The logarithm of a sum of a power of `pw` with a logarithm has a linear bound. -/
private theorem freeRulesAuxPowLog (pw : ℕ) (Y : ℝ) (hY : 0 ≤ Y) :
    (pw : ℝ) * Real.log (1 + Y) ≤ Y + ((pw : ℝ) * Real.log pw + 1) := by
  rcases Nat.eq_zero_or_pos pw with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, zero_mul, zero_add]
    linarith
  · have hp : (0 : ℝ) < pw := by exact_mod_cast hpos
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 + Y) / pw by positivity)
    rw [Real.log_div (show (1 + Y) ≠ 0 by linarith) hp.ne'] at hlog
    have hA : (pw : ℝ) * (Real.log (1 + Y) - Real.log pw) ≤
        (pw : ℝ) * ((1 + Y) / pw - 1) := mul_le_mul_of_nonneg_left hlog hp.le
    have hB : (pw : ℝ) * ((1 + Y) / pw) = 1 + Y := by field_simp
    nlinarith [hA, hB]

/-- The complex exponential iterate of a real number is the real iterate. -/
private theorem freeRulesAuxCExpIter (n : ℕ) (r : ℝ) :
    (Complex.exp^[n]) (r : ℂ) = ((Real.exp^[n] r : ℝ) : ℂ) := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← Complex.ofReal_exp, ih]

/-- The fourth power of `y ≥ 30` is below the exponential of `y`. -/
private theorem freeRulesAuxFourthPow (y : ℝ) (hy : 30 ≤ y) : y ^ 4 ≤ Real.exp y := by
  have h6 := Real.pow_div_factorial_le_exp y (by linarith) 6
  have hfac : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hfac] at h6
  have hy2 : (900 : ℝ) ≤ y ^ 2 := by nlinarith
  have hy4 : 0 ≤ y ^ 4 := by positivity
  have h7 : y ^ 4 * 900 ≤ y ^ 6 := by
    have e : y ^ 6 = y ^ 4 * y ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hy2 hy4
  have h8 : 0 ≤ y ^ 6 := by positivity
  linarith

/-- A uniform positive lower bound for the positive coefficients of a flag signature. -/
private theorem freeRulesAuxMinPos {m k : ℕ} (F : FlagSignature m k) :
    ∃ e : ℝ, 0 < e ∧ ∀ i l : Fin m, 0 < F.coefficient i l → e ≤ F.coefficient i l := by
  by_cases hS : ∃ q : Fin m × Fin m, 0 < F.coefficient q.1 q.2
  · obtain ⟨q0, hq0⟩ := hS
    let S : Finset (Fin m × Fin m) := Finset.univ.filter (fun q => 0 < F.coefficient q.1 q.2)
    have hne : S.Nonempty := ⟨q0, by simp [S, hq0]⟩
    obtain ⟨q, hqS, hmin⟩ :=
      Finset.exists_min_image S (fun q => F.coefficient q.1 q.2) hne
    have hqpos : 0 < F.coefficient q.1 q.2 := by simpa [S] using hqS
    refine ⟨F.coefficient q.1 q.2, hqpos, fun i l hil => hmin (i, l) ?_⟩
    simp [S, hil]
  · exact ⟨1, one_pos, fun i l hil => absurd ⟨(i, l), hil⟩ hS⟩

/-- One link of a dependent chain: the leading child of a dependent node is exponentially
controlled by the node itself, up to a bounded tail controlled by the gap thresholds. -/
private theorem freeRulesAuxLink {m k : ℕ} (F : FlagSignature m k) (e K X1 M bg : ℝ)
    (he : 0 < e)
    (hle : ∀ i l : Fin m, 0 < F.coefficient i l → e ≤ F.coefficient i l)
    (hrow : ∀ i : Fin m, ∑ l : Fin m, |F.coefficient i l| ≤ K)
    (hKX : K * Real.exp (-X1) ≤ e / 2)
    (f : Fin m → ℝ) (c c' : Fin m) (hpos : 0 < F.coefficient c c')
    (hzero : ∀ l : Fin m, l < c' → F.coefficient c l = 0)
    (hdep : f c = ∑ l : Fin m, F.coefficient c l * Real.exp (f l) + bg)
    (hbg : |bg| ≤ M)
    (hgap : ∀ l : Fin m, c' < l → f l ≤ f c' - X1) :
    Real.exp (f c') ≤ (2 / e) * (f c + M) := by
  have hterm : ∀ l : Fin m,
      (if l = c' then e * Real.exp (f c') else 0) - |F.coefficient c l| * Real.exp (f c' - X1) ≤
        F.coefficient c l * Real.exp (f l) := by
    intro l
    by_cases hl : l = c'
    · rw [if_pos hl, hl]
      have h1 := hle c c' hpos
      have h2 : 0 ≤ |F.coefficient c c'| * Real.exp (f c' - X1) :=
        mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
      have h3 : e * Real.exp (f c') ≤ F.coefficient c c' * Real.exp (f c') :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      linarith
    · rw [if_neg hl, zero_sub]
      by_cases hlt : l < c'
      · rw [hzero l hlt]
        simp
      · have hgt : c' < l := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hl)
        have hE : Real.exp (f l) ≤ Real.exp (f c' - X1) := Real.exp_le_exp.2 (hgap l hgt)
        have h1 : -|F.coefficient c l| ≤ F.coefficient c l := neg_abs_le _
        have h2 : -|F.coefficient c l| * Real.exp (f l) ≤
            F.coefficient c l * Real.exp (f l) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        have h3 : |F.coefficient c l| * Real.exp (f l) ≤
            |F.coefficient c l| * Real.exp (f c' - X1) :=
          mul_le_mul_of_nonneg_left hE (abs_nonneg _)
        linarith
  have hsum := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => hterm l)
  rw [Finset.sum_sub_distrib] at hsum
  have hS1 : ∑ l : Fin m, (if l = c' then e * Real.exp (f c') else (0 : ℝ)) =
      e * Real.exp (f c') := by
    simp
  rw [hS1, ← Finset.sum_mul] at hsum
  have hrowK : (∑ l : Fin m, |F.coefficient c l|) * Real.exp (f c' - X1) ≤
      K * Real.exp (f c' - X1) :=
    mul_le_mul_of_nonneg_right (hrow c) (Real.exp_pos _).le
  have hKe : K * Real.exp (f c' - X1) ≤ e / 2 * Real.exp (f c') := by
    have hsplit : Real.exp (f c' - X1) = Real.exp (f c') * Real.exp (-X1) := by
      rw [sub_eq_add_neg, Real.exp_add]
    rw [hsplit]
    have h := mul_le_mul_of_nonneg_right hKX (Real.exp_pos (f c')).le
    calc K * (Real.exp (f c') * Real.exp (-X1)) = (K * Real.exp (-X1)) * Real.exp (f c') := by
          ring
      _ ≤ e / 2 * Real.exp (f c') := h
  have hdep' : ∑ l : Fin m, F.coefficient c l * Real.exp (f l) = f c - bg := by
    linarith [hdep]
  have hbgM : -M ≤ bg := by linarith [neg_abs_le bg]
  have hfin : e / 2 * Real.exp (f c') ≤ f c + M := by
    linarith
  have hfin2 : Real.exp (f c') = (2 / e) * (e / 2 * Real.exp (f c')) := by
    field_simp
  calc Real.exp (f c') = (2 / e) * (e / 2 * Real.exp (f c')) := hfin2
    _ ≤ (2 / e) * (f c + M) := mul_le_mul_of_nonneg_left hfin (div_nonneg (by norm_num) he.le)

/-- For `f ≥ 1`, the product `f (1 + log f)^N` is bounded by `exp f (1 + f)^N`. -/
private theorem freeRulesAuxMulLog (f : ℝ) (hf : 1 ≤ f) (pw : ℕ) :
    f * (1 + Real.log f) ^ pw ≤ Real.exp f * (1 + f) ^ pw := by
  have hlog0 : 0 ≤ Real.log f := Real.log_nonneg hf
  have hlogle : Real.log f ≤ f := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < f by linarith)
    linarith
  have hfe : f ≤ Real.exp f := by linarith [Real.add_one_le_exp f]
  have hb : 0 ≤ 1 + Real.log f := by linarith
  have hb2 : 1 + Real.log f ≤ 1 + f := by linarith
  have hp : (1 + Real.log f) ^ pw ≤ (1 + f) ^ pw := pow_le_pow_left₀ hb hb2 pw
  exact mul_le_mul hfe hp (pow_nonneg hb pw) (Real.exp_pos f).le

/-- Along a path that follows the free-node rules, with anchor and room starts bounded below, the logarithm of
the entering speed of a band is at most a constant fixed first times the entering exceptional constant plus the
band growth, beyond thresholds, when the reference backgrounds are bounded after the common start. Source: `02-flags.tex:793–836`; `08-mixed.tex:595–604`. -/
theorem freeRules_log_enteringRate_le (j : Fin m) (hj : 0 < j.val) :
    ∃ Ce : ℝ, 0 ≤ Ce ∧
      ∀ (W : PacketRequest m n k b) (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (floor : ℝ),
        ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
          ∀ T : PacketTest F n b W, TestControls M pw εm T → FollowsFreeRules T.path →
            -floor ≤ T.path.anchor →
            (∀ (u : ℝ) (l : Fin m), T.geometry.commonStart < u → |T.path.referenceBackground u l| ≤ M) →
            (∀ (sign : Bool) (i : Fin m), 0 < i.val → T.path.anchor - floor ≤ (T.geometry.room sign i).start) →
            ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
              Real.log (2 + T.path.rate ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ z.re) ≤
                Ce * T.path.enteringExceptional j + ((T.geometry.determination sign j).scale j z).re := by
  refine ⟨2, by norm_num, ?_⟩
  intro W M pw εm floor
  have hjlt : j.val < m := j.isLt
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hjlt
  set last : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ with hlastdef
  set p : Fin m := ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ with hpdef
  have hpval : p.val = j.val - 1 := rfl
  have hlastval : last.val = m - 1 := rfl
  obtain ⟨u0, hu0⟩ : ∃ u0 : ℝ, ∀ u : ℝ, u0 ≤ u → εm.value u ≤ 1 / 2 := by
    obtain ⟨u1, hu1⟩ := Filter.eventually_atTop.1
      (εm.tends_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    exact ⟨u1, fun u hu => (hu1 u hu).le⟩
  have hKnn : 0 ≤ ∑ l : Fin m, |F.coefficient p l| :=
    Finset.sum_nonneg (fun l _ => abs_nonneg _)
  obtain ⟨A, hA1, hA⟩ := freeRulesAuxPolyGrowth (∑ l : Fin m, |F.coefficient p l|) |M| hKnn
    (abs_nonneg M) pw
  have hAnn : 0 ≤ |M| * A := mul_nonneg (abs_nonneg M) (by linarith)
  obtain ⟨F0, hF0one, hF0⟩ := freeRulesAuxExpPoly (|M| * A) |floor| hAnn pw
  obtain ⟨eps, heps, hepsle⟩ := freeRulesAuxMinPos F
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l| := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun l _ => abs_nonneg _))
  have hrow : ∀ i : Fin m, ∑ l : Fin m, |F.coefficient i l| ≤ K := by
    intro i
    rw [hK]
    exact Finset.single_le_sum (f := fun i => ∑ l : Fin m, |F.coefficient i l|)
      (fun i _ => Finset.sum_nonneg (fun l _ => abs_nonneg _)) (Finset.mem_univ i)
  obtain ⟨X1, hX1, hKX⟩ : ∃ X1 : ℝ, 0 ≤ X1 ∧ K * Real.exp (-X1) ≤ eps / 2 := by
    have hy : 0 < 2 * (K + 1) / eps := div_pos (by linarith) heps
    refine ⟨max 0 (Real.log (2 * (K + 1) / eps)), le_max_left _ _, ?_⟩
    have h1 : Real.exp (-max 0 (Real.log (2 * (K + 1) / eps))) ≤
        Real.exp (-Real.log (2 * (K + 1) / eps)) :=
      Real.exp_le_exp.2 (by linarith [le_max_right 0 (Real.log (2 * (K + 1) / eps))])
    have h1' : Real.exp (-Real.log (2 * (K + 1) / eps)) = (2 * (K + 1) / eps)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log hy]
    have h2 : K * (2 * (K + 1) / eps)⁻¹ ≤ eps / 2 := by
      have hK1 : K + 1 ≠ 0 := (by linarith : (0 : ℝ) < K + 1).ne'
      have hepsne : eps ≠ 0 := heps.ne'
      have e1 : K * (2 * (K + 1) / eps)⁻¹ = (K / (K + 1)) * (eps / 2) := by
        field_simp
      have h3 : K / (K + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      rw [e1]
      exact mul_le_of_le_one_left (by linarith) h3
    calc K * Real.exp (-max 0 (Real.log (2 * (K + 1) / eps)))
        ≤ K * (2 * (K + 1) / eps)⁻¹ := mul_le_mul_of_nonneg_left (h1.trans_eq h1') hK0
      _ ≤ eps / 2 := h2
  obtain ⟨c3, hc3⟩ : ∃ c3 : ℝ, c3 = max (2 / eps * (2 + |M|)) 30 := ⟨_, rfl⟩
  have hc3c2 : 2 / eps * (2 + |M|) ≤ c3 := by rw [hc3]; exact le_max_left _ _
  have hc3_30 : (30 : ℝ) ≤ c3 := by rw [hc3]; exact le_max_right _ _
  have hc3one : (1 : ℝ) ≤ c3 := by linarith
  obtain ⟨XC, -, hXC⟩ := freeRulesAuxLinExp 18
    (Real.log (2 + |M|) + 2 * Real.log 2 + ((pw : ℝ) * Real.log pw + 1) + 2 * |floor|) pw
  obtain ⟨X0, hX0⟩ : ∃ X0 : ℝ, X0 = max (max F0 (2 * |M|)) (max (Real.exp^[m] c3) XC) :=
    ⟨_, rfl⟩
  have hAle : max F0 (2 * |M|) ≤ X0 := by rw [hX0]; exact le_max_left _ _
  have hBle : Real.exp^[m] c3 ≤ X0 := by
    rw [hX0]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hCle : XC ≤ X0 := by
    rw [hX0]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨L, hL⟩ : ∃ L : List (RateExpression m × ℝ), L =
      (RateExpression.logarithm j, X0) :: (RateExpression.logarithm last, Real.exp u0) ::
        (List.finRange m).flatMap (fun i => List.ofFn (fun l : Fin m => if i < l then
          ((RateExpression.add (RateExpression.logarithm i)
            (RateExpression.mul (RateExpression.constant (-1)) (RateExpression.logarithm l))),
            X1)
          else (RateExpression.logarithm j, X0))) := ⟨_, rfl⟩
  refine ⟨⟨L⟩, ?_, ?_⟩
  · intro e he
    change e ∈ L at he
    rw [hL] at he
    rcases List.mem_cons.1 he with rfl | he
    · unfold ChartComparison
      exact Or.inl ⟨j, rfl⟩
    rcases List.mem_cons.1 he with rfl | he
    · unfold ChartComparison
      exact Or.inl ⟨last, rfl⟩
    obtain ⟨i, _, he⟩ := List.mem_flatMap.1 he
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 he
    unfold ChartComparison
    by_cases hil : i < l
    · rw [if_pos hil]
      exact Or.inr ⟨i, l, hil, rfl⟩
    · rw [if_neg hil]
      exact Or.inl ⟨j, rfl⟩
  · intro T hT hFR hanchor hbgM hstart sign z hz hready
    obtain ⟨hcst, hbp, hpl, herr⟩ := hT
    have memJ : ((RateExpression.logarithm j, X0) : RateExpression m × ℝ) ∈ L := by
      rw [hL]
      simp
    have memLast : ((RateExpression.logarithm last, Real.exp u0) : RateExpression m × ℝ) ∈ L := by
      rw [hL]
      simp
    have memPair : ∀ i l : Fin m, i < l →
        ((RateExpression.add (RateExpression.logarithm i)
          (RateExpression.mul (RateExpression.constant (-1)) (RateExpression.logarithm l))),
          X1) ∈ L := by
      intro i l hil
      rw [hL]
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_ofFn.2 ⟨l, if_pos hil⟩⟩
    have hroom : (T.geometry.room sign j).start < z.re := by
      have h := hz
      simp only [BandRoom.domain, Set.mem_setOf_eq] at h
      exact h.1
    have hcomm : T.geometry.commonStart = (T.geometry.room sign j).start :=
      (T.geometry.common_start sign j).symm
    have hPstart : T.path.start < z.re := by
      have := T.geometry.path_start
      linarith
    have hcomm_lt : T.geometry.commonStart < z.re := by linarith
    have hreadyX : X0 ≤ T.path.referenceLog j z.re := hready _ memJ
    have hreadyJ : max F0 (2 * |M|) ≤ T.path.referenceLog j z.re := le_trans hAle hreadyX
    have hreadyB : Real.exp^[m] c3 ≤ T.path.referenceLog j z.re := le_trans hBle hreadyX
    have hreadyC : XC ≤ T.path.referenceLog j z.re := le_trans hCle hreadyX
    have hdiff : ∀ l : Fin m, j < l → T.path.referenceLog l z.re ≤ T.path.referenceLog j z.re := by
      intro l hl
      have h : X1 ≤ T.path.referenceLog j z.re + (-1) * T.path.referenceLog l z.re :=
        hready _ (memPair j l hl)
      linarith
    have hsmall : T.path.smallestNode = last :=
      Fin.ext (by have := T.path.smallest_last; omega)
    have hexp_last : T.path.referenceLog last z.re = Real.exp z.re := by
      rw [← hsmall]
      exact T.path.smallest_log z.re hPstart
    have hu0' : u0 ≤ z.re := by
      have h : Real.exp u0 ≤ T.path.referenceLog last z.re := hready _ memLast
      rw [hexp_last] at h
      exact Real.exp_le_exp.1 h
    have hjle : j ≤ last := Fin.le_iff_val_le_val.2 (by rw [hlastval]; omega)
    have hexpu_le : Real.exp z.re ≤ T.path.referenceLog j z.re := by
      rcases lt_or_eq_of_le hjle with hlt | heq
      · rw [← hexp_last]
        exact hdiff last hlt
      · exact le_of_eq (by rw [heq, hexp_last])
    have hfj1 : 1 < T.path.referenceLog j z.re :=
      T.geometry.reference_positive sign j j z.re hroom
    have hfz : Real.exp (T.path.referenceLog j z.re) / (1 + T.path.referenceLog j z.re) ^ pw ≤
        ((T.geometry.determination sign j).scale j z).re := by
      have hrb := T.geometry.retained_buffer sign j j z le_rfl hz
      have hsc : T.path.scale j z.re = Real.exp (T.path.referenceLog j z.re) := rfl
      rw [hsc] at hrb
      have hpowle : (1 + T.path.referenceLog j z.re) ^ T.geometry.bufferPower ≤
          (1 + T.path.referenceLog j z.re) ^ pw :=
        pow_le_pow_right₀ (by linarith) hbp
      have hdiv : Real.exp (T.path.referenceLog j z.re) / (1 + T.path.referenceLog j z.re) ^ pw ≤
          Real.exp (T.path.referenceLog j z.re) /
            (1 + T.path.referenceLog j z.re) ^ T.geometry.bufferPower :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos (by linarith) _) hpowle
      exact le_trans hdiv hrb
    have hR0 : 0 ≤ ((T.geometry.determination sign j).scale j z).re :=
      le_trans (div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)) hfz
    have hRbig : 2 * |M| ≤ ((T.geometry.determination sign j).scale j z).re := by
      have hfF0 : F0 ≤ T.path.referenceLog j z.re := le_trans (le_max_left _ _) hreadyJ
      have h2M : 2 * |M| ≤ T.path.referenceLog j z.re := le_trans (le_max_right _ _) hreadyJ
      have haux := hF0 _ hfF0
      have hterm : 0 ≤ |M| * A * Real.exp (T.path.referenceLog j z.re) *
          (1 + T.path.referenceLog j z.re) ^ pw :=
        mul_nonneg (mul_nonneg hAnn (Real.exp_pos _).le) (pow_nonneg (by linarith) _)
      have hlogpos : 0 ≤ Real.log (2 + |M| * A * Real.exp (T.path.referenceLog j z.re) *
          (1 + T.path.referenceLog j z.re) ^ pw) := Real.log_nonneg (by linarith)
      have hfpos : T.path.referenceLog j z.re ≤
          Real.exp (T.path.referenceLog j z.re) / (1 + T.path.referenceLog j z.re) ^ pw := by
        linarith [abs_nonneg floor]
      linarith
    have hD_eq : T.path.enteringExceptional j = T.path.exceptional p := by
      unfold FreePath.enteringExceptional
      rw [dif_pos hj]
    have hrate_gen : ∀ i : Fin m, T.path.rate i z.re ≤
        |M| * (T.path.referenceLog i z.re * (1 + Real.log (T.path.referenceLog i z.re)) ^ pw) := by
      intro i
      have hi1 : 1 < T.path.referenceLog i z.re :=
        T.geometry.reference_positive sign j i z.re hroom
      have hlogi : 0 ≤ Real.log (T.path.referenceLog i z.re) := Real.log_nonneg hi1.le
      have hb : 0 ≤ 1 + Real.log (T.path.referenceLog i z.re) := by linarith
      have hQ : 0 ≤ T.path.referenceLog i z.re *
          (1 + Real.log (T.path.referenceLog i z.re)) ^ T.geometry.polylogPower :=
        mul_nonneg (by linarith) (pow_nonneg hb _)
      have hpl' : (1 + Real.log (T.path.referenceLog i z.re)) ^ T.geometry.polylogPower ≤
          (1 + Real.log (T.path.referenceLog i z.re)) ^ pw :=
        pow_le_pow_right₀ (by linarith) hpl
      calc T.path.rate i z.re ≤ T.geometry.constant * T.path.referenceLog i z.re *
            (1 + Real.log (T.path.referenceLog i z.re)) ^ T.geometry.polylogPower :=
          (T.geometry.real_rate_bounds sign j i z.re hroom).2
        _ = T.geometry.constant * (T.path.referenceLog i z.re *
            (1 + Real.log (T.path.referenceLog i z.re)) ^ T.geometry.polylogPower) := by ring
        _ ≤ |M| * (T.path.referenceLog i z.re *
            (1 + Real.log (T.path.referenceLog i z.re)) ^ T.geometry.polylogPower) :=
          mul_le_mul_of_nonneg_right (le_trans hcst (le_abs_self M)) hQ
        _ ≤ |M| * (T.path.referenceLog i z.re *
            (1 + Real.log (T.path.referenceLog i z.re)) ^ pw) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpl' (by linarith)) (abs_nonneg M)
    have hrate_pos_j : 0 < T.path.rate j z.re :=
      T.geometry.rates_positive sign j z.re hroom
    rcases hanc : T.path.uncappedAnchor p with _ | x
    · -- no uncapped anchor: the exceptional constant is one
      have hEx1 : T.path.exceptional p = 1 := by
        simp only [FreePath.exceptional, hanc]
      have hfield : Real.log (2 + T.path.rate p z.re) ≤
          T.geometry.constant * T.path.enteringExceptional j +
            T.geometry.error.value z.re * ((T.geometry.determination sign j).scale j z).re :=
        T.geometry.exceptional_speed_bound sign j hj z hz
      rw [hD_eq, hEx1] at hfield
      rw [hD_eq, hEx1]
      have herrR : T.geometry.error.value z.re * ((T.geometry.determination sign j).scale j z).re ≤
          1 / 2 * ((T.geometry.determination sign j).scale j z).re :=
        mul_le_mul_of_nonneg_right (le_trans (herr z.re
          (by rw [← T.geometry.common_start sign j]; exact hroom.le)) (hu0 z.re hu0')) hR0
      have hcM : T.geometry.constant ≤ |M| := le_trans hcst (le_abs_self M)
      linarith
    · -- uncapped anchor `x > 0`: the exceptional constant is `log (2 + x)`
      have hx0 : 0 < x := T.path.uncapped_positive p x hanc
      have hDx : T.path.enteringExceptional j = Real.log (2 + x) := by
        rw [hD_eq]
        simp only [FreePath.exceptional, hanc]
      have hD0 : 0 ≤ T.path.enteringExceptional j := by
        rw [hDx]
        exact Real.log_nonneg (by linarith)
      by_cases hpf : p ∈ Set.range F.freeNode
      · -- `p` is a free node: its rule decides the bound
        obtain ⟨l, hl⟩ := hpf
        obtain ⟨Aseq, q, B, tuning, hrule⟩ := hFR
        have hrl := hrule l
        dsimp only [GlobalFreeNodeRule] at hrl
        rcases hrl with ⟨hval, -⟩ | ⟨next, hnext, hcase⟩ | ⟨len, chain, term, hlen, hch0, hchlast, hLead, htower⟩
        · exfalso
          rw [hl, hpval] at hval
          omega
        · rcases hcase with ⟨-, hgap, hanch2, hfree2⟩ |
              ⟨d, child, -, -, -, -, hanch2, -⟩
          · -- uncapped rule: `p = next - 1`, the next free node is `j`
            have hxg : x = Real.log (Aseq.scale q (F.freeNode l)) -
                Real.log (Aseq.scale q (F.freeNode next)) := by
              have h1 : T.path.uncappedAnchor p = some (Real.log (Aseq.scale q (F.freeNode l)) -
                  Real.log (Aseq.scale q (F.freeNode next))) := by
                rw [← hl]
                exact hanch2
              rw [hanc] at h1
              exact Option.some.inj h1
            rw [← hxg] at hfree2
            have hnj : F.freeNode next = j := Fin.ext (by
              have h1 := hnext
              rw [hl, hpval] at h1
              omega)
            have hident : ∀ v : ℝ, T.path.start < v →
                T.path.referenceLog p v = T.path.referenceLog j v +
                  x * Real.exp (v - T.path.anchor) := by
              intro v hv
              have h1 : T.path.referenceLog p v = (T.path.freeLog (v : ℂ) l).re := by
                have := T.path.free_agreement l v hv
                rw [hl] at this
                exact this
              have h2 : T.path.referenceLog j v = (T.path.freeLog (v : ℂ) next).re := by
                have := T.path.free_agreement next v hv
                rw [hnj] at this
                exact this
              have h3 := hfree2 (v : ℂ)
              have h4 : ((x : ℂ) * Complex.exp ((v : ℂ) - (T.path.anchor : ℂ))).re =
                  x * Real.exp (v - T.path.anchor) := by
                rw [← Complex.ofReal_sub, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
                  Complex.ofReal_re]
              rw [h1, h2, h3, Complex.add_re, h4]
            have hrate_id : T.path.rate p z.re =
                T.path.rate j z.re + x * Real.exp (z.re - T.path.anchor) := by
              have hev : T.path.referenceLog p =ᶠ[nhds z.re]
                  (fun v => T.path.referenceLog j v + x * Real.exp (v - T.path.anchor)) := by
                filter_upwards [Ioi_mem_nhds hPstart] with v hv
                exact hident v hv
              have hdJ : HasDerivAt (T.path.referenceLog j) (T.path.rate j z.re) z.re :=
                ((T.path.referenceLog_smooth j).differentiable (by simp)).differentiableAt.hasDerivAt
              have hdE : HasDerivAt (fun v : ℝ => x * Real.exp (v - T.path.anchor))
                  (x * Real.exp (z.re - T.path.anchor)) z.re := by
                have h := (((hasDerivAt_id z.re).sub_const T.path.anchor).exp).const_mul x
                simpa using h
              have hsum := hdJ.add hdE
              show deriv (T.path.referenceLog p) z.re =
                deriv (T.path.referenceLog j) z.re + x * Real.exp (z.re - T.path.anchor)
              rw [hev.deriv_eq]
              exact hsum.deriv
            have hΛj : T.path.rate j z.re ≤ |M| * A * Real.exp (T.path.referenceLog j z.re) *
                (1 + T.path.referenceLog j z.re) ^ pw := by
              have h1 := hrate_gen j
              have h2 := freeRulesAuxMulLog (T.path.referenceLog j z.re) hfj1.le pw
              have h3 : Real.exp (T.path.referenceLog j z.re) *
                  (1 + T.path.referenceLog j z.re) ^ pw ≤
                  A * (Real.exp (T.path.referenceLog j z.re) *
                    (1 + T.path.referenceLog j z.re) ^ pw) :=
                le_mul_of_one_le_left (mul_nonneg (Real.exp_pos _).le
                  (pow_nonneg (by linarith) _)) hA1
              calc T.path.rate j z.re ≤ |M| * (T.path.referenceLog j z.re *
                    (1 + Real.log (T.path.referenceLog j z.re)) ^ pw) := h1
                _ ≤ |M| * (Real.exp (T.path.referenceLog j z.re) *
                    (1 + T.path.referenceLog j z.re) ^ pw) :=
                  mul_le_mul_of_nonneg_left h2 (abs_nonneg M)
                _ ≤ |M| * (A * (Real.exp (T.path.referenceLog j z.re) *
                    (1 + T.path.referenceLog j z.re) ^ pw)) :=
                  mul_le_mul_of_nonneg_left h3 (abs_nonneg M)
                _ = |M| * A * Real.exp (T.path.referenceLog j z.re) *
                    (1 + T.path.referenceLog j z.re) ^ pw := by ring
            have hlogj : Real.log (2 + T.path.rate j z.re) ≤
                Real.log (2 + |M| * A * Real.exp (T.path.referenceLog j z.re) *
                  (1 + T.path.referenceLog j z.re) ^ pw) :=
              Real.log_le_log (by linarith) (by linarith)
            have haux := hF0 _ (le_trans (le_max_left _ _) hreadyJ)
            have hexp_z : z.re ≤ Real.log (T.path.referenceLog j z.re) := by
              have := Real.log_le_log (Real.exp_pos _) hexpu_le
              rw [Real.log_exp] at this
              exact this
            have hlogf : Real.log (T.path.referenceLog j z.re) ≤ T.path.referenceLog j z.re := by
              linarith [Real.log_le_sub_one_of_pos
                (show (0 : ℝ) < T.path.referenceLog j z.re by linarith)]
            have hmax : max (z.re - T.path.anchor) 0 ≤ T.path.referenceLog j z.re + |floor| := by
              apply max_le
              · linarith [le_abs_self floor]
              · linarith [abs_nonneg floor]
            have hE1 : 1 ≤ Real.exp (max (z.re - T.path.anchor) 0) := by
              have := Real.add_one_le_exp (max (z.re - T.path.anchor) 0)
              linarith [le_max_right (z.re - T.path.anchor) 0]
            have hE0 : 0 ≤ Real.exp (max (z.re - T.path.anchor) 0) := by linarith
            have hetE : Real.exp (z.re - T.path.anchor) ≤
                Real.exp (max (z.re - T.path.anchor) 0) :=
              Real.exp_le_exp.2 (le_max_left _ _)
            have hx_et : x * Real.exp (z.re - T.path.anchor) ≤
                x * Real.exp (max (z.re - T.path.anchor) 0) :=
              mul_le_mul_of_nonneg_left hetE hx0.le
            have hp1 : 0 ≤ (2 + T.path.rate j z.re) * (2 * Real.exp (max (z.re - T.path.anchor) 0) - 1) :=
              mul_nonneg (by linarith) (by linarith)
            have hp2 : 0 ≤ x * Real.exp (max (z.re - T.path.anchor) 0) *
                (2 + T.path.rate j z.re - 1) :=
              mul_nonneg (mul_nonneg hx0.le hE0) (by linarith)
            have hsplit : 2 + (T.path.rate j z.re + x * Real.exp (z.re - T.path.anchor)) ≤
                (2 + T.path.rate j z.re) * (2 + x) * Real.exp (max (z.re - T.path.anchor) 0) := by
              nlinarith [hp1, hp2, hx_et]
            have hpos_arg : 0 < 2 + (T.path.rate j z.re + x * Real.exp (z.re - T.path.anchor)) := by
              have := mul_nonneg hx0.le (Real.exp_pos (z.re - T.path.anchor)).le
              linarith
            have hlogsplit : Real.log (2 + T.path.rate p z.re) ≤
                Real.log (2 + T.path.rate j z.re) + Real.log (2 + x) +
                  max (z.re - T.path.anchor) 0 := by
              rw [hrate_id]
              have h1 : (2 + T.path.rate j z.re) ≠ 0 := (by linarith : (0 : ℝ) < _).ne'
              have h2 : (2 + x) ≠ 0 := (by linarith : (0 : ℝ) < _).ne'
              have hP : (2 + T.path.rate j z.re) * (2 + x) ≠ 0 := mul_ne_zero h1 h2
              calc Real.log (2 + (T.path.rate j z.re + x * Real.exp (z.re - T.path.anchor)))
                  ≤ Real.log ((2 + T.path.rate j z.re) * (2 + x) *
                      Real.exp (max (z.re - T.path.anchor) 0)) :=
                    Real.log_le_log hpos_arg hsplit
                _ = Real.log (2 + T.path.rate j z.re) + Real.log (2 + x) +
                      max (z.re - T.path.anchor) 0 := by
                    rw [Real.log_mul hP (Real.exp_pos _).ne', Real.log_mul h1 h2, Real.log_exp]
            linarith [hlogsplit, hlogj, haux, hmax, hDx, hD0, hfz, abs_nonneg floor]
          · exfalso
            rw [hl, hanc] at hanch2
            exact absurd hanch2 (by simp)
        · -- boundary tower: the free node is bounded through a chain of dependent nodes
          obtain ⟨n, rfl⟩ : ∃ n, len = n + 1 := ⟨len - 1, by omega⟩
          obtain ⟨-, hanch3, hfree3⟩ := htower
          have hanc' : T.path.uncappedAnchor (F.freeNode l) = some x := by
            rw [hl]
            exact hanc
          have hxeq := Option.some.inj (hanc'.symm.trans hanch3)
          rw [← hxeq] at hfree3
          have hfree3' : ∀ z' : ℂ, T.path.freeLog z' l =
              (Complex.exp^[n] (Complex.exp (T.path.freeLog z' term) ^ 2)) ^ 2 +
                (x : ℂ) * Complex.exp (z' - (T.path.anchor : ℂ)) := by
            intro z'
            simpa only [Nat.add_sub_cancel] using hfree3 z'
          have hterm_real : T.path.freeLog (z.re : ℂ) term =
              ((T.path.referenceLog (F.freeNode term) z.re : ℝ) : ℂ) := by
            apply Complex.ext
            · rw [Complex.ofReal_re]
              exact (T.path.free_agreement term z.re hPstart).symm
            · rw [Complex.ofReal_im]
              exact T.path.freeLog_real z.re hPstart term
          have hE : (Complex.exp^[n] (Complex.exp
              ((T.path.referenceLog (F.freeNode term) z.re : ℝ) : ℂ) ^ 2)) ^ 2 =
              ((((Real.exp^[n] (Real.exp (T.path.referenceLog (F.freeNode term) z.re) ^ 2)) ^ 2 :
                ℝ)) : ℂ) := by
            rw [← Complex.ofReal_exp, ← Complex.ofReal_pow, freeRulesAuxCExpIter,
              ← Complex.ofReal_pow]
          have hpform : T.path.referenceLog p z.re =
              (Real.exp^[n] (Real.exp (T.path.referenceLog (F.freeNode term) z.re) ^ 2)) ^ 2 +
                x * Real.exp (z.re - T.path.anchor) := by
            have h1 : T.path.referenceLog p z.re = (T.path.freeLog (z.re : ℂ) l).re := by
              have := T.path.free_agreement l z.re hPstart
              rw [hl] at this
              exact this
            have hx_re : ((x : ℂ) * Complex.exp ((z.re : ℂ) - (T.path.anchor : ℂ))).re =
                x * Real.exp (z.re - T.path.anchor) := by
              rw [← Complex.ofReal_sub, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
                Complex.ofReal_re]
            rw [h1, hfree3', hterm_real, hE, Complex.add_re, Complex.ofReal_re, hx_re]
          obtain ⟨cn, hcn⟩ : ∃ cn : ℕ → Fin m, ∀ a (ha : a ≤ n + 1),
              cn a = chain ⟨a, Nat.lt_succ_of_le ha⟩ := by
            refine ⟨fun a => if h : a ≤ n + 1 then chain ⟨a, Nat.lt_succ_of_le h⟩
              else chain (Fin.last (n + 1)), ?_⟩
            intro a ha
            simp [ha]
          have hmono : StrictMono chain :=
            Fin.strictMono_iff_lt_succ.2 (fun i => (hLead i).2.1)
          have hlen_le : n + 1 + 1 ≤ m := by
            have hc := Fintype.card_le_of_injective chain hmono.injective
            simpa using hc
          have hcn0 : cn 0 = j := by
            rw [hcn 0 (Nat.zero_le _)]
            have h0eq : (⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩ : Fin (n + 1 + 1)) = 0 :=
              Fin.ext (by simp)
            rw [h0eq]
            apply Fin.ext
            have h := hch0
            rw [hl, hpval] at h
            omega
          have hcnL : cn (n + 1) = F.freeNode term := by
            rw [hcn (n + 1) le_rfl]
            exact hchlast
          rw [← hcnL] at hpform
          have hlinkf : ∀ a (ha : a < n + 1), Real.exp (T.path.referenceLog (cn (a + 1)) z.re) ≤
              2 / eps * (T.path.referenceLog (cn a) z.re + |M|) := by
            intro a ha
            have hLC : LeadingChild F (cn a) (cn (a + 1)) := by
              rw [hcn a (by omega), hcn (a + 1) (by omega)]
              exact hLead ⟨a, ha⟩
            obtain ⟨hcdep, -, hpos, hzero⟩ := hLC
            have hbgc : |T.path.referenceBackground z.re (cn a)| ≤ |M| :=
              le_trans (hbgM z.re (cn a) hcomm_lt) (le_abs_self M)
            have hgapc : ∀ l : Fin m, cn (a + 1) < l →
                T.path.referenceLog l z.re ≤ T.path.referenceLog (cn (a + 1)) z.re - X1 := by
              intro l hl'
              have h : X1 ≤ T.path.referenceLog (cn (a + 1)) z.re +
                  (-1) * T.path.referenceLog l z.re := hready _ (memPair _ l hl')
              linarith
            exact freeRulesAuxLink F eps K X1 |M| _ heps hepsle hrow hKX
              (fun l => T.path.referenceLog l z.re) (cn a) (cn (a + 1)) hpos hzero
              (T.path.dependent_agreement _ z.re hPstart hcdep) hbgc hgapc
          have hs0 : T.path.referenceLog (cn 0) z.re = T.path.referenceLog j z.re := by
            rw [hcn0]
          have hA : ∀ a, a ≤ n + 1 →
              T.path.referenceLog (cn a) z.re ≤ 2 * Real.log^[a] (T.path.referenceLog j z.re) := by
            intro a ha
            have h := freeRulesAuxChainBound (fun a => T.path.referenceLog (cn a) z.re) (n + 1)
              (2 / eps) c3 |M| (div_pos (by norm_num) heps) (abs_nonneg M) hc3c2 hc3one
              (fun a ha' => hlinkf a ha')
              (fun a ha' => by
                show c3 ≤ Real.log^[a] (T.path.referenceLog (cn 0) z.re)
                rw [hs0]
                exact freeRulesAuxLogIterGe c3 a _
                  (le_trans (freeRulesAuxExpIterMono c3 m a (by omega)) hreadyB))
              (by
                show (0 : ℝ) ≤ T.path.referenceLog (cn 0) z.re
                rw [hs0]
                linarith) a ha
            simp only [hs0] at h
            exact h
          have hlamb2 : ∀ a, a ≤ n + 1 → c3 ≤ Real.log^[a] (T.path.referenceLog j z.re) :=
            fun a ha => freeRulesAuxLogIterGe c3 a _
              (le_trans (freeRulesAuxExpIterMono c3 m a (by omega)) hreadyB)
          set fj := T.path.referenceLog j z.re with hfjdef
          have hfjpos : 0 < fj := by linarith
          have hlog_fj : Real.log fj ≤ fj := by
            linarith [Real.log_le_sub_one_of_pos hfjpos]
          have hTQ : Real.log ((Real.exp^[n] (Real.exp (T.path.referenceLog (cn (n + 1)) z.re) ^ 2)) ^ 2)
              ≤ 8 * fj := by
            rcases Nat.eq_zero_or_pos n with hn0 | hnpos
            · subst hn0
              have hs1 := hA 1 (by omega)
              rw [Function.iterate_one] at hs1
              simp only [Function.iterate_zero, id_eq, Nat.zero_add, Real.log_pow, Real.log_exp]
              push_cast
              linarith
            · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
              have hy30 : (30 : ℝ) ≤ Real.log^[k + 1] fj :=
                le_trans hc3_30 (hlamb2 (k + 1) (by omega))
              have hk30 : (30 : ℝ) ≤ Real.log^[k] fj :=
                le_trans hc3_30 (hlamb2 k (by omega))
              have hsL2 : T.path.referenceLog (cn (k + 1 + 1)) z.re ≤
                  2 * Real.log (Real.log^[k + 1] fj) := by
                have h := hA (k + 1 + 1) (by omega)
                rw [Function.iterate_succ_apply'] at h
                exact h
              set y := Real.log^[k + 1] fj with hy
              have hy_pos : 0 < y := by linarith
              have hexpsL : Real.exp (T.path.referenceLog (cn (k + 1 + 1)) z.re) ≤ y ^ 2 := by
                have h1 := Real.exp_le_exp.2 hsL2
                have h2 : Real.exp (2 * Real.log y) = y ^ 2 := by
                  rw [show 2 * Real.log y = Real.log y + Real.log y by ring, Real.exp_add,
                    Real.exp_log hy_pos]
                  ring
                linarith
              have hw4 : Real.exp (T.path.referenceLog (cn (k + 1 + 1)) z.re) ^ 2 ≤ y ^ 4 := by
                have h := pow_le_pow_left₀ (Real.exp_pos _).le hexpsL 2
                calc _ ≤ (y ^ 2) ^ 2 := h
                  _ = y ^ 4 := by ring
              have hy4 : y ^ 4 ≤ Real.exp y := freeRulesAuxFourthPow y hy30
              have hexpy : Real.exp y = Real.log^[k] fj := by
                rw [hy, Function.iterate_succ_apply' Real.log k fj,
                  Real.exp_log (show (0 : ℝ) < Real.log^[k] fj by linarith)]
              have hwle : Real.exp (T.path.referenceLog (cn (k + 1 + 1)) z.re) ^ 2 ≤
                  Real.log^[k] fj := by
                rw [hexpy] at hy4
                linarith
              have hEk : Real.exp^[k] (Real.exp (T.path.referenceLog (cn (k + 1 + 1)) z.re) ^ 2)
                  ≤ fj := by
                have hmon := Monotone.iterate Real.exp_monotone k
                have h1 := hmon hwle
                have h2 : Real.exp^[k] (Real.log^[k] fj) = fj :=
                  freeRulesAuxExpIterLog k fj (fun i hi => by
                    have := hlamb2 i (by omega)
                    linarith)
                linarith
              rw [Function.iterate_succ_apply', Real.log_pow, Real.log_exp]
              push_cast
              linarith
          have hTpos : 0 < (Real.exp^[n] (Real.exp (T.path.referenceLog (cn (n + 1)) z.re) ^ 2)) ^ 2 := by
            have hw : 0 < Real.exp (T.path.referenceLog (cn (n + 1)) z.re) ^ 2 := by positivity
            have hiter : ∀ (k : ℕ) (y : ℝ), 0 < y → 0 < Real.exp^[k] y := by
              intro k
              induction k with
              | zero => intro y hy; simpa using hy
              | succ k ih =>
                intro y hy
                rw [Function.iterate_succ_apply]
                exact ih _ (Real.exp_pos y)
            exact pow_pos (hiter n _ hw) 2
          set Tr := (Real.exp^[n] (Real.exp (T.path.referenceLog (cn (n + 1)) z.re) ^ 2)) ^ 2
            with hTrdef
          have hzlog : z.re ≤ Real.log fj := by
            have := Real.log_le_log (Real.exp_pos _) hexpu_le
            rwa [Real.log_exp] at this
          have hte : z.re - T.path.anchor ≤ fj + |floor| := by
            linarith [le_abs_self floor, hanchor, hzlog, hlog_fj]
          have hlogx : Real.log x ≤ T.path.enteringExceptional j := by
            rw [hDx]
            exact Real.log_le_log hx0 (by linarith)
          have hmaxle : max (Real.log Tr) (Real.log x + (z.re - T.path.anchor)) ≤
              9 * fj + T.path.enteringExceptional j + |floor| := by
            apply max_le
            · linarith [abs_nonneg floor, hD0, hfjpos]
            · linarith [abs_nonneg floor, hD0, hfjpos]
          have hfp1 : 1 < T.path.referenceLog p z.re :=
            T.geometry.reference_positive sign j p z.re hroom
          have hfpos : 0 < T.path.referenceLog p z.re := by linarith
          have hVle : T.path.referenceLog p z.re ≤
              2 * Real.exp (max (Real.log Tr) (Real.log x + (z.re - T.path.anchor))) := by
            have h1 : Tr ≤ Real.exp (max (Real.log Tr) (Real.log x + (z.re - T.path.anchor))) := by
              have := Real.exp_le_exp.2 (le_max_left (Real.log Tr) (Real.log x + (z.re - T.path.anchor)))
              rwa [Real.exp_log hTpos] at this
            have h2 : x * Real.exp (z.re - T.path.anchor) ≤
                Real.exp (max (Real.log Tr) (Real.log x + (z.re - T.path.anchor))) := by
              have e : Real.exp (Real.log x + (z.re - T.path.anchor)) =
                  x * Real.exp (z.re - T.path.anchor) := by
                rw [Real.exp_add, Real.exp_log hx0]
              rw [← e]
              exact Real.exp_le_exp.2 (le_max_right _ _)
            rw [hpform]
            linarith
          have hlogV : Real.log (T.path.referenceLog p z.re) ≤
              Real.log 2 + (9 * fj + T.path.enteringExceptional j + |floor|) := by
            have h := Real.log_le_log hfpos hVle
            rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
            linarith [hmaxle]
          have hrate_pos_p : 0 < T.path.rate p z.re :=
            lt_of_lt_of_le (div_pos (by linarith) T.geometry.constant_positive)
              (T.geometry.real_rate_bounds sign j p z.re hroom).1
          have hrate_p := hrate_gen p
          set Y := Real.log (T.path.referenceLog p z.re) with hYdef
          have hY0 : 0 ≤ Y := by
            rw [hYdef]
            exact Real.log_nonneg (by linarith)
          have hfe : Real.exp Y = T.path.referenceLog p z.re := by
            rw [hYdef, Real.exp_log hfpos]
          rw [← hfe] at hrate_p
          have hP1 : 1 ≤ Real.exp Y * (1 + Y) ^ pw :=
            one_le_mul_of_one_le_of_one_le (by linarith [Real.add_one_le_exp Y])
              (one_le_pow₀ (by linarith))
          have hLHS1 : Real.log (2 + T.path.rate p z.re) ≤
              Real.log ((2 + |M|) * (Real.exp Y * (1 + Y) ^ pw)) := by
            apply Real.log_le_log (by linarith)
            have e : (2 + |M|) * (Real.exp Y * (1 + Y) ^ pw) =
                2 * (Real.exp Y * (1 + Y) ^ pw) + |M| * (Real.exp Y * (1 + Y) ^ pw) := by ring
            rw [e]
            nlinarith [hrate_p, hP1, abs_nonneg M]
          have hLHS2 : Real.log ((2 + |M|) * (Real.exp Y * (1 + Y) ^ pw)) =
              Real.log (2 + |M|) + Y + (pw : ℝ) * Real.log (1 + Y) := by
            rw [Real.log_mul (by positivity) (mul_pos (Real.exp_pos Y) (pow_pos (by linarith) pw)).ne',
              Real.log_mul (Real.exp_pos Y).ne' (pow_pos (by linarith) pw).ne', Real.log_exp,
              Real.log_pow]
            ring
          have hpw := freeRulesAuxPowLog pw Y hY0
          have hXCfj := hXC fj hreadyC
          linarith [hLHS1, hLHS2, hpw, hlogV, hfz, hXCfj]
      · -- `p` is a dependent node: its dependency identity bounds it by the scale of `j`
        have hdep := T.path.dependent_agreement p z.re hPstart hpf
        have hsum : ∑ l : Fin m, F.coefficient p l * Real.exp (T.path.referenceLog l z.re) ≤
            (∑ l : Fin m, |F.coefficient p l|) * Real.exp (T.path.referenceLog j z.re) := by
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro l _
          by_cases hlj : j.val ≤ l.val
          · have hjl : j ≤ l := Fin.le_iff_val_le_val.2 hlj
            have hfl : Real.exp (T.path.referenceLog l z.re) ≤
                Real.exp (T.path.referenceLog j z.re) := by
              apply Real.exp_le_exp.2
              rcases lt_or_eq_of_le hjl with hlt | heq
              · exact hdiff l hlt
              · exact le_of_eq (by rw [heq])
            calc F.coefficient p l * Real.exp (T.path.referenceLog l z.re)
                ≤ |F.coefficient p l| * Real.exp (T.path.referenceLog l z.re) :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
              _ ≤ |F.coefficient p l| * Real.exp (T.path.referenceLog j z.re) :=
                  mul_le_mul_of_nonneg_left hfl (abs_nonneg _)
          · have hz0 : F.coefficient p l = 0 :=
              F.triangular p l (Fin.le_iff_val_le_val.2 (by rw [hpval]; omega))
            rw [hz0]
            simp
        have hbg : T.path.referenceBackground z.re p ≤ M :=
          le_trans (le_abs_self _) (hbgM z.re p hcomm_lt)
        have hfp_le : T.path.referenceLog p z.re ≤
            (∑ l : Fin m, |F.coefficient p l|) * Real.exp (T.path.referenceLog j z.re) + |M| := by
          rw [hdep]
          linarith [le_abs_self M]
        have hfp1 : 1 < T.path.referenceLog p z.re :=
          T.geometry.reference_positive sign j p z.re hroom
        have hgrow := hA (T.path.referenceLog j z.re) (by linarith)
          (T.path.referenceLog p z.re) (by linarith) hfp_le
        have hrate_pos_p : 0 < T.path.rate p z.re :=
          lt_of_lt_of_le (div_pos (by linarith) T.geometry.constant_positive)
            (T.geometry.real_rate_bounds sign j p z.re hroom).1
        have hΛp : T.path.rate p z.re ≤ |M| * A * Real.exp (T.path.referenceLog j z.re) *
            (1 + T.path.referenceLog j z.re) ^ pw := by
          have h1 := mul_le_mul_of_nonneg_left hgrow (abs_nonneg M)
          calc T.path.rate p z.re ≤ |M| * (T.path.referenceLog p z.re *
                (1 + Real.log (T.path.referenceLog p z.re)) ^ pw) := hrate_gen p
            _ ≤ |M| * (A * Real.exp (T.path.referenceLog j z.re) *
                (1 + T.path.referenceLog j z.re) ^ pw) := h1
            _ = |M| * A * Real.exp (T.path.referenceLog j z.re) *
                (1 + T.path.referenceLog j z.re) ^ pw := by ring
        have hlogp : Real.log (2 + T.path.rate p z.re) ≤
            Real.log (2 + |M| * A * Real.exp (T.path.referenceLog j z.re) *
              (1 + T.path.referenceLog j z.re) ^ pw) :=
          Real.log_le_log (by linarith) (by linarith)
        have haux := hF0 _ (le_trans (le_max_left _ _) hreadyJ)
        linarith [hlogp, haux, hfz, hD0, abs_nonneg floor]

end Hilbert16.MixedLayers
