import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.RealFree
import Hilbert16.FlagPaths.RealGood
import Hilbert16.OneRateLayers.PathSupply.Pending.TaylorVectorDefect
import Hilbert16.OneRateLayers.PathSupply.RealRates
/-! # The values of a path at an earlier column

An explicit path through one term of a selected sequence, read at an earlier column after its start, has values
which bound the term from above by a fixed iterate of the exponential at every node, once the column is late enough
for the coefficients, the shift and the backgrounds. The free rules hold on the domains once they hold everywhere.
Source: `02-flags.tex:288–336,429–487`; `03-separation.tex:911–919,959–980`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.EarlierColumn

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology

theorem exp_iter_mono_step (n : ℕ) (t : ℝ) :
    (Real.exp^[n]) t ≤ (Real.exp^[n + 1]) t := by
  rw [Function.iterate_succ_apply']
  linarith [Real.add_one_le_exp ((Real.exp^[n]) t)]

theorem exp_iter_mono {a b : ℕ} (hab : a ≤ b) (t : ℝ) :
    (Real.exp^[a]) t ≤ (Real.exp^[b]) t := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (exp_iter_mono_step _ t)

theorem exp_iter_strictMono (n : ℕ) : StrictMono (Real.exp^[n]) := by
  induction n with
  | zero => exact strictMono_id
  | succ n ih =>
    intro x y hxy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Real.exp_strictMono (ih hxy)

theorem two_mul_le_exp_iter2 {x : ℝ} (hx : 0 ≤ x) :
    2 * x ≤ (Real.exp^[2]) x := by
  change 2 * x ≤ Real.exp (Real.exp x)
  have hy1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hxy : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hq := Real.quadratic_le_exp_of_nonneg (Real.exp_nonneg x)
  nlinarith

theorem sq_le_exp_iter3 {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 ≤ (Real.exp^[3]) x := by
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have hx2 : x ^ 2 ≤ 2 * Real.exp x := by linarith
  exact hx2.trans (two_mul_le_exp_iter2 (Real.exp_nonneg x))

theorem complex_exp_iterate_ofReal (n : ℕ) (x : ℝ) :
    (Complex.exp^[n]) (x : ℂ) = (((Real.exp^[n]) x : ℝ) : ℂ) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← Complex.ofReal_exp]
    exact ih (Real.exp x)

theorem freePath_freeLog_ofReal {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (u : ℝ) (hu : P.start < u) (c : Fin k) :
    P.freeLog (u : ℂ) c = ((P.referenceLog (F.freeNode c) u : ℝ) : ℂ) := by
  apply Complex.ext
  · simpa using (P.free_agreement c u hu).symm
  · simpa using P.freeLog_real u hu c

theorem flagSequence_background_bound {m k : ℕ} {F : FlagSignature m k}
    (A₀ : FlagSequence F) :
    ∃ B_bg : ℝ, 0 < B_bg ∧ ∀ idx : ℕ, ∀ l : Fin m, |A₀.background idx l| ≤ B_bg := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (eventually_all.2 fun l => Hilbert16.FlagPaths.eventually_abs_background_le A₀ l)
  refine ⟨1 + (∑ l : Fin m, (|A₀.backgroundLimit l| + 1)) +
    ∑ idx ∈ Finset.range N₀, ∑ l : Fin m, |A₀.background idx l|, by positivity, ?_⟩
  intro idx l
  have hsum_nonneg : 0 ≤ ∑ idx' ∈ Finset.range N₀, ∑ l' : Fin m, |A₀.background idx' l'| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlim_nonneg : 0 ≤ ∑ l' : Fin m, (|A₀.backgroundLimit l'| + 1) :=
    Finset.sum_nonneg fun _ _ => by positivity
  by_cases hlt : idx < N₀
  · have h1 : |A₀.background idx l| ≤ ∑ l' : Fin m, |A₀.background idx l'| :=
      Finset.single_le_sum (f := fun l' => |A₀.background idx l'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    have h2 : ∑ l' : Fin m, |A₀.background idx l'| ≤
        ∑ idx' ∈ Finset.range N₀, ∑ l' : Fin m, |A₀.background idx' l'| :=
      Finset.single_le_sum (f := fun idx' => ∑ l' : Fin m, |A₀.background idx' l'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.2 hlt)
    linarith
  · have hge : N₀ ≤ idx := Nat.le_of_not_lt hlt
    have h1 : |A₀.background idx l| ≤ |A₀.backgroundLimit l| + 1 := hN₀ idx hge l
    have h2 : |A₀.backgroundLimit l| + 1 ≤ ∑ l' : Fin m, (|A₀.backgroundLimit l'| + 1) :=
      Finset.single_le_sum (f := fun l' => |A₀.backgroundLimit l'| + 1)
        (fun _ _ => by positivity) (Finset.mem_univ l)
    linarith

theorem deriv_iter_zero : ∀ r : ℕ,
    ((fun g : ℝ → ℂ => deriv g)^[r]) (fun _ : ℝ => (0 : ℂ)) = fun _ : ℝ => (0 : ℂ)
  | 0 => rfl
  | r + 1 => by
    rw [Function.iterate_succ_apply]
    have hd : deriv (fun _ : ℝ => (0 : ℂ)) = fun _ : ℝ => (0 : ℂ) :=
      funext fun _ => deriv_const _ (0 : ℂ)
    rw [hd]
    exact deriv_iter_zero r

theorem norm_realJet_const_le (c B_bg : ℝ) (hc : |c| ≤ B_bg) (hB : 0 < B_bg)
    (r : ℕ) (u : ℝ) :
    ‖realJet r (fun _ : ℝ => (c : ℂ)) u‖ ≤ B_bg := by
  cases r with
  | zero =>
    change ‖(c : ℂ)‖ ≤ B_bg
    simpa [Complex.norm_real] using hc
  | succ r =>
    unfold realJet
    rw [Function.iterate_succ_apply]
    have hd : deriv (fun _ : ℝ => (c : ℂ)) = fun _ : ℝ => (0 : ℂ) :=
      funext fun _ => deriv_const _ (c : ℂ)
    rw [hd, deriv_iter_zero r]
    simp [hB.le]

/-- Controlled first-order background variations along an explicit path family with constant
reference backgrounds. -/
def constantVariations {m k : ℕ} {F : FlagSignature m k}
    {A₀ : FlagSequence F} {B_bg : ℝ} (hB_bg : 0 < B_bg)
    (hbg : ∀ idx l, |A₀.background idx l| ≤ B_bg) {B_q : ℝ}
    (X_q : ExplicitFlagPaths A₀ B_q)
    (hdom_eq : ∀ n, (X_q.path n).domain = {z : ℂ | (X_q.path n).start < z.re}) :
    ControlledPathVariations X_q 1 :=
  have hDo : ∀ n, IsOpen {z : ℂ | (X_q.path n).anchor - B_q < z.re} := fun _ =>
    isOpen_lt continuous_const Complex.continuous_re
  have hdom : ∀ n, {z : ℂ | (X_q.path n).anchor - B_q < z.re} ⊆ (X_q.path n).domain := by
    intro n z hz
    rw [hdom_eq n]
    exact lt_trans (X_q.backstep n) hz
  have hjet : ∀ n (l : Fin m) (r : ℕ) (u : ℝ),
      ‖realJet r (fun t => (((X_q.path n).referenceBackground t l : ℝ) : ℂ)) u‖ ≤ B_bg := by
    intro n l r u
    have heq : (fun t => (((X_q.path n).referenceBackground t l : ℝ) : ℂ)) =
        fun _ => ((A₀.background (X_q.subsequence n) l : ℝ) : ℂ) := by
      funext t
      rw [X_q.background_constant n t]
    rw [heq]
    exact norm_realJet_const_le _ B_bg (hbg (X_q.subsequence n) l) hB_bg r u
  { path := X_q.path
    same_free := fun _ => rfl
    same_anchor := fun _ => rfl
    same_exceptional := fun _ => rfl
    backstep := X_q.backstep
    first := 0
    width := 4
    width_large := le_rfl
    constant := B_bg
    constant_positive := hB_bg
    determination := fun n _ _ => taylorDetermination (X_q.path n) _ (hDo n) (hdom n)
      (taylorVector 1 (X_q.path n)) (taylorVector_smooth 1 (X_q.path n))
    background := fun n _ _ l => taylorBackground 1 _ (hDo n)
      (fun t => (X_q.path n).referenceBackground t l)
      (referenceBackground_apply_smooth (X_q.path n) l)
      B_bg hB_bg (fun a _ u _ => hjet n l a u)
    path_domain := fun n _ _ _ hz => hdom n hz.1
    domain := fun _ _ _ _ _ hz => hz.1
    background_domain := fun _ _ _ _ _ _ hz => hz.1
    current_background := fun _ _ _ _ _ _ _ => rfl
    real_background := fun _ _ _ _ _ => rfl
    background_bound := fun _ _ _ _ => le_rfl
    background_defect := fun n _ _ _ l => ⟨B_bg, fun z _ =>
      realTaylor_one_defect_le (fun t => (X_q.path n).referenceBackground t l)
        (referenceBackground_apply_smooth (X_q.path n) l) B_bg z (hjet n l 2 z.re)⟩ }

def aimedCoeffBound {m k : ℕ} {F : FlagSignature m k}
    (_A₀ : FlagSequence F) (B_bg : ℝ) : ℝ :=
  4 + B_bg + ∑ i : Fin m, ∑ r : Fin m, |F.coefficient i r|

def towerBoundSteps (d : ℕ) (j : Fin d) : ℕ :=
  (d - 1 - j.val) * (2 * d + 16) + 4

theorem towerBoundSteps_step {m : ℕ} {j r : Fin m} (hjr : j < r)
    {s : ℕ} (hs : s ≤ 2 * m + 16) :
    towerBoundSteps m r + s ≤ towerBoundSteps m j := by
  unfold towerBoundSteps
  have hjlt : j.val < r.val := hjr
  have hrlt : r.val < m := r.isLt
  have h1 : m - 1 - r.val + 1 ≤ m - 1 - j.val := by omega
  have h2 : (m - 1 - r.val + 1) * (2 * m + 16) ≤ (m - 1 - j.val) * (2 * m + 16) :=
    Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

theorem towerBoundSteps_anti {m : ℕ} {r l : Fin m} (hrl : r ≤ l) :
    towerBoundSteps m l ≤ towerBoundSteps m r := by
  unfold towerBoundSteps
  have h1 : m - 1 - l.val ≤ m - 1 - r.val := by
    have : r.val ≤ l.val := hrl
    omega
  have h2 := Nat.mul_le_mul_right (2 * m + 16) h1
  omega

theorem chain_strictMono_bound {m k : ℕ} {F : FlagSignature m k}
    {length : ℕ} (chain : Fin (length + 1) → Fin m)
    (hlead : ∀ a : Fin length, LeadingChild F (chain a.castSucc) (chain a.succ)) :
    ∀ (t : ℕ) (ht : t ≤ length), (chain 0).val + t ≤ (chain ⟨t, by omega⟩).val := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    have hstep : (chain (⟨t, by omega⟩ : Fin length).castSucc).val <
        (chain (⟨t, by omega⟩ : Fin length).succ).val := (hlead ⟨t, by omega⟩).2.1
    simp only [Fin.castSucc_mk, Fin.succ_mk] at hstep
    omega

/-- Upper bound for every target scale in terms of a fixed iterate of `Real.exp` applied to the
scale read at a shifted anchor `a_q ≤ P.anchor`. -/
theorem scale_le_towerBound {m k : ℕ} {F : FlagSignature m k}
    (A₀ : FlagSequence F) {B_bg : ℝ} (hB_bg : 0 < B_bg) {idx : ℕ}
    (hbg_idx : ∀ i, |A₀.background idx i| ≤ B_bg) {P : FreePath F}
    {B_full : ℝ} {tuning : Fin k → ℝ} {a_q : ℝ}
    (hp_start : P.start < a_q) (hp_le : a_q ≤ P.anchor)
    (hp_thru : ∀ i, P.referenceLog i P.anchor = Real.log (A₀.scale idx i))
    (hp_rules : ∀ l, GlobalFreeNodeRule A₀ idx P B_full tuning l)
    (htuning : ∀ l, tuning l ≤ 1)
    (hC_le : aimedCoeffBound A₀ B_bg ≤ Real.exp a_q)
    (hexp_diff : Real.exp (P.anchor - a_q) ≤ Real.exp a_q)
    (hexp_le : ∀ i, Real.exp a_q ≤ P.referenceLog i a_q)
    (hord : ∀ i j, i ≤ j → P.referenceLog j a_q ≤ P.referenceLog i a_q) :
    ∀ j : Fin m, A₀.scale idx j ≤
      (Real.exp^[towerBoundSteps m j]) (Real.exp (P.referenceLog j a_q)) := by
  let S' : Fin m → ℝ := fun i => Real.exp (P.referenceLog i a_q)
  have hC4 : 4 ≤ aimedCoeffBound A₀ B_bg := by
    unfold aimedCoeffBound
    have hsum : 0 ≤ ∑ i : Fin m, ∑ r : Fin m, |F.coefficient i r| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hlog4 : ∀ i, 4 ≤ P.referenceLog i a_q := fun i =>
    (hC4.trans hC_le).trans (hexp_le i)
  have hS4 : ∀ i, 4 ≤ S' i := fun i => by
    dsimp [S']
    have := hlog4 i
    linarith [Real.add_one_le_exp (P.referenceLog i a_q)]
  have hlog_le_S : ∀ i, P.referenceLog i a_q ≤ S' i := fun i => by
    dsimp [S']
    linarith [Real.add_one_le_exp (P.referenceLog i a_q)]
  have hS_ord : ∀ i j, i ≤ j → S' j ≤ S' i := fun i j hij =>
    Real.exp_le_exp.2 (hord i j hij)
  have hC_S : ∀ i, aimedCoeffBound A₀ B_bg ≤ S' i := fun i =>
    (hC_le.trans (hexp_le i)).trans (hlog_le_S i)
  have hdiff_S : ∀ i, Real.exp (P.anchor - a_q) ≤ S' i := fun i =>
    (hexp_diff.trans (hexp_le i)).trans (hlog_le_S i)
  have key : ∀ d : ℕ, ∀ j : Fin m, m - 1 - j.val = d →
      A₀.scale idx j ≤ (Real.exp^[towerBoundSteps m j]) (S' j) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro j hj_eq
      have ih_gt : ∀ r : Fin m, j < r →
          A₀.scale idx r ≤ (Real.exp^[towerBoundSteps m r]) (S' r) := by
        intro r hjr
        exact ih (m - 1 - r.val) (by
          have hjlt : j.val < r.val := hjr
          have hrlt : r.val < m := r.isLt
          omega) r rfl
      by_cases hfree : j ∈ Set.range F.freeNode
      · obtain ⟨l, hl_eq⟩ := hfree
        subst hl_eq
        rcases hp_rules l with ⟨hlast, h1⟩ | ⟨next, hnext, h2a | ⟨d_own, child, hcap, hτ0, hgap_lt, _, _, _, _, _⟩⟩ |
          ⟨length, chain, terminal, hlen, hch0, hch_last, hlead, hx0_pos, _, h3⟩
        · -- Branch 1: smallest free node
          have ha_anc : P.start < P.anchor := lt_of_lt_of_le hp_start hp_le
          have hlog_aq : P.referenceLog (F.freeNode l) a_q = Real.exp a_q := by
            rw [P.free_agreement l a_q hp_start, (h1 (a_q : ℂ)).1]
            exact Complex.exp_ofReal_re a_q
          have hlog_anc : Real.log (A₀.scale idx (F.freeNode l)) = Real.exp P.anchor := by
            rw [← hp_thru (F.freeNode l), P.free_agreement l P.anchor ha_anc, (h1 (P.anchor : ℂ)).1]
            exact Complex.exp_ofReal_re P.anchor
          have hprod : Real.exp P.anchor ≤ (S' (F.freeNode l)) ^ 2 := by
            have heq : Real.exp P.anchor = Real.exp a_q * Real.exp (P.anchor - a_q) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [heq]
            have h1' : Real.exp a_q ≤ S' (F.freeNode l) :=
              (hexp_le _).trans (hlog_le_S _)
            have h2' : Real.exp (P.anchor - a_q) ≤ S' (F.freeNode l) := hdiff_S _
            nlinarith [Real.exp_pos a_q, Real.exp_pos (P.anchor - a_q)]
          have hsq : Real.log (A₀.scale idx (F.freeNode l)) ≤
              (Real.exp^[3]) (S' (F.freeNode l)) := by
            rw [hlog_anc]
            exact hprod.trans (sq_le_exp_iter3 (by linarith [hS4 (F.freeNode l)]))
          have hexp4 : A₀.scale idx (F.freeNode l) ≤
              (Real.exp^[4]) (S' (F.freeNode l)) := by
            rw [← Real.exp_log (A₀.positive idx (F.freeNode l)), Function.iterate_succ_apply']
            exact Real.exp_le_exp.2 hsq
          exact hexp4.trans (exp_iter_mono (by unfold towerBoundSteps; omega) _)
        · -- Branch 2a: uncapped gap
          set r := F.freeNode next
          have hjr : F.freeNode l < r := by
            rw [Fin.lt_def]; dsimp [r]; omega
          rcases h2a with ⟨_, hgap_pos, _, hform⟩
          set gap := Real.log (A₀.scale idx (F.freeNode l)) - Real.log (A₀.scale idx r)
          have heval := congrArg Complex.re (hform (a_q : ℂ))
          rw [freePath_freeLog_ofReal P a_q hp_start l,
            freePath_freeLog_ofReal P a_q hp_start next] at heval
          have hexp_re : (((gap : ℂ) * Complex.exp ((a_q : ℂ) - (P.anchor : ℂ))).re) =
              gap * Real.exp (a_q - P.anchor) := by
            rw [show (a_q : ℂ) - (P.anchor : ℂ) = ((a_q - P.anchor : ℝ) : ℂ) by push_cast; ring,
              ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
          simp only [Complex.add_re, Complex.ofReal_re, hexp_re] at heval
          have hr_nonneg : 0 ≤ P.referenceLog r a_q := by linarith [hlog4 r]
          have hgap_prod : gap * Real.exp (a_q - P.anchor) ≤ S' (F.freeNode l) := by
            have : gap * Real.exp (a_q - P.anchor) ≤ P.referenceLog (F.freeNode l) a_q := by
              linarith
            exact this.trans (hlog_le_S _)
          have hgap_bound : gap ≤ (S' (F.freeNode l)) ^ 2 := by
            have hmul := mul_le_mul_of_nonneg_right hgap_prod (Real.exp_nonneg (P.anchor - a_q))
            have hcancel : gap * Real.exp (a_q - P.anchor) * Real.exp (P.anchor - a_q) = gap := by
              rw [mul_assoc, ← Real.exp_add]
              simp
            rw [hcancel] at hmul
            have hd := hdiff_S (F.freeNode l)
            nlinarith [hS4 (F.freeNode l)]
          set W := (Real.exp^[towerBoundSteps m r]) (S' (F.freeNode l))
          have hS_le_W : S' (F.freeNode l) ≤ W := exp_iter_mono (Nat.zero_le _) _
          have hW4 : 4 ≤ W := (hS4 _).trans hS_le_W
          have hr_scale : A₀.scale idx r ≤ W :=
            (ih_gt r hjr).trans ((Real.exp_monotone.iterate _) (hS_ord _ _ hjr.le))
          have hr_log : Real.log (A₀.scale idx r) ≤ W := by
            have := Real.add_one_le_exp (Real.log (A₀.scale idx r))
            rw [Real.exp_log (A₀.positive idx r)] at this
            linarith
          have hlog_sum : Real.log (A₀.scale idx (F.freeNode l)) ≤ (2 * W) ^ 2 := by
            have h1' : Real.log (A₀.scale idx (F.freeNode l)) =
                Real.log (A₀.scale idx r) + gap := by dsimp [gap]; ring
            have h2' : gap ≤ W ^ 2 := by nlinarith [hS4 (F.freeNode l)]
            nlinarith
          have hiter5 : Real.log (A₀.scale idx (F.freeNode l)) ≤ (Real.exp^[5]) W := by
            have h2W : 2 * W ≤ (Real.exp^[2]) W := two_mul_le_exp_iter2 (by linarith)
            have hsq2 : (2 * W) ^ 2 ≤ ((Real.exp^[2]) W) ^ 2 := by
              nlinarith [hW4]
            have hsq3 : ((Real.exp^[2]) W) ^ 2 ≤ (Real.exp^[5]) W := by
              rw [show (5 : ℕ) = 3 + 2 by rfl, Function.iterate_add_apply (f := Real.exp) 3 2 W]
              exact sq_le_exp_iter3 (by
                have := exp_iter_mono (Nat.zero_le 2) W
                linarith)
            exact hlog_sum.trans (hsq2.trans hsq3)
          have hexp6 : A₀.scale idx (F.freeNode l) ≤
              (Real.exp^[towerBoundSteps m r + 6]) (S' (F.freeNode l)) := by
            have hstep6 : Real.exp ((Real.exp^[5]) W) =
                (Real.exp^[towerBoundSteps m r + 6]) (S' (F.freeNode l)) := by
              rw [show towerBoundSteps m r + 6 = 6 + towerBoundSteps m r by omega,
                Function.iterate_add_apply]
              rfl
            rw [← Real.exp_log (A₀.positive idx (F.freeNode l)), ← hstep6]
            exact Real.exp_le_exp.2 hiter5
          exact hexp6.trans (exp_iter_mono (towerBoundSteps_step hjr (by omega)) _)
        · -- Branch 2b: capped gap
          set r := F.freeNode next
          set ch := F.freeNode child
          have hjr : F.freeNode l < r := by rw [Fin.lt_def]; dsimp [r]; omega
          have hjch : F.freeNode l < ch := hcap.2.2.1
          set k_max := max (towerBoundSteps m r) (towerBoundSteps m ch)
          set W := (Real.exp^[k_max]) (S' (F.freeNode l))
          have hr_scale : A₀.scale idx r ≤ W := by
            calc A₀.scale idx r ≤ (Real.exp^[towerBoundSteps m r]) (S' r) := ih_gt r hjr
              _ ≤ (Real.exp^[towerBoundSteps m r]) (S' (F.freeNode l)) :=
                (Real.exp_monotone.iterate _) (hS_ord _ _ hjr.le)
              _ ≤ W := exp_iter_mono (le_max_left _ _) _
          have hch_scale : A₀.scale idx ch ≤ W := by
            calc A₀.scale idx ch ≤ (Real.exp^[towerBoundSteps m ch]) (S' ch) := ih_gt ch hjch
              _ ≤ (Real.exp^[towerBoundSteps m ch]) (S' (F.freeNode l)) :=
                (Real.exp_monotone.iterate _) (hS_ord _ _ hjch.le)
              _ ≤ W := exp_iter_mono (le_max_right _ _) _
          have hr_log : Real.log (A₀.scale idx r) ≤ W := by
            have := Real.add_one_le_exp (Real.log (A₀.scale idx r))
            rw [Real.exp_log (A₀.positive idx r)] at this
            linarith
          have hgap_W : Real.log (A₀.scale idx (F.freeNode l)) - Real.log (A₀.scale idx r) ≤ W := by
            have h1' : tuning l * A₀.scale idx ch ≤ 1 * A₀.scale idx ch :=
              mul_le_mul_of_nonneg_right (htuning l) (A₀.positive idx ch).le
            linarith
          have hW0 : 0 ≤ W := by
            have : 4 ≤ W := (hS4 _).trans (exp_iter_mono (Nat.zero_le _) _)
            linarith
          have hlog_2W : Real.log (A₀.scale idx (F.freeNode l)) ≤ (Real.exp^[2]) W :=
            (by linarith : Real.log (A₀.scale idx (F.freeNode l)) ≤ 2 * W).trans
              (two_mul_le_exp_iter2 hW0)
          have hk_step : k_max + 3 ≤ towerBoundSteps m (F.freeNode l) := by
            have h1' := towerBoundSteps_step hjr (s := 3) (by omega)
            have h2' := towerBoundSteps_step hjch (s := 3) (by omega)
            unfold k_max
            omega
          have hexp3 : A₀.scale idx (F.freeNode l) ≤
              (Real.exp^[k_max + 3]) (S' (F.freeNode l)) := by
            have hstep3 : Real.exp ((Real.exp^[2]) W) =
                (Real.exp^[k_max + 3]) (S' (F.freeNode l)) := by
              rw [show k_max + 3 = 3 + k_max by omega, Function.iterate_add_apply]
              rfl
            rw [← Real.exp_log (A₀.positive idx (F.freeNode l)), ← hstep3]
            exact Real.exp_le_exp.2 hlog_2W
          exact hexp3.trans (exp_iter_mono hk_step _)
        · -- Branch 3: tower boundary
          set r := F.freeNode terminal
          have hchain_end := chain_strictMono_bound chain hlead length le_rfl
          have hlast_eq : (⟨length, by omega⟩ : Fin (length + 1)) = Fin.last length :=
            Fin.ext rfl
          rw [hlast_eq, hch_last, hch0] at hchain_end
          have hjr : F.freeNode l < r := by
            rw [Fin.lt_def]; dsimp [r]; omega
          have hlen_le : length ≤ m := by
            have := r.isLt
            omega
          set tower₀ := (Real.exp^[length - 1]) (A₀.scale idx r ^ 2)
          set x₀ := Real.log (A₀.scale idx (F.freeNode l)) - tower₀ ^ 2
          have heval := congrArg Complex.re (h3 (a_q : ℂ))
          rw [freePath_freeLog_ofReal P a_q hp_start l,
            freePath_freeLog_ofReal P a_q hp_start terminal] at heval
          have hterm_re : ((((Complex.exp^[length - 1])
              (Complex.exp ((P.referenceLog (F.freeNode terminal) a_q : ℝ) : ℂ) ^ 2)) ^ 2).re) =
              (((Real.exp^[length - 1]) (Real.exp (P.referenceLog (F.freeNode terminal) a_q) ^ 2)) ^ 2) := by
            rw [← Complex.ofReal_exp, ← Complex.ofReal_pow, complex_exp_iterate_ofReal,
              ← Complex.ofReal_pow, Complex.ofReal_re]
          have hexp_re : (((x₀ : ℂ) * Complex.exp ((a_q : ℂ) - (P.anchor : ℂ))).re) =
              x₀ * Real.exp (a_q - P.anchor) := by
            rw [show (a_q : ℂ) - (P.anchor : ℂ) = ((a_q - P.anchor : ℝ) : ℂ) by push_cast; ring,
              ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
          simp only [Complex.add_re, Complex.ofReal_re] at heval
          rw [hterm_re, hexp_re] at heval
          have hsq_nonneg : 0 ≤ (((Real.exp^[length - 1])
              (Real.exp (P.referenceLog (F.freeNode terminal) a_q) ^ 2)) ^ 2) := sq_nonneg _
          have hx0_prod : x₀ * Real.exp (a_q - P.anchor) ≤ S' (F.freeNode l) := by
            have : x₀ * Real.exp (a_q - P.anchor) ≤ P.referenceLog (F.freeNode l) a_q := by
              linarith
            exact this.trans (hlog_le_S _)
          have hx0_bound : x₀ ≤ (S' (F.freeNode l)) ^ 2 := by
            have hmul := mul_le_mul_of_nonneg_right hx0_prod (Real.exp_nonneg (P.anchor - a_q))
            have hcancel : x₀ * Real.exp (a_q - P.anchor) * Real.exp (P.anchor - a_q) = x₀ := by
              rw [mul_assoc, ← Real.exp_add]; simp
            rw [hcancel] at hmul
            have hd := hdiff_S (F.freeNode l)
            nlinarith [hS4 (F.freeNode l)]
          set W := (Real.exp^[towerBoundSteps m r]) (S' (F.freeNode l))
          have hS_le_W : S' (F.freeNode l) ≤ W := exp_iter_mono (Nat.zero_le _) _
          have hW4 : 4 ≤ W := (hS4 _).trans hS_le_W
          have hr_scale : A₀.scale idx r ≤ W :=
            (ih_gt r hjr).trans ((Real.exp_monotone.iterate _) (hS_ord _ _ hjr.le))
          have hr_sq : A₀.scale idx r ^ 2 ≤ (Real.exp^[3]) W := by
            have h1' : A₀.scale idx r ^ 2 ≤ W ^ 2 := by
              nlinarith [A₀.positive idx r]
            exact h1'.trans (sq_le_exp_iter3 (by linarith))
          have htower_le : tower₀ ≤ (Real.exp^[length - 1 + 3]) W := by
            change (Real.exp^[length - 1]) (A₀.scale idx r ^ 2) ≤ (Real.exp^[length - 1 + 3]) W
            rw [Function.iterate_add_apply]
            exact (Real.exp_monotone.iterate (length - 1)) hr_sq
          have htower_nonneg : 0 ≤ tower₀ := by
            dsimp [tower₀]
            cases length with
            | zero => omega
            | succ len' =>
              cases len' with
              | zero => simp; positivity
              | succ len'' =>
                rw [Nat.add_sub_cancel, Function.iterate_succ_apply']
                exact Real.exp_nonneg _
          have htower_sq : tower₀ ^ 2 ≤ (Real.exp^[m + 6]) W := by
            have h1' : tower₀ ^ 2 ≤ ((Real.exp^[length - 1 + 3]) W) ^ 2 := by
              nlinarith
            have h2' : ((Real.exp^[length - 1 + 3]) W) ^ 2 ≤
                (Real.exp^[3 + (length - 1 + 3)]) W := by
              rw [Function.iterate_add_apply (f := Real.exp) 3 (length - 1 + 3) W]
              apply sq_le_exp_iter3
              have : 4 ≤ (Real.exp^[length - 1 + 3]) W :=
                hW4.trans (exp_iter_mono (Nat.zero_le _) _)
              linarith
            exact (h1'.trans h2').trans
              (exp_iter_mono (a := 3 + (length - 1 + 3)) (b := m + 6) (by omega) W)
          have hx0_W : x₀ ≤ (Real.exp^[m + 6]) W := by
            have h1' : x₀ ≤ W ^ 2 := by nlinarith [hS4 (F.freeNode l)]
            exact (h1'.trans (sq_le_exp_iter3 (by linarith))).trans
              (exp_iter_mono (a := 3) (b := m + 6) (by omega) W)
          have hlog_all : Real.log (A₀.scale idx (F.freeNode l)) ≤ (Real.exp^[m + 8]) W := by
            have hsum_eq : Real.log (A₀.scale idx (F.freeNode l)) = tower₀ ^ 2 + x₀ := by
              dsimp [x₀]; ring
            have h2Z : tower₀ ^ 2 + x₀ ≤ 2 * (Real.exp^[m + 6]) W := by linarith
            have hZ0 : 0 ≤ (Real.exp^[m + 6]) W := by
              have := hW4.trans (exp_iter_mono (Nat.zero_le (m + 6)) W); linarith
            have hiter2 : 2 * (Real.exp^[m + 6]) W ≤ (Real.exp^[m + 8]) W := by
              rw [show m + 8 = 2 + (m + 6) by omega,
                Function.iterate_add_apply (f := Real.exp) 2 (m + 6) W]
              exact two_mul_le_exp_iter2 hZ0
            rw [hsum_eq]
            exact h2Z.trans hiter2
          have hexp_m9 : A₀.scale idx (F.freeNode l) ≤
              (Real.exp^[towerBoundSteps m r + (m + 9)]) (S' (F.freeNode l)) := by
            have hstep9 : Real.exp ((Real.exp^[m + 8]) W) =
                (Real.exp^[towerBoundSteps m r + (m + 9)]) (S' (F.freeNode l)) := by
              rw [show towerBoundSteps m r + (m + 9) = (1 + (m + 8)) + towerBoundSteps m r by omega,
                Function.iterate_add_apply (f := Real.exp) (1 + (m + 8)) (towerBoundSteps m r) _,
                Function.iterate_add_apply (f := Real.exp) 1 (m + 8) _, Function.iterate_one]
            rw [← Real.exp_log (A₀.positive idx (F.freeNode l)), ← hstep9]
            exact Real.exp_le_exp.2 hlog_all
          exact hexp_m9.trans (exp_iter_mono (towerBoundSteps_step hjr (by omega)) _)
      · -- Case A: dependent node
        have hlt : j.val + 1 < m := by
          by_contra hlast
          exact hfree (Hilbert16.FlagPaths.last_mem_range (by have := j.isLt; omega))
        set r := Hilbert16.FlagPaths.succNode j hlt
        have hjr : j < r := Hilbert16.FlagPaths.succNode_lt j hlt
        set W := (Real.exp^[towerBoundSteps m r]) (S' j)
        have hS_le_W : S' j ≤ W := exp_iter_mono (Nat.zero_le _) _
        have hW4 : 4 ≤ W := (hS4 j).trans hS_le_W
        have hterm : ∀ l : Fin m, F.coefficient j l * A₀.scale idx l ≤
            |F.coefficient j l| * W := by
          intro l
          by_cases hlj : l ≤ j
          · rw [F.triangular j l hlj, zero_mul]
            exact mul_nonneg (abs_nonneg _) (by linarith)
          · have hjl : j < l := lt_of_not_ge hlj
            have hrl : r ≤ l := Hilbert16.FlagPaths.succNode_le_of_lt hlt hjl
            have hl_W : A₀.scale idx l ≤ W := by
              calc A₀.scale idx l ≤ (Real.exp^[towerBoundSteps m l]) (S' l) := ih_gt l hjl
                _ ≤ (Real.exp^[towerBoundSteps m l]) (S' j) :=
                  (Real.exp_monotone.iterate _) (hS_ord j l hjl.le)
                _ ≤ W := exp_iter_mono (towerBoundSteps_anti hrl) _
            calc F.coefficient j l * A₀.scale idx l
                ≤ |F.coefficient j l| * A₀.scale idx l :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (A₀.positive idx l).le
              _ ≤ |F.coefficient j l| * W :=
                  mul_le_mul_of_nonneg_left hl_W (abs_nonneg _)
        have hsum_le : ∑ l : Fin m, F.coefficient j l * A₀.scale idx l ≤
            (∑ l : Fin m, |F.coefficient j l|) * W := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun l _ => hterm l
        have hcoeff_le_C : (∑ l : Fin m, |F.coefficient j l|) + B_bg ≤
            aimedCoeffBound A₀ B_bg := by
          unfold aimedCoeffBound
          have hrow : ∑ l : Fin m, |F.coefficient j l| ≤
              ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l| :=
            Finset.single_le_sum (f := fun i => ∑ l : Fin m, |F.coefficient i l|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.mem_univ j)
          linarith
        have hbg_j : A₀.background idx j ≤ B_bg * W := by
          have h1' : A₀.background idx j ≤ B_bg := (le_abs_self _).trans (hbg_idx j)
          nlinarith
        have hdep_log : Real.log (A₀.scale idx j) ≤ W ^ 2 := by
          rw [A₀.exact_dependency idx j hfree]
          have h1' : ∑ l : Fin m, F.coefficient j l * A₀.scale idx l + A₀.background idx j ≤
              ((∑ l : Fin m, |F.coefficient j l|) + B_bg) * W := by linarith
          have h2' : ((∑ l : Fin m, |F.coefficient j l|) + B_bg) * W ≤
              aimedCoeffBound A₀ B_bg * W :=
            mul_le_mul_of_nonneg_right hcoeff_le_C (by linarith)
          have h3' : aimedCoeffBound A₀ B_bg ≤ W := (hC_S j).trans hS_le_W
          nlinarith
        have hiter3 : Real.log (A₀.scale idx j) ≤ (Real.exp^[3]) W :=
          hdep_log.trans (sq_le_exp_iter3 (by linarith))
        have hexp4 : A₀.scale idx j ≤ (Real.exp^[towerBoundSteps m r + 4]) (S' j) := by
          have hstep4 : Real.exp ((Real.exp^[3]) W) =
              (Real.exp^[towerBoundSteps m r + 4]) (S' j) := by
            rw [show towerBoundSteps m r + 4 = 4 + towerBoundSteps m r by omega,
              Function.iterate_add_apply]
            rfl
          rw [← Real.exp_log (A₀.positive idx j), ← hstep4]
          exact Real.exp_le_exp.2 hiter3
        exact hexp4.trans (exp_iter_mono (towerBoundSteps_step hjr (by omega)) _)
  exact fun j => key _ j rfl

/-- The free rules at every complex argument hold on the domain. -/
theorem freeNodeRule_of_global {m k : ℕ} {F : FlagSignature m k}
    {A' : FlagSequence F} {q : ℕ} {P : FreePath F} {B : ℝ} {tuning : Fin k → ℝ} {l : Fin k}
    (h : GlobalFreeNodeRule A' q P B tuning l) :
    FreeNodeRule A' q P B tuning l := by
  rcases h with ⟨hlast, h1⟩ | ⟨next, hnext, ⟨hnc, hg, hu, hf⟩ | ⟨d, c, hc, hτ, hglt, hfl, hu, hg, hx, hf⟩⟩ |
    ⟨len, ch, term, hlen, hc0, hcl, hld, hx, hu, hf⟩
  · exact Or.inl ⟨hlast, fun z _ => h1 z⟩
  · exact Or.inr (Or.inl ⟨next, hnext, Or.inl ⟨hnc, hg, hu, fun z _ => hf z⟩⟩)
  · exact Or.inr (Or.inl ⟨next, hnext, Or.inr ⟨d, c, hc, hτ, hglt, hfl, hu, hg, hx, fun z _ => hf z⟩⟩)
  · exact Or.inr (Or.inr ⟨len, ch, term, hlen, hc0, hcl, hld, hx, hu, fun z _ => hf z⟩)

#print axioms exp_iter_mono_step
#print axioms exp_iter_mono
#print axioms exp_iter_strictMono
#print axioms two_mul_le_exp_iter2
#print axioms sq_le_exp_iter3
#print axioms complex_exp_iterate_ofReal
#print axioms freePath_freeLog_ofReal
#print axioms flagSequence_background_bound
#print axioms deriv_iter_zero
#print axioms norm_realJet_const_le
#print axioms constantVariations
#print axioms aimedCoeffBound
#print axioms towerBoundSteps
#print axioms towerBoundSteps_step
#print axioms towerBoundSteps_anti
#print axioms chain_strictMono_bound
#print axioms scale_le_towerBound
#print axioms freeNodeRule_of_global

end Hilbert16.CleanRoom.EarlierColumn
