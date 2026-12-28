import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealTower
import Hilbert16.FlagPaths.Rules
import Hilbert16.FlagPaths.TowerCompare
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealBlockEnd
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealBoundaryChain
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealCapped
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealFree
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealGood
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealPaths
import Hilbert16.OneRateLayers.PathSupply.OnPath.Tail
/-!
# Real control at free nodes followed by a dependent node

The block-boundary rule `f_i = T^2 + x`, `T = exp^[ℓ] (2 f_t)`, dominates the
dependent successor, whose logarithm is at most `T / 2`.
Source: 02-flags.tex:331–341,449–465.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply.OnPath

open Hilbert16.FlagPaths

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}
variable [FirstZero V]

theorem descendant_gt {n i : Fin m} (hin : i < n) {ℓ : ℕ}
    (hlinks : ∀ s, s < ℓ → LeadingChild F (descendant (F := F) n s) (descendant (F := F) n (s + 1))) :
    ∀ s, s ≤ ℓ → i < descendant (F := F) n s := by
  intro s
  induction s with
  | zero => intro _; exact hin
  | succ s ih => intro hs; exact (ih (by omega)).trans (hlinks s (by omega)).2.1

/-- The tower level `exp^[r] (2 f_t)` of the `q`-th path. -/
def towerLevel (V : ControlledPathVariations X J) (q : ℕ) (t : Fin k) (r : ℕ) : ℝ → ℝ :=
  levelFun r (fun s => 2 * pathLog V q (F.freeNode t) s)

theorem towerLevel_smooth (q : ℕ) (t : Fin k) (r : ℕ) : Smooth (towerLevel V q t r) :=
  levelFun_smooth ((pathLog_smooth V q _).const_mul 2) r

theorem deriv_sub_smooth {f g : ℝ → ℝ} (hf : Smooth f) (hg : Smooth g) {u : ℝ} :
    deriv (fun t => f t - g t) u = deriv f u - deriv g u :=
  ((((hf 1).differentiable (by norm_num) u).hasDerivAt).sub
    (((hg 1).differentiable (by norm_num) u).hasDerivAt)).deriv

theorem deriv_sq_smooth {g : ℝ → ℝ} (hg : Smooth g) (u : ℝ) :
    deriv (fun s => g s ^ 2) u = 2 * g u * deriv g u := by
  have hd : HasDerivAt g (deriv g u) u := (((hg 1).differentiable (by norm_num)) u).hasDerivAt
  have h2 : HasDerivAt (fun s => g s * g s) (deriv g u * g u + g u * deriv g u) u := hd.mul hd
  have e : (fun s => g s ^ 2) = fun s => g s * g s := funext fun s => sq _
  rw [e, h2.deriv]; ring

set_option maxHeartbeats 1000000 in
theorem good_boundary (hS : 1 ≤ S) {l : Fin k} (h : (F.freeNode l).val + 1 < m)
    (hdep : succNode (F.freeNode l) h ∉ Set.range F.freeNode)
    (hg : ∀ j, F.freeNode l < j → Good V S j) : Good V S (F.freeNode l) := by
  set i := F.freeNode l with hi_def
  set n := succNode i h with hn_def
  have hin : i < n := succNode_lt i h
  obtain ⟨ℓ, t, hℓ, hlinks, hlast, hrule⟩ :=
    boundary_data (X := X) (l := l) (n := n) (by simp [n, succNode, i]) hdep
  have hgt' := descendant_gt hin hlinks
  have hgn : Good V S n := hg n hin
  have hgt : Good V S (F.freeNode t) := by rw [← hlast]; exact hg _ (hgt' ℓ le_rfl)
  have hnt : n ≤ F.freeNode t := by
    rw [← hlast]
    have key : ∀ s, s ≤ ℓ → n ≤ descendant (F := F) n s := by
      intro s
      induction s with
      | zero => intro _; exact le_rfl
      | succ s ih => intro hs; exact (ih (by omega)).trans (hlinks s (by omega)).2.1.le
    exact key ℓ le_rfl
  -- the parameters
  set x0 : ℕ → ℝ := fun q => Real.log (A.scale (X.subsequence q) i) -
    ((Real.exp^[ℓ - 1]) (A.scale (X.subsequence q) (F.freeNode t) ^ 2)) ^ 2 with hx0_def
  have hx0 : ∀ q, 0 < x0 q := fun q => (hrule q).choose_spec.input_pos
  set T : ℕ → ℝ → ℝ := fun q => towerLevel V q t ℓ
  set F2 : ℕ → ℝ → ℝ := fun q s => T q s ^ 2 + expGap (x0 q) (anchorOf V q) s with hF2
  have hF2u : ∀ q u, F2 q u = T q u ^ 2 + expGap (x0 q) (anchorOf V q) u := fun _ _ => rfl
  have hTs : ∀ q, Smooth (T q) := fun q => towerLevel_smooth q t ℓ
  have hF2s : ∀ q, Smooth (F2 q) := fun q n =>
    (((hTs q) n).pow 2).add (expGap_smooth _ _ n)
  have hf : ∀ q u, startOf V q < u → pathLog V q i u = F2 q u := by
    intro q u hu
    rw [pathLog_boundary V (hrule q).choose_spec hu, towerFun_eq hℓ]
    rfl
  have hE : ∀ q, entering V q i = Real.log (2 + x0 q) := by
    intro q
    unfold entering FreePath.exceptional
    rw [V.same_exceptional q, (hrule q).choose_spec.anchor]
  -- jets of `2 f_t` and of the levels
  obtain ⟨Ct, Pt, hCt, hjt⟩ := hgt.jets
  have hbig : ∀ R, Tail (startOf V) (fun q u => R ≤ pathLog V q (F.freeNode t) u) := by
    intro R
    refine (hgt.exp_le.and (Tail.start_ge (tendsto_startOf V) R)).mono fun q u _ ⟨h1, h2⟩ => ?_
    have := Real.add_one_le_exp u; linarith
  have h2jets : ∀ r, Tail (startOf V) (fun q u => JetsAt S (levelConst S r (Ct, Pt)).1
      (levelConst S r (Ct, Pt)).2 (towerLevel V q t r) u) := by
    intro r
    refine (hjt.and (hbig 1)).mono fun q u _ ⟨hj, h1⟩ => ?_
    exact (JetsAt.const_mul_of_one_le hj (by norm_num) h1).levelFun (by linarith)
      ((pathLog_smooth V q _).const_mul 2) hCt r
  have hlev_ge : ∀ q u r, 2 * pathLog V q (F.freeNode t) u ≤ towerLevel V q t r u :=
    fun q u r => le_levelFun (fun s => 2 * pathLog V q (F.freeNode t) s) r u
  -- growth of `T`
  have hTder : Tail (startOf V) (fun q u => T q u ≤ deriv (T q) u) := by
    refine ((rate_ge_one hgt).and (hbig 0)).mono fun q u _ ⟨h1, h0⟩ => ?_
    have hd : deriv (fun s => 2 * pathLog V q (F.freeNode t) s) u =
        2 * deriv (pathLog V q (F.freeNode t)) u :=
      deriv_const_mul _ (((pathLog_smooth V q _) 1).differentiable (by norm_num) u)
    exact (levelFun_deriv_ge ((pathLog_smooth V q _).const_mul 2) (by linarith)
      (by rw [hd]; linarith) ℓ).2 hℓ
  have hT1 : Tail (startOf V) (fun q u => 1 ≤ T q u ∧ 2 * pathLog V q (F.freeNode t) u ≤ T q u) :=
    (hbig 1).mono fun q u _ h1 => ⟨by linarith [hlev_ge q u ℓ], hlev_ge q u ℓ⟩
  -- the chain bound for the successor
  have hchain := chain_bounds hlinks hlast (fun s hs => hg _ (hgt' s hs.le)) hgt ℓ hℓ le_rfl
  rw [Nat.sub_self] at hchain
  have hfnT : Tail (startOf V) (fun q u => pathLog V q n u ≤ T q u / 2) :=
    hchain.mono fun q u _ ⟨_, h2⟩ => by simpa [descendant, T, towerLevel, levelFun] using h2
  -- constants
  obtain ⟨Cn, Pn, hCn, hjn⟩ := hgn.jets
  set CT := (levelConst S ℓ (Ct, Pt)).1
  set PT := (levelConst S ℓ (Ct, Pt)).2
  have hCT : 0 ≤ CT := levelConst_nonneg S ℓ hCt
  set C2 := 2 ^ S * ((CT + 1) * (CT + 1)) + 1
  have hF2jets : Tail (startOf V) (fun q u => JetsAt S C2 (PT + PT) (F2 q) u) := by
    refine ((h2jets ℓ).and hT1).mono fun q u _ ⟨hj, h1, _⟩ => ?_
    have hsq := hj.mul hj h1 h1 (hTs q) (hTs q) hCT hCT
    have hsq' : JetsAt S (2 ^ S * ((CT + 1) * (CT + 1))) (PT + PT) (fun s => T q s ^ 2) u := by
      intro r hr hrS
      have := hsq r hr hrS
      simp only [sq] at this ⊢
      exact this
    exact JetsAt.add_expGap hsq' (by nlinarith) (fun n => ((hTs q) n).pow 2) (hx0 q)
  have hFd : ∀ q u, deriv (F2 q) u = 2 * T q u * deriv (T q) u + expGap (x0 q) (anchorOf V q) u := by
    intro q u
    rw [deriv_add_smooth (fun n => ((hTs q) n).pow 2) (expGap_smooth _ _),
      deriv_sq_smooth (hTs q), deriv_expGap]
  have hfd : ∀ q u, startOf V q < u → deriv (pathLog V q i) u = deriv (F2 q) u :=
    fun q u hu => deriv_eq_of_eqOn (hf q) hu
  have hxpos : ∀ q u, 0 < expGap (x0 q) (anchorOf V q) u := fun q u => expGap_pos (hx0 q) _ u
  -- the gap and its basic bounds
  have hG : ∀ q u, startOf V q < u → gapFun V q i n u = F2 q u - pathLog V q n u := by
    intro q u hu; simp only [gapFun]; rw [hf q u hu]
  have hbasic : Tail (startOf V) (fun q u =>
      1 ≤ T q u ∧ pathLog V q (F.freeNode t) u ≤ T q u ∧ 1 ≤ pathLog V q n u ∧
      pathLog V q n u ≤ T q u / 2 ∧ T q u ≤ deriv (T q) u) := by
    refine (((hT1.and (hgn.exp_le.and (Tail.start_ge (tendsto_startOf V) 0))).and hfnT).and
      (hTder.and ((hbig 0)))).mono fun q u _ ⟨⟨⟨⟨h1, h2⟩, he, hu0⟩, hfn⟩, hTd, hft0⟩ => ?_
    exact ⟨h1, by linarith, (Real.one_le_exp hu0.le).trans he, hfn, hTd⟩
  have hGlow : Tail (startOf V) (fun q u => F2 q u / 2 ≤ gapFun V q i n u ∧
      gapFun V q i n u ≤ F2 q u) := by
    refine hbasic.mono fun q u hu ⟨h1, _, hn1, hfn, _⟩ => ?_
    rw [hG q u hu, hF2u]
    have := hxpos q u
    have hTT : T q u ≤ T q u ^ 2 := by nlinarith
    constructor <;> linarith
  -- node fields
  have hnode_jets : UJets V S (fun q => pathLog V q i) :=
    ⟨C2, PT + PT, by positivity, hF2jets.mono fun q u hu hj => JetsAt.congr (hf q) hu hj⟩
  have hnode_exp : Tail (startOf V) (fun q u => Real.exp u ≤ pathLog V q i u) := by
    refine (hbasic.and hgt.exp_le).mono fun q u hu ⟨⟨h1, h2, _⟩, he⟩ => ?_
    rw [hf q u hu, hF2u]
    have := hxpos q u
    have hTT : T q u ≤ T q u ^ 2 := by nlinarith
    linarith
  have hnode_growth : UGrowth V (fun q => pathLog V q i) := by
    refine hbasic.mono fun q u hu ⟨h1, _, _, _, hTd⟩ => ?_
    simp only
    rw [hfd q u hu, hFd, hf q u hu, hF2u]
    have := hxpos q u
    have : T q u * T q u ≤ T q u * deriv (T q) u := mul_le_mul_of_nonneg_left hTd (by linarith)
    nlinarith
  -- gap fields
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (eventually_mul_plog_le_sq Cn Pn)
  have hgap_jets : UJets V S (fun q => gapFun V q i n) := by
    refine ⟨((C2 + Cn) * 1 * 2 ^ (max (PT + PT) Pn)) / (1 / 2) * 2 ^ (max (PT + PT) Pn),
      max (PT + PT) Pn, by positivity, ?_⟩
    refine (((hF2jets.and hjn).and hbasic).and (hGlow.and (hbig 2))).mono
      fun q u hu ⟨⟨⟨jF, jn⟩, h1, _, hn1, hfn, _⟩, ⟨g1, g2⟩, h2⟩ => ?_
    have hF21 : 1 ≤ F2 q u := by
      have := hxpos q u; rw [hF2u]; nlinarith
    have hnF : pathLog V q n u ≤ 1 * F2 q u := by
      rw [one_mul, hF2u]; have := hxpos q u; nlinarith
    have hraw := jets_sub_le jF jn hF21 hn1 (by rw [one_mul]) hnF le_rfl hF21
      (hF2s q) (pathLog_smooth V q n)
    have g1' : F2 q u / 2 ≤ F2 q u - pathLog V q n u := by rw [← hG q u hu]; exact g1
    have hF22 : 4 ≤ F2 q u := by
      have h4 : 4 ≤ T q u := by linarith [hlev_ge q u ℓ]
      have := hxpos q u; rw [hF2u]; nlinarith
    have hconv := jetsAt_of_le_mul (g := fun s => F2 q s - pathLog V q n s)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (show 1 / 2 * F2 q u ≤ F2 q u - pathLog V q n u by linarith)
      hF21 (show 1 / (1 / 2) ≤ F2 q u - pathLog V q n u by norm_num; linarith)
      (by positivity) hraw
    exact JetsAt.congr (hG q) hu hconv
  have hgap_large : ULarge V (fun q => gapFun V q i n) := by
    intro R
    refine ((hGlow.and hbasic).and (hbig (2 * R))).mono
      fun q u _ ⟨⟨⟨g1, _⟩, h1, h2, _⟩, hR⟩ => ?_
    simp only
    have := hxpos q u
    have : F2 q u ≥ T q u := by rw [hF2u]; nlinarith
    linarith
  have hgap_growth : UGrowth V (fun q => gapFun V q i n) := by
    refine (((hbasic.and hGlow).and hjn).and (hbig (T₀ + 1))).mono
      fun q u hu ⟨⟨⟨⟨h1, h2, hn1, hfn, hTd⟩, _, g2⟩, jn⟩, hR⟩ => ?_
    simp only
    rw [deriv_eq_of_eqOn (hG q) hu, deriv_sub_smooth (hF2s q) (pathLog_smooth V q n), hFd]
    have hΛ := jn 1 le_rfl hS
    rw [iteratedDeriv_one] at hΛ
    have hmono := plog_mono hn1 (show pathLog V q n u ≤ T q u by linarith) Pn
    have hTT := hT₀ (T q u) (by linarith)
    have hCn' := hCn
    have hΛT : deriv (pathLog V q n) u ≤ T q u ^ 2 := by
      have e1 : deriv (pathLog V q n) u ≤ Cn * pathLog V q n u * plog Pn (pathLog V q n u) :=
        (le_abs_self _).trans hΛ
      have e2 : Cn * pathLog V q n u * plog Pn (pathLog V q n u) ≤ Cn * T q u * plog Pn (T q u) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCn) hmono
          (plog_nonneg hn1 _) (by positivity)
      linarith
    have := hxpos q u
    have hG2 : gapFun V q i n u ≤ F2 q u := g2
    rw [hG q u hu, hF2u] at hG2 ⊢
    have : T q u * T q u ≤ T q u * deriv (T q) u := mul_le_mul_of_nonneg_left hTd (by linarith)
    nlinarith
  -- the tower as an exponential of the previous level
  obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
  set L : ℕ → ℝ → ℝ := fun q => towerLevel V q t ℓ'
  have hTL : ∀ q s, T q s = Real.exp (L q s) := by
    intro q s
    show towerLevel V q t ℓ s = Real.exp (towerLevel V q t ℓ' s)
    unfold towerLevel
    rw [hℓ', levelFun_succ]
  have hTd' : ∀ q u, deriv (T q) u = T q u * deriv (L q) u := by
    intro q u
    have := hasDerivAt_levelFun ((pathLog_smooth V q (F.freeNode t)).const_mul 2) ℓ' u
    show deriv (towerLevel V q t ℓ) u = towerLevel V q t ℓ u * deriv (towerLevel V q t ℓ') u
    unfold towerLevel
    rw [hℓ', this.deriv]
  set CL := (levelConst S ℓ' (Ct, Pt)).1
  set PL := (levelConst S ℓ' (Ct, Pt)).2
  have hCL : 0 ≤ CL := levelConst_nonneg S ℓ' hCt
  set K : ℝ := max (max CL ((PL : ℝ) + 1)) 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKC : CL ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKP : PL + 1 ≤ ⌈K⌉₊ := by
    have h1 : ((PL + 1 : ℕ) : ℝ) ≤ K := by
      push_cast; exact le_trans (le_max_right _ _) (le_max_left _ _)
    exact Nat.cast_le.1 (h1.trans (Nat.le_ceil K))
  obtain ⟨F₀, hF₀⟩ := eventually_atTop.1 (eventually_level_compare ℓ' K hK1)
  have hcmp : Tail (startOf V) (fun q u =>
      K * (1 + L q u) ^ ⌈K⌉₊ ≤ pathLog V q n u / 2 ∧ 1 ≤ L q u) := by
    refine (hchain.and ((hbig F₀).and (hbig 1))).mono fun q u _ ⟨⟨c1, _⟩, hR, h1⟩ => ?_
    have hc := hF₀ (pathLog V q (F.freeNode t) u) hR
    have e : (Real.exp^[ℓ]) (pathLog V q (F.freeNode t) u / 2) =
        Real.exp ((Real.exp^[ℓ']) (pathLog V q (F.freeNode t) u / 2)) := by
      rw [hℓ', Function.iterate_succ_apply']
    simp only [descendant] at c1
    rw [e] at c1
    refine ⟨?_, ?_⟩
    · have : L q u = (Real.exp^[ℓ']) (2 * pathLog V q (F.freeNode t) u) := rfl
      rw [this]; linarith
    · have := le_levelFun (fun s => 2 * pathLog V q (F.freeNode t) s) ℓ' u
      show 1 ≤ towerLevel V q t ℓ' u
      unfold towerLevel; linarith
  have hLder : Tail (startOf V) (fun q u => 0 ≤ deriv (L q) u ∧ deriv (L q) u ≤ pathLog V q n u / 2) := by
    refine ((h2jets ℓ').and (hcmp.and ((rate_ge_one hgt).and (hbig 0)))).mono
      fun q u _ ⟨hj, ⟨hc, hL1⟩, hr1, h0⟩ => ?_
    have hd : deriv (fun s => 2 * pathLog V q (F.freeNode t) s) u =
        2 * deriv (pathLog V q (F.freeNode t)) u :=
      deriv_const_mul _ (((pathLog_smooth V q _) 1).differentiable (by norm_num) u)
    have hge := (levelFun_deriv_ge ((pathLog_smooth V q _).const_mul 2) (by linarith)
      (by rw [hd]; linarith) ℓ').1
    refine ⟨by
      show 0 ≤ deriv (towerLevel V q t ℓ') u
      unfold towerLevel; linarith, ?_⟩
    have h1 := hj 1 le_rfl hS
    rw [iteratedDeriv_one] at h1
    have h2 : CL * L q u * plog PL (L q u) ≤ CL * (1 + L q u) ^ (PL + 1) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_plog_le hL1 PL) hCL
    have h3 : CL * (1 + L q u) ^ (PL + 1) ≤ K * (1 + L q u) ^ ⌈K⌉₊ :=
      mul_le_mul hKC (pow_le_pow_right₀ (by linarith) hKP) (by positivity) (by linarith)
    have h4 : deriv (L q) u ≤ CL * L q u * plog PL (L q u) := (le_abs_self _).trans h1
    linarith
  -- adjacent speed
  have hadj : ∃ C : ℝ, Tail (startOf V) (fun q u =>
      deriv (gapFun V q i (succNode i h)) u / gapFun V q i (succNode i h) u ≤
        C * deriv (pathLog V q (succNode i h)) u) := by
    refine ⟨6, ((((hLder.and hbasic).and hGlow).and (rate_ge_one hgn)).and hgn.growth).mono
      fun q u hu ⟨⟨⟨⟨⟨hL0, hLn⟩, h1, _, hn1, hfn, hTd⟩, g1, g2⟩, hr1⟩, hgr⟩ => ?_⟩
    show deriv (gapFun V q i n) u / gapFun V q i n u ≤ 6 * deriv (pathLog V q n) u
    simp only at hgr
    have hx := hxpos q u
    have hGpos : 0 < gapFun V q i n u := by
      have : 0 < F2 q u := by rw [hF2u]; positivity
      linarith
    rw [div_le_iff₀ hGpos, deriv_eq_of_eqOn (hG q) hu, deriv_sub_smooth (hF2s q)
      (pathLog_smooth V q n), hFd, hTd' q u]
    rw [hF2u] at g1
    have hLΛ : deriv (L q) u ≤ deriv (pathLog V q n) u := by linarith
    have hT2 : 0 ≤ T q u ^ 2 := by positivity
    have e1 : 2 * T q u * (T q u * deriv (L q) u) + expGap (x0 q) (anchorOf V q) u ≤
        (2 * deriv (L q) u + 1) * (T q u ^ 2 + expGap (x0 q) (anchorOf V q) u) := by
      nlinarith
    have e2 : (2 * deriv (L q) u + 1) * (T q u ^ 2 + expGap (x0 q) (anchorOf V q) u) ≤
        (2 * deriv (pathLog V q n) u + 1) * (2 * gapFun V q i n u) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    have e3 : (2 * deriv (pathLog V q n) u + 1) * (2 * gapFun V q i n u) ≤
        6 * deriv (pathLog V q n) u * gapFun V q i n u := by nlinarith
    have hΛ0 : 0 ≤ deriv (pathLog V q n) u := by linarith
    linarith
  -- logarithmic gap bound
  have hlog : ∃ C : ℝ, Tail (startOf V) (fun q u =>
      Real.log (1 + gapFun V q i (succNode i h) u) ≤
        C * entering V q i + C * pathLog V q (succNode i h) u) := by
    refine ⟨3, ((((hcmp.and hGlow).and hbasic).and ((value_le_of_le hnt hgn).and hgt.exp_le)).and
      ((Tail.start_ge (tendsto_startOf V) 0).and sub_anchor_le_exp)).mono
      fun q u hu ⟨⟨⟨⟨⟨hc, hL1⟩, g1, g2⟩, h1, _, hn1, hfn, _⟩, hv, he⟩, hu0, _, _, hua⟩ => ?_⟩
    show Real.log (1 + gapFun V q i n u) ≤ 3 * entering V q i + 3 * pathLog V q n u
    rw [hE q]
    have hx := hxpos q u
    have hGpos : 0 < gapFun V q i n u := by
      have : 0 < F2 q u := by rw [hF2u]; positivity
      linarith
    have hLn : L q u ≤ pathLog V q n u / 2 := by
      have : 1 + L q u ≤ K * (1 + L q u) ^ ⌈K⌉₊ := by
        have hk : 1 ≤ ⌈K⌉₊ := Nat.one_le_iff_ne_zero.2 (by positivity)
        calc 1 + L q u = 1 * (1 + L q u) ^ 1 := by ring
          _ ≤ K * (1 + L q u) ^ ⌈K⌉₊ :=
            mul_le_mul hK1 (pow_le_pow_right₀ (by linarith) hk) (by positivity) (by linarith)
      linarith
    set E := Real.log (2 + x0 q)
    have hE0 : 0 ≤ E := Real.log_nonneg (by linarith [hx0 q])
    have hexpE : Real.exp E = 2 + x0 q := Real.exp_log (by linarith [hx0 q])
    have hbound : 1 + gapFun V q i n u ≤
        Real.exp (Real.log 2 + 2 * L q u + E + Real.exp u) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), hexpE]
      have hT2 : T q u ^ 2 = Real.exp (2 * L q u) := by
        rw [hTL, ← Real.exp_nat_mul]; norm_num
      have hgF : 1 + gapFun V q i n u ≤ 1 + F2 q u := by linarith
      rw [hF2u, hT2] at hgF
      have hxle : expGap (x0 q) (anchorOf V q) u ≤ x0 q * Real.exp (Real.exp u) := by
        unfold expGap
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hua) (hx0 q).le
      have hE2 : 1 ≤ Real.exp (2 * L q u) := Real.one_le_exp (by linarith)
      have hEu : 1 ≤ Real.exp (Real.exp u) := Real.one_le_exp (Real.exp_pos u).le
      have := hx0 q
      nlinarith [mul_le_mul hE2 hEu zero_le_one (by positivity)]
    have hlog := Real.log_le_log (by linarith) hbound
    rw [Real.log_exp] at hlog
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hun : Real.exp u ≤ pathLog V q n u := he.trans hv
    nlinarith
  -- entering speed
  have hspeed : ∃ C : ℝ, 0 < C ∧ Tail (startOf V) (fun q u =>
      C < entering V q i →
        Real.exp (entering V q i) * Real.exp (u - anchorOf V q) / C ≤ deriv (pathLog V q i) u) := by
    refine ⟨2, two_pos, hbasic.mono fun q u hu ⟨h1, _, _, _, hTd⟩ hlt => ?_⟩
    rw [hE q] at hlt ⊢
    rw [Real.exp_log (by linarith [hx0 q]), hfd q u hu, hFd]
    have h5 : (5 : ℝ) ≤ Real.exp 2 := by
      have := Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num); norm_num at this; linarith
    have hx3 : 3 ≤ x0 q := by
      have := Real.exp_lt_exp.2 hlt
      rw [Real.exp_log (by linarith [hx0 q])] at this
      linarith
    have hTT : 0 ≤ 2 * T q u * deriv (T q) u := by
      have : 0 ≤ deriv (T q) u := by linarith
      positivity
    unfold expGap
    have := Real.exp_pos (u - anchorOf V q)
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    nlinarith
  obtain ⟨gj, gl, gg⟩ := gap_fields_of_adjacent h (hg _ hin) hgap_jets hgap_large hgap_growth
  exact ⟨hnode_jets, hnode_exp, hnode_growth, gj, gl, gg, fun _ => hadj,
    fun hi => absurd ⟨l, rfl⟩ hi, fun _ => hlog, fun _ => hspeed⟩

end Hilbert16.OneRateLayers.PathSupply.OnPath
