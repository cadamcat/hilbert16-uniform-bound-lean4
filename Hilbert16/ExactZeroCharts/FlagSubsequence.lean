import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-!
# Subsequences of flag sequences

A strictly monotone reindexing of a flag sequence is again a flag sequence,
with saturation preserved. This supplies the flag half of the regime-witness
transfer (C2 route a): points move to a retained subsequence while the flag
moves with them, so index alignment is kept.
-/

noncomputable section

namespace Hilbert16.ExactZeroCharts

open Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Reindex a flag sequence along a strictly monotone subsequence. -/
def flagComap {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    {sub : ℕ → ℕ} (hsub : StrictMono sub) : FlagSequence F where
  scale := fun q => A.scale (sub q)
  positive := fun q i => A.positive (sub q) i
  diverges := fun i => (A.diverges i).comp hsub.tendsto_atTop
  hierarchy := fun i j hij => (A.hierarchy i j hij).comp hsub.tendsto_atTop
  background := fun q => A.background (sub q)
  backgroundLimit := A.backgroundLimit
  background_converges := A.background_converges.comp hsub.tendsto_atTop
  exact_dependency := fun q i hi => A.exact_dependency (sub q) i hi

/-- Eventually statements pull back along a subsequence tending to infinity. -/
theorem eventually_comap {P : ℕ → Prop} {sub : ℕ → ℕ} (hsub : StrictMono sub)
    (h : ∀ᶠ q in atTop, P q) : ∀ᶠ q in atTop, P (sub q) :=
  hsub.tendsto_atTop.eventually h

/-- Same-height is symmetric. -/
theorem sameHeight_symm {m k : ℕ} {F : FlagSignature m k} (B : FlagSequence F)
    {i j : Fin m} (h : SameHeight B i j) : SameHeight B j i := by
  unfold SameHeight at h ⊢
  obtain ⟨h1, h2⟩ := h
  exact ⟨h2, h1⟩

/-- Same-height comparisons persist under reindexing. -/
theorem sameHeight_comap {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    {sub : ℕ → ℕ} (hsub : StrictMono sub) {i j : Fin m}
    (h : SameHeight A i j) : SameHeight (flagComap A hsub) i j := by
  obtain ⟨⟨N₁, h₁⟩, ⟨N₂, h₂⟩⟩ := h
  exact ⟨⟨N₁, eventually_comap hsub h₁⟩, ⟨N₂, eventually_comap hsub h₂⟩⟩

/-- Height separation persists under reindexing. -/
theorem heightSeparated_comap {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    {sub : ℕ → ℕ} (hsub : StrictMono sub)
    (h : HeightSeparated A) : HeightSeparated (flagComap A hsub) := by
  intro i j hij
  rcases h i j hij with hsame | hbig
  · exact Or.inl (sameHeight_comap A hsub hsame)
  · exact Or.inr (fun N => eventually_comap hsub (hbig N))

/-- Bigness in every exponential implies the upper bound half of same-height
is impossible on the same sequence. -/
theorem not_sameHeight_of_big {m k : ℕ} {F : FlagSignature m k} (B : FlagSequence F)
    {i j : Fin m} (hbig : ∀ N : ℕ, ∀ᶠ q in atTop, (Real.exp^[N]) (B.scale q j) < B.scale q i)
    (hsame : SameHeight B i j) : False := by
  obtain ⟨⟨N₁, h₁⟩, _⟩ := hsame
  have h₂ := hbig N₁
  have hboth : ∀ᶠ q in atTop,
      (Real.exp^[N₁]) (B.scale q j) < B.scale q i ∧ B.scale q i ≤ (Real.exp^[N₁]) (B.scale q j) :=
    h₂.and h₁
  obtain ⟨q, hq⟩ := hboth.exists
  exact lt_irrefl _ (lt_of_lt_of_le hq.1 hq.2)

/-- Pull a bigness barrier back along the subsequence. -/
theorem big_comap {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    {sub : ℕ → ℕ} (hsub : StrictMono sub) {i j : Fin m}
    (hbig : ∀ N : ℕ, ∀ᶠ q in atTop, (Real.exp^[N]) (A.scale q j) < A.scale q i) :
    ∀ N : ℕ, ∀ᶠ q in atTop,
      (Real.exp^[N]) ((flagComap A hsub).scale q j) < (flagComap A hsub).scale q i :=
  fun N => eventually_comap hsub (hbig N)

/-- Saturation persists under reindexing. Given same-height on the subsequence,
bigness for the original sequence in either direction contradicts it, so
same-height holds originally and both the strict inequality and the logarithmic
limit transfer. -/
theorem saturated_comap {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    {sub : ℕ → ℕ} (hsub : StrictMono sub)
    (h : Saturated A) : Saturated (flagComap A hsub) := by
  refine ⟨heightSeparated_comap A hsub h.1, ?_⟩
  intro i j hi hj hsame
  have hsame_symm : SameHeight (flagComap A hsub) j i := sameHeight_symm _ hsame
  rcases lt_trichotomy i j with hlt | heq | hgt
  · -- i < j: bigness for A contradicts same-height for the comap.
    have hA : SameHeight A i j := by
      by_contra hcon
      have hbig : ∀ N : ℕ, ∀ᶠ q in atTop, (Real.exp^[N]) (A.scale q j) < A.scale q i := by
        rcases h.1 i j hlt with hsameA | hbigA
        · exact absurd hsameA hcon
        · exact hbigA
      exact not_sameHeight_of_big _ (big_comap A hsub hbig) hsame
    obtain ⟨_, hlim⟩ := h.2 i j hi hj hA
    refine ⟨hlt, ?_⟩
    have heqfun : (fun q => Real.log ((flagComap A hsub).scale q j) /
        Real.log ((flagComap A hsub).scale q i)) =
        (fun q' => Real.log (A.scale q' j) / Real.log (A.scale q' i)) ∘ sub := rfl
    rw [heqfun]
    exact hlim.comp hsub.tendsto_atTop
  · -- i = j contradicts the free/dependent side conditions.
    subst heq
    exact absurd hj (hi)
  · -- j < i: bigness the other way around contradicts the symmetric same-height,
    -- and same-height the other way gives i < j against the hypothesis.
    have hA : SameHeight A i j := by
      by_contra hcon
      have hAji : SameHeight A j i := by
        by_contra hconji
        have hbig : ∀ N : ℕ, ∀ᶠ q in atTop, (Real.exp^[N]) (A.scale q i) < A.scale q j := by
          rcases h.1 j i hgt with hsameA | hbigA
          · exact absurd hsameA hconji
          · exact hbigA
        exact not_sameHeight_of_big _ (big_comap A hsub hbig) hsame_symm
      exact hcon (sameHeight_symm _ hAji)
    obtain ⟨hlt', _⟩ := h.2 i j hi hj hA
    exact absurd hlt' (lt_asymm hgt)

/-- Tracked logarithms give asymptotic scale ratios: if log-differences
vanish, exponential scale ratios tend to 1. Feeds SameHeight/hierarchy
inheritance for tracking perturbations (W1/familywise producer): divergence
is INHERITED from the tracked witness via log-continuity, not constructed
fresh (witness flags are point-pinned by `flag_scale`, so fresh divergence
inside a fixed room is unavailable — the diverges wall). Remaining inputs:
log-tracking itself (realLogarithm continuity at tracked points) and the
ratio-`→ 0` saturation limits (sensitivity estimates, core). -/
theorem trackingScaleRatio {u v : ℕ → ℝ}
    (h : Tendsto (fun q => u q - v q) atTop (𝓝 0)) :
    Tendsto (fun q => Real.exp (u q) / Real.exp (v q)) atTop (𝓝 1) := by
  have e : (fun q => Real.exp (u q) / Real.exp (v q)) =
      fun q => Real.exp (u q - v q) := by
    funext q
    rw [Real.exp_sub]
  rw [e, show (1 : ℝ) = Real.exp 0 by simp]
  exact (Real.continuous_exp.tendsto 0).comp h

/-- Hierarchy transfers across asymptotic ratios: if `a/b → 1` and
`b/c → 0` (all positive denominators), then `a/c → 0`. With
`trackingScaleRatio` this moves the hierarchy axiom from a witness to its
tracking perturbation, factor by factor. -/
theorem hierarchyTransfer {a b c : ℕ → ℝ} (hb : ∀ q, 0 < b q) (hc : ∀ q, 0 < c q)
    (hab : Tendsto (fun q => a q / b q) atTop (𝓝 1))
    (hbc : Tendsto (fun q => b q / c q) atTop (𝓝 0)) :
    Tendsto (fun q => a q / c q) atTop (𝓝 0) := by
  have e : (fun q => a q / c q) = fun q => (a q / b q) * (b q / c q) := by
    funext q
    have h1 : b q ≠ 0 := ne_of_gt (hb q)
    have h2 : c q ≠ 0 := ne_of_gt (hc q)
    field_simp
  rw [e]
  simpa using hab.mul hbc

/-- Asymptotic ratios invert: if `a/b → 1` (positive), then `b/a → 1`.
Supplies the return factor of the hierarchy transfer chain. -/
theorem ratioInv {a b : ℕ → ℝ} (ha : ∀ q, 0 < a q) (hb : ∀ q, 0 < b q)
    (h : Tendsto (fun q => a q / b q) atTop (𝓝 1)) :
    Tendsto (fun q => b q / a q) atTop (𝓝 1) := by
  have e : (fun q => b q / a q) = fun q => (a q / b q)⁻¹ := by
    funext q
    rw [inv_div]
  rw [e, show (1 : ℝ) = 1⁻¹ by simp]
  exact (continuousAt_inv₀ one_ne_zero).tendsto.comp h

/-- Tracked hierarchy assembly: original hierarchy plus both tracked/original
ratios tending to 1 gives tracked hierarchy. Combines `hierarchyTransfer`
(tracked/original vs original/original) with `ratioInv` (return factor) in
one product. -/
theorem trackedHierarchy {a b c d : ℕ → ℝ} (hb : ∀ q, 0 < b q)
    (hc : ∀ q, 0 < c q) (hd : ∀ q, 0 < d q)
    (hab : Tendsto (fun q => a q / b q) atTop (𝓝 1))
    (hbc : Tendsto (fun q => b q / c q) atTop (𝓝 0))
    (hdc : Tendsto (fun q => d q / c q) atTop (𝓝 1)) :
    Tendsto (fun q => a q / d q) atTop (𝓝 0) := by
  have s1 : Tendsto (fun q => a q / c q) atTop (𝓝 0) :=
    hierarchyTransfer hb hc hab hbc
  have s2 : Tendsto (fun q => c q / d q) atTop (𝓝 1) :=
    ratioInv hd hc hdc
  have e : (fun q => a q / d q) = fun q => (a q / c q) * (c q / d q) := by
    funext q
    have h1 : c q ≠ 0 := ne_of_gt (hc q)
    have h2 : d q ≠ 0 := ne_of_gt (hd q)
    field_simp
  rw [e]
  simpa using s1.mul s2

/-- Asymptotic ratios give eventual linear bounds above: if `a/b → 1`
(positive denominator), then `a < 2 * b` eventually. Workhorse for
SameHeight transfer to tracking perturbations. -/
theorem eventually_ratio_lt {a b : ℕ → ℝ} (hb : ∀ q, 0 < b q)
    (h : Tendsto (fun q => a q / b q) atTop (𝓝 1)) :
    ∀ᶠ q in atTop, a q < 2 * b q := by
  filter_upwards [h.eventually (Iio_mem_nhds one_lt_two)] with q hq
  have hq' : a q / b q < 2 := hq
  rw [div_lt_iff₀ (hb q)] at hq'
  exact hq'

/-- Asymptotic ratios give eventual linear bounds below: if `a/b → 1`
(positive denominator), then `b / 2 < a` eventually. -/
theorem eventually_ratio_gt {a b : ℕ → ℝ} (hb : ∀ q, 0 < b q)
    (h : Tendsto (fun q => a q / b q) atTop (𝓝 1)) :
    ∀ᶠ q in atTop, b q / 2 < a q := by
  filter_upwards [h.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with q hq
  have hq' : (1 : ℝ) / 2 < a q / b q := hq
  rw [lt_div_iff₀ (hb q)] at hq'
  linarith

/-- Linear functions are eventually dominated by the exponential: the growth
fact crossing linear ratio-bounds into exponential iterates for SameHeight
transfer (`2 * X ≤ exp X` for large `X`, via `(1 + X/2)^2`). -/
theorem eventually_linear_le_exp : ∀ᶠ x in atTop, 2 * x ≤ Real.exp x := by
  filter_upwards [eventually_ge_atTop 0] with X hX
  have h1 : (0 : ℝ) ≤ X / 2 + 1 := by linarith
  have h2 : (X / 2 + 1) ^ 2 ≤ (Real.exp (X / 2)) ^ 2 := by
    apply pow_le_pow_left₀ h1 (Real.add_one_le_exp (X / 2))
  have h3 : (Real.exp (X / 2)) ^ 2 = Real.exp X := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have h4 : 2 * X ≤ (X / 2 + 1) ^ 2 := by nlinarith [sq_nonneg (X / 2 - 1)]
  rw [h3] at h2
  exact h4.trans h2

/-- General growth fact: every linear function is eventually dominated by the
exponential (the `C = 2` case above is `eventually_linear_le_exp`). SameHeight
transfer needs arbitrary constants to absorb ratio-bound factors at every
exp-iterate level. -/
theorem eventually_const_mul_le_exp (C : ℝ) : ∀ᶠ x in atTop, C * x ≤ Real.exp x := by
  filter_upwards [eventually_ge_atTop (max 0 (4 * C))] with X hX
  have hX0 : (0 : ℝ) ≤ X := le_trans (le_max_left _ _) hX
  have hC4 : (0 : ℝ) ≤ X / 4 - C := by
    have := (max_le_iff.mp hX).2
    linarith
  have h1 : (0 : ℝ) ≤ X / 2 + 1 := by linarith
  have h2 : (X / 2 + 1) ^ 2 ≤ (Real.exp (X / 2)) ^ 2 := by
    apply pow_le_pow_left₀ h1 (Real.add_one_le_exp (X / 2))
  have h3 : (Real.exp (X / 2)) ^ 2 = Real.exp X := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have h4 : C * X ≤ (X / 2 + 1) ^ 2 := by
    nlinarith [mul_nonneg hX0 hC4, sq_nonneg (X / 2 + 1), hX0, hC4]
  rw [h3] at h2
  exact h4.trans h2

#print axioms flagComap
#print axioms eventually_comap
#print axioms sameHeight_symm
#print axioms sameHeight_comap
#print axioms heightSeparated_comap
#print axioms not_sameHeight_of_big
#print axioms big_comap
#print axioms saturated_comap
#print axioms trackingScaleRatio
#print axioms hierarchyTransfer
#print axioms ratioInv
#print axioms trackedHierarchy
#print axioms eventually_ratio_lt
#print axioms eventually_ratio_gt
#print axioms eventually_linear_le_exp
#print axioms eventually_const_mul_le_exp

/-- Exp-iterates tend to infinity: divergent scales stay divergent through
any fixed number of exponentials. Feeds the SameHeight growth application
at every iterate level. -/
theorem tendsto_exp_iterate_atTop (N : ℕ) :
    Tendsto (fun t : ℝ => (Real.exp^[N]) t) atTop atTop := by
  induction N with
  | zero => exact tendsto_id
  | succ n ih =>
    have e : (fun t : ℝ => (Real.exp^[n.succ]) t) =
        Real.exp ∘ (fun t => (Real.exp^[n]) t) := by
      funext t
      simp only [Function.iterate_succ_apply', Function.comp_apply]
    rw [e]
    exact Real.tendsto_exp_atTop.comp ih

/-- Exp-iterates are monotone: ratio-bound factors propagate inward through
exp-iterate levels for the SameHeight comparison. -/
theorem monotone_exp_iterate (N : ℕ) :
    Monotone (fun t : ℝ => (Real.exp^[N]) t) := by
  induction N with
  | zero => exact monotone_id
  | succ n ih =>
    have e : (fun t : ℝ => (Real.exp^[n.succ]) t) =
        Real.exp ∘ (fun t => (Real.exp^[n]) t) := by
      funext t
      simp only [Function.iterate_succ_apply', Function.comp_apply]
    rw [e]
    exact Real.exp_monotone.comp ih

#print axioms tendsto_exp_iterate_atTop
#print axioms monotone_exp_iterate

/-- Tracked divergence: ratio → 1 against a divergent positive sequence
gives divergence. Instantiates growth facts at tracked points. -/
theorem diverges_of_ratio_one {s t : ℕ → ℝ} (hs : ∀ q, 0 < s q)
    (hdiv : Tendsto s atTop atTop)
    (hr : Tendsto (fun q => t q / s q) atTop (𝓝 1)) :
    Tendsto t atTop atTop := by
  have hgt := eventually_ratio_gt hs hr
  have hdiv2 : Tendsto (fun q => s q / 2) atTop atTop :=
    Tendsto.atTop_div_const (show (0 : ℝ) < 2 by norm_num) hdiv
  exact tendsto_atTop_mono' atTop (hgt.mono fun q hq => le_of_lt hq) hdiv2

#print axioms diverges_of_ratio_one

/-- Ladder core: doubling inside exp-iterates is absorbed by one more
exponential, uniformly in the level. The induction needs no growth fact —
growth applies once, at the use site. Key step of the SameHeight growth
ladder (N → N+2). -/
theorem exp_iterate_double_le (N : ℕ) :
    ∀ᶠ t in atTop, (Real.exp^[N]) (2 * t) ≤ Real.exp ((Real.exp^[N]) t) := by
  induction N with
  | zero =>
    filter_upwards [eventually_const_mul_le_exp 2] with t ht
    simpa using ht
  | succ n ih =>
    filter_upwards [ih] with t ht
    simp only [Function.iterate_succ_apply']
    exact Real.exp_monotone ht

#print axioms exp_iterate_double_le

/-- Per-direction SameHeight transfer: an original exp-iterate bound plus
both tracked/original ratios tending to 1 yields a tracked bound two levels
up. Assembles ratio bounds, iterate monotonicity, the ladder core, and one
growth application at the top iterate level. -/
theorem sameHeightTransferAux {si sj ti tj : ℕ → ℝ} {N : ℕ}
    (hsi : ∀ q, 0 < si q) (hsj : ∀ q, 0 < sj q)
    (hti : ∀ q, 0 < ti q) (htj : ∀ q, 0 < tj q)
    (hdivS : Tendsto sj atTop atTop)
    (hsN : ∀ᶠ q in atTop, si q ≤ (Real.exp^[N]) (sj q))
    (hab : Tendsto (fun q => ti q / si q) atTop (𝓝 1))
    (hba : Tendsto (fun q => tj q / sj q) atTop (𝓝 1)) :
    ∃ M, ∀ᶠ q in atTop, ti q ≤ (Real.exp^[M]) (tj q) := by
  have e1 : ∀ᶠ q in atTop, ti q ≤ 2 * si q :=
    (eventually_ratio_lt hsi hab).mono fun q hq => le_of_lt hq
  have e2 : ∀ᶠ q in atTop, sj q ≤ 2 * tj q := by
    have h := eventually_ratio_gt hsj hba
    exact h.mono fun q hq => by linarith
  have hdivT : Tendsto tj atTop atTop :=
    diverges_of_ratio_one hsj hdivS hba
  have hEtj : Tendsto (fun q => (Real.exp^[N]) (tj q)) atTop atTop :=
    (tendsto_exp_iterate_atTop N).comp hdivT
  have hEetj : Tendsto (fun q => Real.exp ((Real.exp^[N]) (tj q))) atTop atTop :=
    Real.tendsto_exp_atTop.comp hEtj
  have gro : ∀ᶠ q in atTop,
      2 * Real.exp ((Real.exp^[N]) (tj q)) ≤
        Real.exp (Real.exp ((Real.exp^[N]) (tj q))) :=
    hEetj.eventually (eventually_const_mul_le_exp 2)
  have lad : ∀ᶠ q in atTop,
      (Real.exp^[N]) (2 * tj q) ≤ Real.exp ((Real.exp^[N]) (tj q)) :=
    hdivT.eventually (exp_iterate_double_le N)
  have monoN := monotone_exp_iterate N
  refine ⟨N.succ.succ, ?_⟩
  filter_upwards [e1, hsN, e2, lad, gro] with q h1 hN h2 hlad hgro
  have m1 : (Real.exp^[N]) (sj q) ≤ (Real.exp^[N]) (2 * tj q) := monoN h2
  calc ti q ≤ 2 * si q := h1
    _ ≤ 2 * (Real.exp^[N]) (sj q) :=
      mul_le_mul_of_nonneg_left hN (by norm_num)
    _ ≤ 2 * (Real.exp^[N]) (2 * tj q) :=
      mul_le_mul_of_nonneg_left m1 (by norm_num)
    _ ≤ 2 * Real.exp ((Real.exp^[N]) (tj q)) :=
      mul_le_mul_of_nonneg_left hlad (by norm_num)
    _ ≤ Real.exp (Real.exp ((Real.exp^[N]) (tj q))) := hgro
    _ = (Real.exp^[N.succ.succ]) (tj q) := by
      simp only [Function.iterate_succ_apply']

#print axioms sameHeightTransferAux

/-- SameHeight transfers across per-coordinate asymptotic ratios (both
directions from `sameHeightTransferAux`):
tracked flags keep finite exponential-height comparability. -/
theorem sameHeightTransfer {m k : ℕ} {F : FlagSignature m k}
    (S T : FlagSequence F)
    (hratio : ∀ i, Tendsto (fun q => T.scale q i / S.scale q i) atTop (𝓝 1))
    {i j : Fin m} (h : SameHeight S i j) : SameHeight T i j := by
  unfold SameHeight at h ⊢
  obtain ⟨⟨N₁, h₁⟩, ⟨N₂, h₂⟩⟩ := h
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM⟩ := sameHeightTransferAux (fun q => S.positive q i)
      (fun q => S.positive q j) (fun q => T.positive q i)
      (fun q => T.positive q j) (S.diverges j) h₁ (hratio i) (hratio j)
    exact ⟨M, hM⟩
  · obtain ⟨M, hM⟩ := sameHeightTransferAux (fun q => S.positive q j)
      (fun q => S.positive q i) (fun q => T.positive q j)
      (fun q => T.positive q i) (S.diverges i) h₂ (hratio j) (hratio i)
    exact ⟨M, hM⟩

#print axioms sameHeightTransfer

/-- Bigness transfers across tracking ratios: bigness two levels up plus
both tracked/original ratios tending to 1 yields tracked bigness. The
doubled argument is absorbed by the ladder core; growth applies once at the
top iterate level; the original diverges instantiates both. -/
theorem bignessTransferAux {si sj ti tj : ℕ → ℝ} {M : ℕ}
    (hsi : ∀ q, 0 < si q) (hsj : ∀ q, 0 < sj q)
    (hdivS : Tendsto sj atTop atTop)
    (hbig : ∀ᶠ q in atTop, (Real.exp^[M.succ.succ]) (sj q) < si q)
    (hij : Tendsto (fun q => ti q / si q) atTop (𝓝 1))
    (hjj : Tendsto (fun q => tj q / sj q) atTop (𝓝 1)) :
    ∀ᶠ q in atTop, (Real.exp^[M]) (tj q) < ti q := by
  have egtI : ∀ᶠ q in atTop, si q / 2 < ti q :=
    eventually_ratio_gt hsi hij
  have eltJ : ∀ᶠ q in atTop, tj q < 2 * sj q :=
    eventually_ratio_lt hsj hjj
  have hESj : Tendsto (fun q => (Real.exp^[M]) (sj q)) atTop atTop :=
    (tendsto_exp_iterate_atTop M).comp hdivS
  have hEESj : Tendsto (fun q => Real.exp ((Real.exp^[M]) (sj q))) atTop atTop :=
    Real.tendsto_exp_atTop.comp hESj
  have lad : ∀ᶠ q in atTop,
      (Real.exp^[M]) (2 * sj q) ≤ Real.exp ((Real.exp^[M]) (sj q)) :=
    hdivS.eventually (exp_iterate_double_le M)
  have gro : ∀ᶠ q in atTop,
      2 * Real.exp ((Real.exp^[M]) (sj q)) ≤
        Real.exp (Real.exp ((Real.exp^[M]) (sj q))) :=
    hEESj.eventually (eventually_const_mul_le_exp 2)
  have hbigM : ∀ᶠ q in atTop,
      Real.exp (Real.exp ((Real.exp^[M]) (sj q))) < si q := by
    simpa only [Function.iterate_succ_apply'] using hbig
  have monoM := monotone_exp_iterate M
  filter_upwards [egtI, eltJ, lad, gro, hbigM] with q hgt hlt hlad hgro hbigq
  have m1 : (Real.exp^[M]) (tj q) ≤ (Real.exp^[M]) (2 * sj q) := by
    apply monoM
    linarith [hlt]
  have chain : 2 * (Real.exp^[M]) (tj q) < si q := by
    calc 2 * (Real.exp^[M]) (tj q) ≤ 2 * (Real.exp^[M]) (2 * sj q) :=
          mul_le_mul_of_nonneg_left m1 (by norm_num)
      _ ≤ 2 * Real.exp ((Real.exp^[M]) (sj q)) :=
          mul_le_mul_of_nonneg_left hlad (by norm_num)
      _ ≤ Real.exp (Real.exp ((Real.exp^[M]) (sj q))) := hgro
      _ < si q := hbigq
  linarith [chain, hgt]

#print axioms bignessTransferAux

/-- HeightSeparated transfers across per-coordinate asymptotic ratios: the
SameHeight alternative goes through `sameHeightTransfer`, the bigness
alternative through `bignessTransferAux`. -/
theorem heightSeparatedTransfer {m k : ℕ} {F : FlagSignature m k}
    (S T : FlagSequence F)
    (hratio : ∀ i, Tendsto (fun q => T.scale q i / S.scale q i) atTop (𝓝 1))
    (h : HeightSeparated S) : HeightSeparated T := by
  intro i j hij
  rcases h i j hij with hsame | hbig
  · exact Or.inl (sameHeightTransfer S T hratio hsame)
  · refine Or.inr (fun M => ?_)
    exact bignessTransferAux (fun q => S.positive q i) (fun q => S.positive q j)
      (S.diverges j) (hbig (M.succ.succ)) (hratio i) (hratio j)

#print axioms heightSeparatedTransfer

/-- Perturbed fractions keep vanishing ratios: if `b → ∞`, `a/b → 0` and
both perturbations vanish, then `(a+da)/(b+db) → 0`. Transfers saturation
log-ratio limits from original to tracked flags. -/
theorem ratioAddPerturbation_zero {a b da db : ℕ → ℝ}
    (hb : Tendsto b atTop atTop)
    (h : Tendsto (fun q => a q / b q) atTop (𝓝 0))
    (hda : Tendsto da atTop (𝓝 0)) (hdb : Tendsto db atTop (𝓝 0)) :
    Tendsto (fun q => (a q + da q) / (b q + db q)) atTop (𝓝 0) := by
  have hdb_lo : ∀ᶠ q in atTop, (-1 : ℝ) ≤ db q := by
    have h := hdb.eventually (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num))
    exact h.mono fun q hq => le_of_lt hq
  have hdb_hi : ∀ᶠ q in atTop, db q ≤ (1 : ℝ) := by
    have h := hdb.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    exact h.mono fun q hq => le_of_lt hq
  have hda_lo : ∀ᶠ q in atTop, (-1 : ℝ) ≤ da q := by
    have h := hda.eventually (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num))
    exact h.mono fun q hq => le_of_lt hq
  have hda_hi : ∀ᶠ q in atTop, da q ≤ (1 : ℝ) := by
    have h := hda.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    exact h.mono fun q hq => le_of_lt hq
  have hb_big : ∀ᶠ q in atTop, (2 : ℝ) < b q :=
    hb.eventually (eventually_gt_atTop 2)
  have hdbb : Tendsto (fun q => db q / b q) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero hdb_lo hdb_hi hb
  have f3 : Tendsto (fun q => (1 : ℝ) + db q / b q) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hdbb
  have f4 : Tendsto (fun q => ((1 : ℝ) + db q / b q)⁻¹) atTop (𝓝 (1⁻¹)) :=
    (continuousAt_inv₀ one_ne_zero).tendsto.comp f3
  have hbq : ∀ᶠ q in atTop, b q ≠ 0 := by
    exact hb_big.mono fun q hq => ne_of_gt (by linarith)
  have hdenom_pos : ∀ᶠ q in atTop, (0 : ℝ) < b q + db q := by
    filter_upwards [hb_big, hdb_lo] with q hbq hdbq
    linarith
  have hdbq : ∀ᶠ q in atTop, b q + db q ≠ 0 :=
    hdenom_pos.mono fun q hq => ne_of_gt hq
  have heq : (fun q => a q / (b q + db q)) =ᶠ[atTop]
      (fun q => (a q / b q) * ((1 : ℝ) + db q / b q)⁻¹) := by
    filter_upwards [hbq, hdbq] with q h1 h2
    field_simp
  have fa : Tendsto (fun q => a q / (b q + db q)) atTop (𝓝 0) := by
    rw [tendsto_congr' heq]
    simpa using h.mul f4
  have hdenom : Tendsto (fun q => b q + db q) atTop atTop := by
    have hb2 : Tendsto (fun q => b q / 2) atTop atTop :=
      Tendsto.atTop_div_const (show (0 : ℝ) < 2 by norm_num) hb
    have hle : ∀ᶠ q in atTop, b q / 2 ≤ b q + db q := by
      filter_upwards [hb_big, hdb_lo] with q hbq hdbq
      linarith
    exact tendsto_atTop_mono' atTop hle hb2
  have fb : Tendsto (fun q => da q / (b q + db q)) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero hda_lo hda_hi hdenom
  have efin : (fun q => (a q + da q) / (b q + db q)) =
      fun q => (a q / (b q + db q)) + (da q / (b q + db q)) := by
    funext q
    rw [add_div]
  rw [efin]
  simpa using fa.add fb

#print axioms ratioAddPerturbation_zero

/-- Log-differences vanish across asymptotic ratios: if `t/s → 1` (positive),
then `log t - log s → 0`. Supplies the δ → 0 inputs of the saturation
log-ratio transfer. -/
theorem logDiff_of_ratio_one {s t : ℕ → ℝ} (hs : ∀ q, 0 < s q)
    (ht : ∀ q, 0 < t q)
    (h : Tendsto (fun q => t q / s q) atTop (𝓝 1)) :
    Tendsto (fun q => Real.log (t q) - Real.log (s q)) atTop (𝓝 0) := by
  have e : (fun q => Real.log (t q) - Real.log (s q)) =
      fun q => Real.log (t q / s q) := by
    funext q
    rw [Real.log_div (ne_of_gt (ht q)) (ne_of_gt (hs q))]
  rw [e, show (0 : ℝ) = Real.log 1 by simp]
  exact (Real.continuousAt_log one_ne_zero).tendsto.comp h

/-- Tracked log-ratio assembly: original log-ratio → 0 plus vanishing
log-difference perturbations on both coordinates gives tracked log-ratio
→ 0. Closes saturation log-limits modulo the δ inputs (sensitivity). -/
theorem trackedLogRatio {Lj Li dj di : ℕ → ℝ}
    (hdiv : Tendsto Li atTop atTop)
    (h : Tendsto (fun q => Lj q / Li q) atTop (𝓝 0))
    (hdj : Tendsto dj atTop (𝓝 0)) (hdi : Tendsto di atTop (𝓝 0)) :
    Tendsto (fun q => (Lj q + dj q) / (Li q + di q)) atTop (𝓝 0) :=
  ratioAddPerturbation_zero hdiv h hdj hdi

#print axioms logDiff_of_ratio_one
#print axioms trackedLogRatio

/-- Saturation transfers across per-coordinate asymptotic ratios: the
HeightSeparated half goes through `heightSeparatedTransfer`, and each
log-ratio limit goes through the symmetric SameHeight transfer (for the
original limit) plus `trackedLogRatio` with log-difference perturbations. -/
theorem saturatedTransfer {m k : ℕ} {F : FlagSignature m k}
    (S T : FlagSequence F)
    (hratio : ∀ i, Tendsto (fun q => T.scale q i / S.scale q i) atTop (𝓝 1))
    (h : Saturated S) : Saturated T := by
  refine ⟨heightSeparatedTransfer S T hratio h.1, ?_⟩
  intro i j hi hj hsameT
  have hratioInv : ∀ i, Tendsto (fun q => S.scale q i / T.scale q i) atTop (𝓝 1) :=
    fun i => ratioInv (fun q => T.positive q i) (fun q => S.positive q i)
      (hratio i)
  have hsameS : SameHeight S i j := sameHeightTransfer T S hratioInv hsameT
  obtain ⟨hlt, hlim⟩ := h.2 i j hi hj hsameS
  refine ⟨hlt, ?_⟩
  have hdivL : Tendsto (fun q => Real.log (S.scale q i)) atTop atTop :=
    Real.tendsto_log_atTop.comp (S.diverges i)
  have hdj : Tendsto
      (fun q => Real.log (T.scale q j) - Real.log (S.scale q j)) atTop (𝓝 0) :=
    logDiff_of_ratio_one (fun q => S.positive q j) (fun q => T.positive q j)
      (hratio j)
  have hdi : Tendsto
      (fun q => Real.log (T.scale q i) - Real.log (S.scale q i)) atTop (𝓝 0) :=
    logDiff_of_ratio_one (fun q => S.positive q i) (fun q => T.positive q i)
      (hratio i)
  have e : (fun q => Real.log (T.scale q j) / Real.log (T.scale q i)) =
      fun q => ((Real.log (S.scale q j) +
        (Real.log (T.scale q j) - Real.log (S.scale q j))) /
        (Real.log (S.scale q i) +
          (Real.log (T.scale q i) - Real.log (S.scale q i)))) := by
    funext q
    congr 1
    · ring
    · ring
  rw [e]
  exact trackedLogRatio hdivL hlim hdj hdi

#print axioms saturatedTransfer

/-- Value tracking plus divergence gives asymptotic ratios: if `dist`
vanishes while the denominator diverges, then `a/b → 1`. With
`trackingPushthrough` (point tracking + uniform continuity) this turns
scale-value tracking into the ratio→1 inputs of the inheritance chain. -/
theorem ratio_of_tracking_diverges {a b : ℕ → ℝ} (hb : ∀ q, 0 < b q)
    (hdiv : Tendsto b atTop atTop)
    (htrack : Tendsto (fun q => dist (a q) (b q)) atTop (𝓝 0)) :
    Tendsto (fun q => a q / b q) atTop (𝓝 1) := by
  have habs : Tendsto (fun q => |a q - b q|) atTop (𝓝 0) := by
    simpa [Real.dist_eq] using htrack
  have hnum : Tendsto (fun q => a q - b q) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr habs
  have hlo : ∀ᶠ q in atTop, (-1 : ℝ) ≤ a q - b q := by
    have h := hnum.eventually (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num))
    exact h.mono fun q hq => le_of_lt hq
  have hhi : ∀ᶠ q in atTop, a q - b q ≤ (1 : ℝ) := by
    have h := hnum.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    exact h.mono fun q hq => le_of_lt hq
  have hrel : Tendsto (fun q => (a q - b q) / b q) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero hlo hhi hdiv
  have e : (fun q => a q / b q) = fun q => 1 + (a q - b q) / b q := by
    funext q
    have hbq : b q ≠ 0 := ne_of_gt (hb q)
    field_simp
    ring
  rw [e]
  simpa using tendsto_const_nhds.add hrel

#print axioms ratio_of_tracking_diverges

end Hilbert16.ExactZeroCharts
