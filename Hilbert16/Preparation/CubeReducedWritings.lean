import Hilbert16.Preparation.CloseReducedWritings
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.DefinablePolynomialFamilies
import Hilbert16.Preparation.DefinableRationalPowers
import Hilbert16.Preparation.DefinableReciprocal
import Hilbert16.Preparation.DefinableReducedWritings
import Hilbert16.Preparation.DerivativeDefinability
import Hilbert16.Preparation.DistinctCenterRecenterCovers
import Hilbert16.Preparation.SetCellRefinement
import Hilbert16.Preparation.Statements
/-!
# Steps 2 and 3: Box localization and normalization into `CubeReducedWriting`

Given a `CloseReducedWriting D f` on a globally subanalytic set `D`:
- **Step 2 (`CloseReducedWriting.exists_cube_cover`):** Since
  `K = closure (writingMonoArgs W.θ W.c W.q '' D)` is compact and contained in `W.O`,
  cover `K` by finitely many small boxes around centers `w ∈ K` of half-width `h > 0`
  satisfying `{v | ∀ j, |v j - w j| < 2 * h} ⊆ W.O` and `∀ j, w j ≠ 0 → 3 * h ≤ |w j|`.
- **Step 3a (`CubeReducedWriting.of_box_zero_exponents`):** If `w j = 0` for every
  `j` with `W.q j ≠ 0`, normalize `c' j p = h⁻¹ * (W.c j p - w j)` directly into
  a `CubeReducedWriting D f`.
- **Step 3b (`CloseReducedWriting.exists_cube_cover_of_box_nonzero`):** If some `j₀`
  has `W.q j₀ ≠ 0` and `w j₀ ≠ 0`, then `|z_n - W.θ p|` is comparable to a positive
  definable scale `τ(p)`. Covering the compact ratio interval `[a_*, b_*]` by finitely
  many subintervals `[t_k - η, t_k + η]` around `θ_k(p) = W.θ p + W.s * t_k * τ(p)`:
  - On each graph slice `z_n = θ_k(p)`, collapse `W` to center `0` (all exponents `0`)
    and apply Step 3a.
  - On each strict half-strip `0 < s' * (z_n - θ_k(p))` with `|z_n - θ_k(p)| ≤ η * τ(p)`,
    construct a `CubeReducedWriting` directly in one shot with `W.M + 1` monomials.
-/

noncomputable section

namespace Hilbert16.Preparation

open Set

/-! ### Finite intersections of globally subanalytic sets and `CloseReducedWriting` helpers -/

theorem GloballySubanalytic.biInter_finset {n : ℕ} {ι : Type*} (s : Finset ι)
    {A : ι → Set (Space n)} (hA : ∀ i ∈ s, GloballySubanalytic (A i)) :
    GloballySubanalytic (⋂ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [GloballySubanalytic.univ]
  | @insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hA a (Finset.mem_insert_self a s)).inter
      (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi)))

theorem GloballySubanalytic.iInter_of_finite {n : ℕ} {ι : Type*} [Fintype ι]
    {A : ι → Set (Space n)} (hA : ∀ i, GloballySubanalytic (A i)) :
    GloballySubanalytic (⋂ i, A i) := by
  simpa using GloballySubanalytic.biInter_finset Finset.univ (fun i _ => hA i)

/-- On the domain of a `CloseReducedWriting`, `writingDist W.θ z ≤ |z (Fin.last n)|`. -/
theorem CloseReducedWriting.dist_le_abs_last {n : ℕ} {C : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (W : CloseReducedWriting C f) {z : Space (n + 1)} (hz : z ∈ C) :
    writingDist W.θ z ≤ |z (Fin.last n)| := by
  rcases W.hclose with h0 | ⟨ε, _, hε1, hcl⟩
  · have hθ0 : W.θ (Fin.init z) = 0 := by
      apply h0 (Fin.init z)
      refine ⟨z (Fin.last n), ?_⟩
      simpa only [Fin.snoc_init_self] using hz
    simp [writingDist, hθ0]
  · have hlt := hcl z hz
    have hle : ε * |z (Fin.last n)| ≤ 1 * |z (Fin.last n)| :=
      mul_le_mul_of_nonneg_right hε1.le (abs_nonneg _)
    simpa only [writingDist, one_mul] using hlt.le.trans hle

/-- On the domain of a `CloseReducedWriting`, `0 < writingDist W.θ z`. -/
theorem CloseReducedWriting.dist_pos {n : ℕ} {C : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (W : CloseReducedWriting C f) {z : Space (n + 1)} (hz : z ∈ C) :
    0 < writingDist W.θ z := by
  have hsign := W.hsign z hz
  have hne : z (Fin.last n) - W.θ (Fin.init z) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hsign
    exact lt_irrefl 0 hsign
  exact abs_pos.mpr hne

/-- On the domain of a `CloseReducedWriting`, `z (Fin.last n) ≠ 0`. -/
theorem CloseReducedWriting.last_ne_zero {n : ℕ} {C : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (W : CloseReducedWriting C f) {z : Space (n + 1)} (hz : z ∈ C) :
    z (Fin.last n) ≠ 0 := by
  have hpos : 0 < |z (Fin.last n)| :=
    lt_of_lt_of_le (W.dist_pos hz) (W.dist_le_abs_last hz)
  exact abs_pos.mp hpos

/-- On the domain of a `CloseReducedWriting`, `z (Fin.last n) - W.θ (Fin.init z) = W.s * writingDist W.θ z`. -/
theorem CloseReducedWriting.sub_center_eq_s_mul_dist {n : ℕ} {C : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (W : CloseReducedWriting C f) {z : Space (n + 1)} (hz : z ∈ C) :
    z (Fin.last n) - W.θ (Fin.init z) = W.s * writingDist W.θ z := by
  have hsign := W.hsign z hz
  rcases W.hs with hs | hs <;> rw [hs] at hsign ⊢
  · simp only [one_mul] at hsign ⊢
    exact (abs_of_pos hsign).symm
  · simp only [neg_one_mul] at hsign ⊢
    have hneg : z (Fin.last n) - W.θ (Fin.init z) < 0 := neg_pos.mp hsign
    have habs : writingDist W.θ z = -(z (Fin.last n) - W.θ (Fin.init z)) := abs_of_neg hneg
    linarith

/-- Monomial arguments of `W.collapse` agree with those of `W` on `C`. -/
theorem DefinableReducedWriting.collapse_monoArgs {n : ℕ}
    {C : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : DefinableReducedWriting C f) {φ : Space n → ℝ}
    (hφ : GloballySubanalyticOn univ φ)
    (hgraph : ∀ z ∈ C, z (Fin.last n) = φ (Fin.init z))
    {θ' : Space n → ℝ} (hθ' : GloballySubanalyticOn univ θ')
    {z : Space (n + 1)} (hz : z ∈ C) :
    writingMonoArgs (W.collapse hφ hgraph hθ').θ
      (W.collapse hφ hgraph hθ').c (W.collapse hφ hgraph hθ').q z =
    writingMonoArgs W.θ W.c W.q z := by
  funext j
  dsimp [DefinableReducedWriting.collapse, writingMonoArgs]
  rw [Rat.cast_zero, Real.rpow_zero, mul_one]
  have hd : writingDist W.θ z = |φ (Fin.init z) - W.θ (Fin.init z)| := by
    simp only [writingDist, hgraph z hz]
  by_cases hpos : 0 < |φ (Fin.init z) - W.θ (Fin.init z)|
  · rw [hd, posModify_eq_of_pos hpos]
  · have h0 : |φ (Fin.init z) - W.θ (Fin.init z)| = 0 :=
      le_antisymm (not_lt.mp hpos) (abs_nonneg _)
    rcases W.hcenter with hne | ⟨_, hq⟩
    · exfalso
      apply hne z hz
      rw [hgraph z hz]
      exact sub_eq_zero.mp (abs_eq_zero.mp h0)
    · simp [hq j]

/-! ### Step 3a: Box normalization when all nonzero-exponent centers vanish -/

/-- When `∀ j, W.q j ≠ 0 → w j = 0`, a box-localized `CloseReducedWriting`
normalizes directly to a `CubeReducedWriting` on the same domain `D`. -/
def CubeReducedWriting.of_box_zero_exponents {n : ℕ}
    {D : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : CloseReducedWriting D f) (w : Space W.M) (h : ℝ) (hh : 0 < h)
    (hbox_O : {v : Space W.M | ∀ j : Fin W.M, |v j - w j| < 2 * h} ⊆ W.O)
    (hD_box : ∀ z ∈ D, ∀ j : Fin W.M, |writingMonoArgs W.θ W.c W.q z j - w j| ≤ h)
    (hzero : ∀ j : Fin W.M, W.q j ≠ 0 → w j = 0) :
    CubeReducedWriting D f :=
  let c' : Fin W.M → Space n → ℝ := fun j p => h⁻¹ * (W.c j p - w j)
  let O' : Set (Space W.M) := {y : Space W.M | ∀ j : Fin W.M, |y j| < 2}
  let Φ : Space W.M → Space W.M := fun y j => w j + h * y j
  have hΦ_an : ∀ y, AnalyticAt ℝ Φ y := fun y =>
    AnalyticAt.pi fun j => analyticAt_const.add (analyticAt_const.mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin W.M => ℝ) j).analyticAt y))
  have hΦ_maps : ∀ y ∈ O', Φ y ∈ W.O := by
    intro y hy
    apply hbox_O
    intro j
    have hyj : |y j| < 2 := hy j
    have heq : Φ y j - w j = h * y j := by dsimp [Φ]; ring
    rw [heq, abs_mul, abs_of_pos hh]
    nlinarith
  have hargs : ∀ z ∈ D, ∀ j : Fin W.M,
      writingMonoArgs W.θ c' W.q z j = h⁻¹ * (writingMonoArgs W.θ W.c W.q z j - w j) := by
    intro z _ j
    dsimp [writingMonoArgs, c']
    by_cases hq : W.q j = 0
    · simp only [hq, Rat.cast_zero, Real.rpow_zero, mul_one]
    · have hw0 : w j = 0 := hzero j hq
      rw [hw0, sub_zero, sub_zero, mul_assoc]
  { θ := W.θ
    s := W.s
    A := W.A
    r := W.r
    M := W.M
    c := c'
    q := W.q
    V := fun y => W.V (Φ y)
    O := O'
    hθ := W.hθ
    hs := W.hs
    hsign := W.hsign
    hclose := W.hclose
    hA := W.hA
    hc := fun j => (GloballySubanalyticOn.const GloballySubanalytic.univ h⁻¹).mul
      ((W.hc j).sub (GloballySubanalyticOn.const GloballySubanalytic.univ (w j))
        GloballySubanalytic.univ) GloballySubanalytic.univ
    hO := by
      have hO_eq : O' = ⋂ j : Fin W.M, {y : Space W.M | |y j| < 2} := by
        ext y; simp [O']
      rw [hO_eq]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_lt (continuous_abs.comp (continuous_apply j)) continuous_const
    hcube := by
      intro y hy j
      have hyj : |y j| ≤ 1 := hy j
      linarith
    hV := fun y hy => (W.hV (Φ y) (hΦ_maps y hy)).comp (hΦ_an y)
    hVpos := fun y hy => W.hVpos (Φ y) (hΦ_maps y hy)
    hbdd := by
      intro z hz j
      rw [hargs z hz j, abs_mul, abs_inv, abs_of_pos hh]
      rw [inv_mul_le_iff₀ hh, mul_one]
      exact hD_box z hz j
    heq := by
      intro z hz
      rw [W.heq z hz]
      congr 1
      congr 1
      funext j
      dsimp [Φ]
      rw [hargs z hz j, mul_inv_cancel_left₀ hh.ne']
      ring }

/-- On a graph slice `G = {z ∈ D | z_n = φ(p) ∧ 0 < s_z * z_n}` of a box-localized
`CloseReducedWriting`, collapsing `W` to center `0` and applying
`CubeReducedWriting.of_box_zero_exponents` produces a `CubeReducedWriting G f`. -/
def CubeReducedWriting.of_box_graph {n : ℕ}
    {D : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : CloseReducedWriting D f) (w : Space W.M) (h : ℝ) (hh : 0 < h)
    (hbox_O : {v : Space W.M | ∀ j : Fin W.M, |v j - w j| < 2 * h} ⊆ W.O)
    (hD_box : ∀ z ∈ D, ∀ j : Fin W.M, |writingMonoArgs W.θ W.c W.q z j - w j| ≤ h)
    {φ : Space n → ℝ} (hφ : GloballySubanalyticOn univ φ)
    (s_z : ℝ) (hs_z : s_z = 1 ∨ s_z = -1) :
    CubeReducedWriting
      {z ∈ D | z (Fin.last n) = φ (Fin.init z) ∧ 0 < s_z * z (Fin.last n)} f :=
  let G : Set (Space (n + 1)) :=
    {z ∈ D | z (Fin.last n) = φ (Fin.init z) ∧ 0 < s_z * z (Fin.last n)}
  let W_G : DefinableReducedWriting G f :=
    W.toDefinableReducedWriting.restrict (fun _ hz => hz.1)
  let W_coll : DefinableReducedWriting G f :=
    W_G.collapse hφ (fun _ hz => hz.2.1) (GloballySubanalyticOn.const GloballySubanalytic.univ 0)
  let W_close : CloseReducedWriting G f :=
    { toDefinableReducedWriting := W_coll
      s := s_z
      hs := hs_z
      hsign := by
        intro z hz
        have h2 := hz.2.2
        simpa [W_coll, DefinableReducedWriting.collapse] using h2
      hclose := Or.inl (fun _ _ => rfl) }
  CubeReducedWriting.of_box_zero_exponents W_close w h hh hbox_O
    (fun z hz j => by
      have hm := W_G.collapse_monoArgs hφ (fun _ hz => hz.2.1)
        (GloballySubanalyticOn.const GloballySubanalytic.univ 0) hz
      change |writingMonoArgs W_coll.θ W_coll.c W_coll.q z j - w j| ≤ h
      rw [hm]
      exact hD_box z hz.1 j)
    (fun _ hq => (hq rfl).elim)

/-! ### Step 3b: One-shot `CubeReducedWriting` on a strict half-strip -/

/-- On a strict half-strip
`S = {z ∈ D | 0 < s' * (z_n - θ_k(p)) ∧ writingDist θ_k z ≤ η * τ(p)}` around
`θ_k(p) = W.θ p + W.s * (t_k * τ p)`, construct a `CubeReducedWriting S f`
directly in one shot with `W.M + 1` monomials. -/
def CubeReducedWriting.of_box_strip {n : ℕ}
    {D : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : CloseReducedWriting D f) (w : Space W.M) (h : ℝ) (hh : 0 < h)
    (hbox_O : {v : Space W.M | ∀ j : Fin W.M, |v j - w j| < 2 * h} ⊆ W.O)
    (hD_box : ∀ z ∈ D, ∀ j : Fin W.M, |writingMonoArgs W.θ W.c W.q z j - w j| ≤ h)
    {τ : Space n → ℝ} (hτ : GloballySubanalyticOn univ τ) (hτpos : ∀ p, 0 < τ p)
    {a_star : ℝ} (ha_star : 0 < a_star)
    (hdist_low : ∀ z ∈ D, a_star * τ (Fin.init z) ≤ writingDist W.θ z)
    {δ₀ : ℝ} (_hδ₀_pos : 0 < δ₀) (_hδ₀_lt : δ₀ < 1 / 4)
    (hI1 : ∀ t : ℝ, |t| ≤ 2 * δ₀ → ∀ j : Fin W.M,
      (|w j| + 2 * h) * |(1 + t) ^ (-(W.q j : ℝ)) - 1| ≤ h / 4)
    (hI2 : ∀ t : ℝ, |t| ≤ 2 * δ₀ → ∀ j : Fin W.M,
      (|w j| + 2 * h) * |(1 + t) ^ (W.q j : ℝ) - 1| ≤ h / 4)
    {η t_k : ℝ} (hη_pos : 0 < η) (hη_a : η ≤ a_star / 4)
    (ht_k_a : a_star ≤ t_k) (hη_tk : η / t_k ≤ δ₀)
    (s' : ℝ) (hs' : s' = 1 ∨ s' = -1) :
    let θ_k : Space n → ℝ := fun p => W.θ p + W.s * (t_k * τ p)
    CubeReducedWriting
      {z ∈ D | 0 < s' * (z (Fin.last n) - θ_k (Fin.init z)) ∧
        writingDist θ_k z ≤ η * τ (Fin.init z)} f :=
  let θ_k : Space n → ℝ := fun p => W.θ p + W.s * (t_k * τ p)
  let S : Set (Space (n + 1)) :=
    {z ∈ D | 0 < s' * (z (Fin.last n) - θ_k (Fin.init z)) ∧
      writingDist θ_k z ≤ η * τ (Fin.init z)}
  have htk_pos : 0 < t_k := lt_of_lt_of_le ha_star ht_k_a
  have hηtk_pos : 0 < η / t_k := div_pos hη_pos htk_pos
  have htkτ_pos : ∀ p, 0 < t_k * τ p := fun p => mul_pos htk_pos (hτpos p)
  have hητ_pos : ∀ p, 0 < η * τ p := fun p => mul_pos hη_pos (hτpos p)
  have htkτ_def : GloballySubanalyticOn univ (fun p => t_k * τ p) :=
    (GloballySubanalyticOn.const GloballySubanalytic.univ t_k).mul hτ GloballySubanalytic.univ
  have hητ_def : GloballySubanalyticOn univ (fun p => η * τ p) :=
    (GloballySubanalyticOn.const GloballySubanalytic.univ η).mul hτ GloballySubanalytic.univ
  have hθ_k_def : GloballySubanalyticOn univ θ_k :=
    W.hθ.add ((GloballySubanalyticOn.const GloballySubanalytic.univ W.s).mul
      htkτ_def GloballySubanalytic.univ) GloballySubanalytic.univ
  let A' : Space n → ℝ := fun p => W.A p * (t_k * τ p) ^ (W.r : ℝ)
  let c' : Fin (W.M + 1) → Space n → ℝ :=
    Fin.cons (fun p => (W.s * s') * (η * τ p)⁻¹)
      (fun j p => ((5 / 4 : ℝ) * h)⁻¹ * (W.c j p * (t_k * τ p) ^ (W.q j : ℝ) - w j))
  let q' : Fin (W.M + 1) → ℚ := Fin.cons 1 (fun _ => 0)
  let O' : Set (Space (W.M + 1)) :=
    {y : Space (W.M + 1) | |y 0| < 2 ∧ ∀ j : Fin W.M, |y (Fin.succ j)| < 6 / 5}
  let Φ : Space (W.M + 1) → Space W.M := fun y j =>
    (w j + ((5 / 4 : ℝ) * h) * y (Fin.succ j)) * (1 + (η / t_k) * y 0) ^ (W.q j : ℝ)
  let V' : Space (W.M + 1) → ℝ := fun y =>
    (1 + (η / t_k) * y 0) ^ (W.r : ℝ) * W.V (Φ y)
  have h1_pos : ∀ y ∈ O', 0 < 1 + (η / t_k) * y 0 := by
    intro y hy
    have hy0 : |y 0| < 2 := hy.1
    have hlt : |(η / t_k) * y 0| < 1 / 2 := by
      rw [abs_mul, abs_of_pos hηtk_pos]
      nlinarith
    have hlow := (abs_lt.mp hlt).1
    linarith
  have hΦ_maps : ∀ y ∈ O', Φ y ∈ W.O := by
    intro y hy
    apply hbox_O
    intro j
    set t : ℝ := (η / t_k) * y 0
    set u : ℝ := w j + ((5 / 4 : ℝ) * h) * y (Fin.succ j)
    have ht_le : |t| ≤ 2 * δ₀ := by
      have hy0 : |y 0| < 2 := hy.1
      dsimp [t]
      rw [abs_mul, abs_of_pos hηtk_pos]
      nlinarith
    have hu_sub : |u - w j| < (3 / 2) * h := by
      have hyj : |y (Fin.succ j)| < 6 / 5 := hy.2 j
      have heq : u - w j = ((5 / 4 : ℝ) * h) * y (Fin.succ j) := by dsimp [u]; ring
      rw [heq, abs_mul, abs_of_pos (by positivity)]
      nlinarith
    have hu_abs : |u| ≤ |w j| + 2 * h := by
      have htri : |u| ≤ |w j| + |u - w j| := by
        simpa [add_sub_cancel] using abs_add_le (w j) (u - w j)
      linarith
    have hsplit : Φ y j - w j = u * ((1 + t) ^ (W.q j : ℝ) - 1) + (u - w j) := by
      dsimp [Φ, u, t]; ring
    rw [hsplit]
    have htri2 : |u * ((1 + t) ^ (W.q j : ℝ) - 1) + (u - w j)| ≤
        |u| * |(1 + t) ^ (W.q j : ℝ) - 1| + |u - w j| := by
      simpa [abs_mul] using abs_add_le (u * ((1 + t) ^ (W.q j : ℝ) - 1)) (u - w j)
    have hprod : |u| * |(1 + t) ^ (W.q j : ℝ) - 1| ≤ h / 4 := by
      have hmono : |u| * |(1 + t) ^ (W.q j : ℝ) - 1| ≤
          (|w j| + 2 * h) * |(1 + t) ^ (W.q j : ℝ) - 1| :=
        mul_le_mul_of_nonneg_right hu_abs (abs_nonneg _)
      exact hmono.trans (hI2 t ht_le j)
    linarith
  have h1_an : ∀ y ∈ O', AnalyticAt ℝ (fun y : Space (W.M + 1) => 1 + (η / t_k) * y 0) y := by
    intro y _
    exact analyticAt_const.add (analyticAt_const.mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (W.M + 1) => ℝ) 0).analyticAt y))
  have hΦ_an : ∀ y ∈ O', AnalyticAt ℝ Φ y := by
    intro y hy
    refine AnalyticAt.pi fun j => ?_
    have hu_an : AnalyticAt ℝ (fun y : Space (W.M + 1) =>
        w j + ((5 / 4 : ℝ) * h) * y (Fin.succ j)) y :=
      analyticAt_const.add (analyticAt_const.mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (W.M + 1) => ℝ)
          (Fin.succ j)).analyticAt y))
    have hp_an : AnalyticAt ℝ (fun y : Space (W.M + 1) =>
        (1 + (η / t_k) * y 0) ^ (W.q j : ℝ)) y :=
      analyticAt_rpow_const_of_pos (h1_an y hy) (h1_pos y hy) _
    exact hu_an.mul hp_an
  have hdist_rel : ∀ z ∈ S,
      writingDist W.θ z =
        (t_k * τ (Fin.init z)) *
          (1 + (η / t_k) * writingMonoArgs θ_k c' q' z 0) := by
    intro z hz
    have hsubW := W.sub_center_eq_s_mul_dist hz.1
    have hsign' := hz.2.1
    have hsub_k : z (Fin.last n) - θ_k (Fin.init z) = s' * writingDist θ_k z := by
      rcases hs' with hs'1 | hs'1 <;> rw [hs'1] at hsign' ⊢
      · simp only [one_mul] at hsign' ⊢
        exact (abs_of_pos hsign').symm
      · simp only [neg_one_mul] at hsign' ⊢
        have hneg : z (Fin.last n) - θ_k (Fin.init z) < 0 := neg_pos.mp hsign'
        have habs : writingDist θ_k z = -(z (Fin.last n) - θ_k (Fin.init z)) := abs_of_neg hneg
        linarith
    have hdiff : z (Fin.last n) - θ_k (Fin.init z) =
        W.s * (writingDist W.θ z - t_k * τ (Fin.init z)) := by
      dsimp [θ_k]
      linarith [hsubW]
    have hss : W.s * W.s = 1 := by rcases W.hs with h1 | h1 <;> rw [h1] <;> ring
    have hd_sub : writingDist W.θ z - t_k * τ (Fin.init z) =
        (W.s * s') * writingDist θ_k z := by
      calc writingDist W.θ z - t_k * τ (Fin.init z)
          = W.s * (W.s * (writingDist W.θ z - t_k * τ (Fin.init z))) := by
            rw [← mul_assoc, hss, one_mul]
        _ = W.s * (z (Fin.last n) - θ_k (Fin.init z)) := by rw [← hdiff]
        _ = (W.s * s') * writingDist θ_k z := by rw [hsub_k, mul_assoc]
    have hm0 : writingMonoArgs θ_k c' q' z 0 =
        (W.s * s') * (η * τ (Fin.init z))⁻¹ * writingDist θ_k z := by
      simp [writingMonoArgs, c', q']
    rw [hm0]
    have htk_ne : t_k ≠ 0 := htk_pos.ne'
    have hη_ne : η ≠ 0 := hη_pos.ne'
    have hτ_ne : τ (Fin.init z) ≠ 0 := (hτpos (Fin.init z)).ne'
    have hprod_eq : (t_k * τ (Fin.init z)) *
        (1 + (η / t_k) * ((W.s * s') * (η * τ (Fin.init z))⁻¹ * writingDist θ_k z)) =
        t_k * τ (Fin.init z) + (W.s * s') * writingDist θ_k z := by
      field_simp [htk_ne, hη_ne, hτ_ne]
    rw [hprod_eq]
    linarith [hd_sub]
  have hm0_le : ∀ z ∈ S, |writingMonoArgs θ_k c' q' z 0| ≤ 1 := by
    intro z hz
    have hm0 : writingMonoArgs θ_k c' q' z 0 =
        (W.s * s') * ((η * τ (Fin.init z))⁻¹ * writingDist θ_k z) := by
      simp [writingMonoArgs, c', q', mul_assoc]
    have hss_abs : |W.s * s'| = 1 := by
      rcases W.hs with h1 | h1 <;> rcases hs' with h2 | h2 <;> rw [h1, h2] <;> norm_num
    rw [hm0, abs_mul, hss_abs, one_mul, abs_mul, abs_inv,
      abs_of_pos (hητ_pos (Fin.init z)), abs_of_nonneg (writingDist_nonneg θ_k z)]
    rw [inv_mul_le_iff₀ (hητ_pos (Fin.init z)), mul_one]
    exact hz.2.2
  { θ := θ_k
    s := s'
    A := A'
    r := 0
    M := W.M + 1
    c := c'
    q := q'
    V := V'
    O := O'
    hθ := hθ_k_def
    hs := hs'
    hsign := fun _ hz => hz.2.1
    hclose := Or.inr ⟨1 / 2, by norm_num, by norm_num, by
      intro z hz
      have h1 : writingDist θ_k z ≤ η * τ (Fin.init z) := hz.2.2
      have h2 : η * τ (Fin.init z) ≤ (a_star / 4) * τ (Fin.init z) :=
        mul_le_mul_of_nonneg_right hη_a (hτpos (Fin.init z)).le
      have h3 : a_star * τ (Fin.init z) ≤ writingDist W.θ z := hdist_low z hz.1
      have h4 : writingDist W.θ z ≤ |z (Fin.last n)| := W.dist_le_abs_last hz.1
      have h5 : 0 < |z (Fin.last n)| := abs_pos.mpr (W.last_ne_zero hz.1)
      change writingDist θ_k z < (1 / 2 : ℝ) * |z (Fin.last n)|
      linarith⟩
    hA := W.hA.mul (htkτ_def.rpow_rat_of_pos GloballySubanalytic.univ
      (fun p _ => htkτ_pos p) W.r) GloballySubanalytic.univ
    hc := by
      intro m
      refine Fin.cases ?_ (fun j => ?_) m
      · exact (GloballySubanalyticOn.const GloballySubanalytic.univ (W.s * s')).mul
          (hητ_def.inv_of_ne_zero GloballySubanalytic.univ (fun p _ => (hητ_pos p).ne'))
          GloballySubanalytic.univ
      · have h54h : GloballySubanalyticOn (n := n) univ (fun _ => ((5 / 4 : ℝ) * h)⁻¹) :=
          GloballySubanalyticOn.const GloballySubanalytic.univ (((5 / 4 : ℝ) * h)⁻¹)
        have hcj : GloballySubanalyticOn univ
            (fun p => W.c j p * (t_k * τ p) ^ (W.q j : ℝ) - w j) :=
          ((W.hc j).mul (htkτ_def.rpow_rat_of_pos GloballySubanalytic.univ
            (fun p _ => htkτ_pos p) (W.q j)) GloballySubanalytic.univ).sub
            (GloballySubanalyticOn.const GloballySubanalytic.univ (w j))
            GloballySubanalytic.univ
        exact h54h.mul hcj GloballySubanalytic.univ
    hO := by
      have hO_eq : O' = {y : Space (W.M + 1) | |y 0| < 2} ∩
          ⋂ j : Fin W.M, {y : Space (W.M + 1) | |y (Fin.succ j)| < 6 / 5} := by
        ext y; simp [O']
      rw [hO_eq]
      exact (isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
        (isOpen_iInter_of_finite fun j =>
          isOpen_lt (continuous_abs.comp (continuous_apply (Fin.succ j))) continuous_const)
    hcube := by
      intro y hy
      refine ⟨?_, fun j => ?_⟩
      · have hy0 : |y 0| ≤ 1 := hy 0
        linarith
      · have hyj : |y (Fin.succ j)| ≤ 1 := hy (Fin.succ j)
        linarith
    hV := fun y hy =>
      (analyticAt_rpow_const_of_pos (h1_an y hy) (h1_pos y hy) _).mul
        ((W.hV (Φ y) (hΦ_maps y hy)).comp (hΦ_an y hy))
    hVpos := fun y hy =>
      mul_pos (Real.rpow_pos_of_pos (h1_pos y hy) _) (W.hVpos (Φ y) (hΦ_maps y hy))
    hbdd := by
      intro z hz m
      refine Fin.cases ?_ (fun j => ?_) m
      · exact hm0_le z hz
      · set t : ℝ := (η / t_k) * writingMonoArgs θ_k c' q' z 0
        have ht_le : |t| ≤ 2 * δ₀ := by
          have hm0 := hm0_le z hz
          dsimp [t]
          rw [abs_mul, abs_of_pos hηtk_pos]
          nlinarith
        have h1t_pos : 0 < 1 + t := by
          have hlow := (abs_le.mp ht_le).1
          linarith
        have hd_eq : writingDist W.θ z = (t_k * τ (Fin.init z)) * (1 + t) := hdist_rel z hz
        have htkτ_eq : t_k * τ (Fin.init z) = writingDist W.θ z * (1 + t)⁻¹ := by
          rw [hd_eq, mul_inv_cancel_right₀ h1t_pos.ne']
        have hpow_eq : (t_k * τ (Fin.init z)) ^ (W.q j : ℝ) =
            writingDist W.θ z ^ (W.q j : ℝ) * (1 + t) ^ (-(W.q j : ℝ)) := by
          rw [htkτ_eq, Real.mul_rpow (writingDist_nonneg W.θ z) (inv_nonneg.mpr h1t_pos.le),
            Real.inv_rpow h1t_pos.le, Real.rpow_neg h1t_pos.le]
        set v_j : ℝ := writingMonoArgs W.θ W.c W.q z j
        have hv_sub : |v_j - w j| ≤ h := hD_box z hz.1 j
        have hv_abs : |v_j| ≤ |w j| + 2 * h := by
          have htri : |v_j| ≤ |w j| + |v_j - w j| := by
            simpa [add_sub_cancel] using abs_add_le (w j) (v_j - w j)
          linarith
        have hdiff_eq : W.c j (Fin.init z) * (t_k * τ (Fin.init z)) ^ (W.q j : ℝ) - w j =
            v_j * ((1 + t) ^ (-(W.q j : ℝ)) - 1) + (v_j - w j) := by
          rw [hpow_eq]
          dsimp [v_j, writingMonoArgs]
          ring
        have hdiff_le : |W.c j (Fin.init z) * (t_k * τ (Fin.init z)) ^ (W.q j : ℝ) - w j| ≤
            (5 / 4 : ℝ) * h := by
          rw [hdiff_eq]
          have htri2 : |v_j * ((1 + t) ^ (-(W.q j : ℝ)) - 1) + (v_j - w j)| ≤
              |v_j| * |(1 + t) ^ (-(W.q j : ℝ)) - 1| + |v_j - w j| := by
            simpa [abs_mul] using abs_add_le (v_j * ((1 + t) ^ (-(W.q j : ℝ)) - 1)) (v_j - w j)
          have hprod : |v_j| * |(1 + t) ^ (-(W.q j : ℝ)) - 1| ≤ h / 4 := by
            have hmono : |v_j| * |(1 + t) ^ (-(W.q j : ℝ)) - 1| ≤
                (|w j| + 2 * h) * |(1 + t) ^ (-(W.q j : ℝ)) - 1| :=
              mul_le_mul_of_nonneg_right hv_abs (abs_nonneg _)
            exact hmono.trans (hI1 t ht_le j)
          linarith
        have hmsucc : writingMonoArgs θ_k c' q' z (Fin.succ j) =
            ((5 / 4 : ℝ) * h)⁻¹ * (W.c j (Fin.init z) * (t_k * τ (Fin.init z)) ^ (W.q j : ℝ) - w j) := by
          simp [writingMonoArgs, c', q']
        rw [hmsucc, abs_mul, abs_inv, abs_of_pos (by positivity)]
        rw [inv_mul_le_iff₀ (by positivity), mul_one]
        exact hdiff_le
    heq := by
      intro z hz
      set y := writingMonoArgs θ_k c' q' z
      set t : ℝ := (η / t_k) * y 0
      have ht_le : |t| ≤ 2 * δ₀ := by
        have hm0 := hm0_le z hz
        dsimp [t, y]
        rw [abs_mul, abs_of_pos hηtk_pos]
        nlinarith
      have h1t_pos : 0 < 1 + t := by
        have hlow := (abs_le.mp ht_le).1
        linarith
      have hd_eq : writingDist W.θ z = (t_k * τ (Fin.init z)) * (1 + t) := hdist_rel z hz
      have hΦ_eq : Φ y = writingMonoArgs W.θ W.c W.q z := by
        funext j
        have hmsucc : y (Fin.succ j) =
            ((5 / 4 : ℝ) * h)⁻¹ * (W.c j (Fin.init z) * (t_k * τ (Fin.init z)) ^ (W.q j : ℝ) - w j) := by
          simp [y, writingMonoArgs, c', q']
        have h54_ne : ((5 / 4 : ℝ) * h) ≠ 0 := by positivity
        have hu_eq : w j + ((5 / 4 : ℝ) * h) * y (Fin.succ j) =
            W.c j (Fin.init z) * (t_k * τ (Fin.init z)) ^ (W.q j : ℝ) := by
          rw [hmsucc, mul_inv_cancel_left₀ h54_ne]
          ring
        dsimp [Φ, writingMonoArgs]
        rw [hu_eq, mul_assoc, ← Real.mul_rpow (htkτ_pos (Fin.init z)).le h1t_pos.le, ← hd_eq]
      rw [W.heq z hz.1]
      dsimp [A', V']
      rw [Rat.cast_zero, Real.rpow_zero, mul_one, hΦ_eq]
      have hrpow_r : (t_k * τ (Fin.init z)) ^ (W.r : ℝ) * (1 + t) ^ (W.r : ℝ) =
          writingDist W.θ z ^ (W.r : ℝ) := by
        rw [hd_eq, Real.mul_rpow (htkτ_pos (Fin.init z)).le h1t_pos.le]
      calc W.A (Fin.init z) * writingDist W.θ z ^ (W.r : ℝ) * W.V (writingMonoArgs W.θ W.c W.q z)
          = W.A (Fin.init z) * ((t_k * τ (Fin.init z)) ^ (W.r : ℝ) * (1 + t) ^ (W.r : ℝ)) *
              W.V (writingMonoArgs W.θ W.c W.q z) := by rw [hrpow_r]
        _ = W.A (Fin.init z) * (t_k * τ (Fin.init z)) ^ (W.r : ℝ) *
              ((1 + t) ^ (W.r : ℝ) * W.V (writingMonoArgs W.θ W.c W.q z)) := by ring }

/-! ### Step 3b assembly: covering a box-localized piece when some `W.q j₀ ≠ 0` and `w j₀ ≠ 0` -/

theorem exists_pos_forall_le_of_finset {ι : Type*} (s : Finset ι) {P : ι → Prop}
    {f : ι → ℝ} (hf : ∀ i ∈ s, P i → 0 < f i) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ h : ℝ, 0 < h ∧ h ≤ r₀ ∧ ∀ i ∈ s, P i → h ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨r₀, hr₀, le_rfl, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨h, hh0, hhr, hhs⟩ :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    by_cases ha : P a
    · have hfa : 0 < f a := hf a (Finset.mem_insert_self a s) ha
      refine ⟨min h (f a), lt_min hh0 hfa, (min_le_left _ _).trans hhr, ?_⟩
      intro i hi hPi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hhs i his hPi)
    · refine ⟨h, hh0, hhr, ?_⟩
      intro i hi hPi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact (ha hPi).elim
      · exact hhs i his hPi

theorem exists_rpow_sub_one_bound (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) (e : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → C * |(1 + t) ^ e - 1| ≤ ε := by
  let g : ℝ → ℝ := fun t => C * |(1 + t) ^ e - 1|
  have h1 : ContinuousAt (fun t : ℝ => (1 : ℝ) + t) 0 :=
    continuousAt_const.add continuousAt_id
  have h2 : ContinuousAt (fun t : ℝ => (1 + t) ^ e) 0 :=
    h1.rpow continuousAt_const (Or.inl (by norm_num))
  have h3 : ContinuousAt g 0 :=
    continuousAt_const.mul (continuous_abs.continuousAt.comp (h2.sub continuousAt_const))
  have hg0 : g 0 = 0 := by simp [g]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp h3 ε hε
  refine ⟨δ, hδ_pos, fun t ht => ?_⟩
  have hdist : dist t 0 < δ := by simpa [Real.dist_eq] using ht
  have hlt := hδ hdist
  rw [hg0, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC.le (abs_nonneg _))] at hlt
  exact hlt.le

theorem exists_rpow_continuity_delta {M : ℕ} (w : Space M) (h : ℝ) (hh : 0 < h)
    (q : Fin M → ℚ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 4 ∧
      (∀ t : ℝ, |t| ≤ 2 * δ₀ → ∀ j : Fin M,
        (|w j| + 2 * h) * |(1 + t) ^ (-(q j : ℝ)) - 1| ≤ h / 4) ∧
      (∀ t : ℝ, |t| ≤ 2 * δ₀ → ∀ j : Fin M,
        (|w j| + 2 * h) * |(1 + t) ^ (q j : ℝ) - 1| ≤ h / 4) := by
  classical
  have hC : ∀ j : Fin M, 0 < |w j| + 2 * h := fun j => by positivity
  have hε : 0 < h / 4 := by positivity
  choose δ₁ hδ₁_pos hδ₁ using fun j : Fin M =>
    exists_rpow_sub_one_bound (|w j| + 2 * h) (h / 4) (hC j) hε (-(q j : ℝ))
  choose δ₂ hδ₂_pos hδ₂ using fun j : Fin M =>
    exists_rpow_sub_one_bound (|w j| + 2 * h) (h / 4) (hC j) hε (q j : ℝ)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, hδ₀_all⟩ :=
    exists_pos_forall_le_of_finset Finset.univ (P := fun _ : Fin M => True)
      (f := fun j => min (δ₁ j) (δ₂ j) / 3)
      (fun j _ _ => div_pos (lt_min (hδ₁_pos j) (hδ₂_pos j)) (by norm_num))
      (1 / 5) (by norm_num)
  refine ⟨δ₀, hδ₀_pos, by linarith, ?_, ?_⟩
  · intro t ht j
    have hj := hδ₀_all j (Finset.mem_univ j) trivial
    have hmin : min (δ₁ j) (δ₂ j) ≤ δ₁ j := min_le_left _ _
    have hpos1 : 0 < min (δ₁ j) (δ₂ j) := lt_min (hδ₁_pos j) (hδ₂_pos j)
    exact hδ₁ j t (by linarith)
  · intro t ht j
    have hj := hδ₀_all j (Finset.mem_univ j) trivial
    have hmin : min (δ₁ j) (δ₂ j) ≤ δ₂ j := min_le_right _ _
    have hpos1 : 0 < min (δ₁ j) (δ₂ j) := lt_min (hδ₁_pos j) (hδ₂_pos j)
    exact hδ₂ j t (by linarith)

/-- Step 3b: When some `j₀ : Fin W.M` has `W.q j₀ ≠ 0` and `w j₀ ≠ 0`, a
box-localized `CloseReducedWriting` on `D` is covered by finitely many
globally subanalytic pieces admitting `CubeReducedWriting`s. -/
theorem CloseReducedWriting.exists_cube_cover_of_box_nonzero {n : ℕ}
    {D : Set (Space (n + 1))} (hD : GloballySubanalytic D)
    {f : Space (n + 1) → ℝ} (W : CloseReducedWriting D f)
    (w : Space W.M) (h : ℝ) (hh : 0 < h)
    (hbox_O : {v : Space W.M | ∀ j : Fin W.M, |v j - w j| < 2 * h} ⊆ W.O)
    (hsep : ∀ j : Fin W.M, w j ≠ 0 → 3 * h ≤ |w j|)
    (hD_box : ∀ z ∈ D, ∀ j : Fin W.M, |writingMonoArgs W.θ W.c W.q z j - w j| ≤ h)
    (j₀ : Fin W.M) (hq₀ : W.q j₀ ≠ 0) (hw₀ : w j₀ ≠ 0) :
    ∃ (N : ℕ) (C' : Fin N → Set (Space (n + 1))),
      (∀ i, GloballySubanalytic (C' i)) ∧
      D ⊆ ⋃ i, C' i ∧
      ∀ i, Nonempty (CubeReducedWriting (C' i) f) := by
  classical
  let q₀ : ℚ := W.q j₀
  let c_pos : Space n → ℝ := posModify (fun p => |W.c j₀ p|)
  have hc_pos_def : GloballySubanalyticOn univ c_pos :=
    ((W.hc j₀).abs_on GloballySubanalytic.univ).posModify_univ
  have hc_pos_pos : ∀ p, 0 < c_pos p := posModify_pos _
  have hw₀_pos : 0 < |w j₀| := abs_pos.mpr hw₀
  have hτ_base_pos : ∀ p, 0 < |w j₀| * (c_pos p)⁻¹ :=
    fun p => mul_pos hw₀_pos (inv_pos.mpr (hc_pos_pos p))
  have hτ_base_def : GloballySubanalyticOn univ (fun p => |w j₀| * (c_pos p)⁻¹) :=
    (GloballySubanalyticOn.const GloballySubanalytic.univ |w j₀|).mul
      (hc_pos_def.inv_of_ne_zero GloballySubanalytic.univ (fun p _ => (hc_pos_pos p).ne'))
      GloballySubanalytic.univ
  let τ : Space n → ℝ := fun p => (|w j₀| * (c_pos p)⁻¹) ^ ((q₀⁻¹ : ℚ) : ℝ)
  have hτ_def : GloballySubanalyticOn univ τ :=
    hτ_base_def.rpow_rat_of_pos GloballySubanalytic.univ (fun p _ => hτ_base_pos p) q₀⁻¹
  have hτ_pos : ∀ p, 0 < τ p := fun p => Real.rpow_pos_of_pos (hτ_base_pos p) _
  let e₀ : ℝ := ((q₀⁻¹ : ℚ) : ℝ)
  let a_star : ℝ := min ((2 / 3 : ℝ) ^ e₀) ((4 / 3 : ℝ) ^ e₀)
  let b_star : ℝ := max ((2 / 3 : ℝ) ^ e₀) ((4 / 3 : ℝ) ^ e₀)
  have ha_star_pos : 0 < a_star :=
    lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hab_star : a_star ≤ b_star := min_le_max
  have hdist_bounds : ∀ z ∈ D,
      a_star * τ (Fin.init z) ≤ writingDist W.θ z ∧
      writingDist W.θ z ≤ b_star * τ (Fin.init z) := by
    intro z hz
    have hsep₀ : 3 * h ≤ |w j₀| := hsep j₀ hw₀
    have hbox₀ : |writingMonoArgs W.θ W.c W.q z j₀ - w j₀| ≤ h := hD_box z hz j₀
    have habs_hi : |writingMonoArgs W.θ W.c W.q z j₀| - |w j₀| ≤ h :=
      (abs_sub_abs_le_abs_sub (writingMonoArgs W.θ W.c W.q z j₀) (w j₀)).trans hbox₀
    have habs_lo : |w j₀| - |writingMonoArgs W.θ W.c W.q z j₀| ≤ h := by
      have hcomm : |w j₀ - writingMonoArgs W.θ W.c W.q z j₀| ≤ h := by
        rwa [abs_sub_comm]
      exact (abs_sub_abs_le_abs_sub (w j₀) (writingMonoArgs W.θ W.c W.q z j₀)).trans hcomm
    have hmono_low : (2 / 3 : ℝ) * |w j₀| ≤ |writingMonoArgs W.θ W.c W.q z j₀| := by
      linarith
    have hmono_high : |writingMonoArgs W.θ W.c W.q z j₀| ≤ (4 / 3 : ℝ) * |w j₀| := by
      linarith
    have hd_pos : 0 < writingDist W.θ z := W.dist_pos hz
    have hpow_pos : 0 < writingDist W.θ z ^ (q₀ : ℝ) := Real.rpow_pos_of_pos hd_pos _
    have hmono_eq : |writingMonoArgs W.θ W.c W.q z j₀| =
        |W.c j₀ (Fin.init z)| * writingDist W.θ z ^ (q₀ : ℝ) := by
      dsimp [writingMonoArgs, q₀]
      rw [abs_mul, abs_of_pos hpow_pos]
    rw [hmono_eq] at hmono_low hmono_high
    have hc_abs_pos : 0 < |W.c j₀ (Fin.init z)| := by
      by_contra hle
      have h0 : |W.c j₀ (Fin.init z)| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
      rw [h0, zero_mul] at hmono_low
      linarith
    have hc_pos_eq : c_pos (Fin.init z) = |W.c j₀ (Fin.init z)| :=
      posModify_eq_of_pos hc_abs_pos
    have hτ_pow : τ (Fin.init z) ^ (q₀ : ℝ) = |w j₀| * (|W.c j₀ (Fin.init z)|)⁻¹ := by
      dsimp [τ]
      rw [← Real.rpow_mul (hτ_base_pos (Fin.init z)).le, ← Rat.cast_mul,
        inv_mul_cancel₀ hq₀, Rat.cast_one, Real.rpow_one, hc_pos_eq]
    set u : ℝ := writingDist W.θ z / τ (Fin.init z)
    have hu_pos : 0 < u := div_pos hd_pos (hτ_pos (Fin.init z))
    have hu_pow : u ^ (q₀ : ℝ) =
        (|W.c j₀ (Fin.init z)| * writingDist W.θ z ^ (q₀ : ℝ)) / |w j₀| := by
      dsimp [u]
      rw [Real.div_rpow hd_pos.le (hτ_pos (Fin.init z)).le, hτ_pow]
      have hc_ne : |W.c j₀ (Fin.init z)| ≠ 0 := hc_abs_pos.ne'
      have hw_ne : |w j₀| ≠ 0 := hw₀_pos.ne'
      field_simp [hc_ne, hw_ne]
    have hu_pow_low : (2 / 3 : ℝ) ≤ u ^ (q₀ : ℝ) := by
      rw [hu_pow, le_div_iff₀ hw₀_pos]
      exact hmono_low
    have hu_pow_high : u ^ (q₀ : ℝ) ≤ (4 / 3 : ℝ) := by
      rw [hu_pow, div_le_iff₀ hw₀_pos]
      exact hmono_high
    have hu_inv : (u ^ (q₀ : ℝ)) ^ e₀ = u := by
      dsimp [e₀]
      rw [← Real.rpow_mul hu_pos.le, ← Rat.cast_mul, mul_inv_cancel₀ hq₀,
        Rat.cast_one, Real.rpow_one]
    have hu_bounds : a_star ≤ u ∧ u ≤ b_star := by
      rcases le_total 0 e₀ with he₀ | he₀
      · have h1 : (2 / 3 : ℝ) ^ e₀ ≤ u := by
          rw [← hu_inv]
          exact Real.rpow_le_rpow (by norm_num) hu_pow_low he₀
        have h2 : u ≤ (4 / 3 : ℝ) ^ e₀ := by
          rw [← hu_inv]
          exact Real.rpow_le_rpow (Real.rpow_nonneg hu_pos.le _) hu_pow_high he₀
        exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
      · have hne₀ : 0 ≤ -e₀ := neg_nonneg.mpr he₀
        have h1 : (4 / 3 : ℝ) ^ e₀ ≤ u := by
          rw [← hu_inv]
          have hpow1 : 0 < (u ^ (q₀ : ℝ)) ^ e₀ :=
            Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hu_pos _) _
          have hpow2 : 0 < (4 / 3 : ℝ) ^ e₀ := Real.rpow_pos_of_pos (by norm_num) _
          rw [← inv_le_inv₀ hpow1 hpow2, ← Real.rpow_neg (Real.rpow_nonneg hu_pos.le _),
            ← Real.rpow_neg (by norm_num)]
          exact Real.rpow_le_rpow (Real.rpow_nonneg hu_pos.le _) hu_pow_high hne₀
        have h2 : u ≤ (2 / 3 : ℝ) ^ e₀ := by
          rw [← hu_inv]
          have hpow1 : 0 < (2 / 3 : ℝ) ^ e₀ := Real.rpow_pos_of_pos (by norm_num) _
          have hpow2 : 0 < (u ^ (q₀ : ℝ)) ^ e₀ :=
            Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hu_pos _) _
          rw [← inv_le_inv₀ hpow1 hpow2, ← Real.rpow_neg (by norm_num),
            ← Real.rpow_neg (Real.rpow_nonneg hu_pos.le _)]
          exact Real.rpow_le_rpow (by norm_num) hu_pow_low hne₀
        exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩
    refine ⟨?_, ?_⟩
    · exact (le_div_iff₀ (hτ_pos (Fin.init z))).mp hu_bounds.1
    · exact (div_le_iff₀ (hτ_pos (Fin.init z))).mp hu_bounds.2
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt, hI1, hI2⟩ :=
    exists_rpow_continuity_delta w h hh W.q
  let η : ℝ := min (a_star / 4) (a_star * δ₀)
  have hη_pos : 0 < η := lt_min (by positivity) (mul_pos ha_star_pos hδ₀_pos)
  have hη_a : η ≤ a_star / 4 := min_le_left _ _
  have hη_δ : η ≤ a_star * δ₀ := min_le_right _ _
  let K : ℕ := Nat.ceil ((b_star - a_star) / η) + 1
  let tk : Fin K → ℝ := fun k => a_star + (k : ℝ) * η
  let θk : Fin K → Space n → ℝ := fun k p => W.θ p + W.s * (tk k * τ p)
  have htk_a : ∀ k : Fin K, a_star ≤ tk k := by
    intro k
    dsimp [tk]
    have : 0 ≤ (k : ℝ) * η := mul_nonneg (Nat.cast_nonneg k) hη_pos.le
    linarith
  have hη_tk : ∀ k : Fin K, η / tk k ≤ δ₀ := by
    intro k
    have htk_pos : 0 < tk k := lt_of_lt_of_le ha_star_pos (htk_a k)
    rw [div_le_iff₀ htk_pos]
    have h1 : a_star * δ₀ ≤ δ₀ * tk k := by
      have := mul_le_mul_of_nonneg_right (htk_a k) hδ₀_pos.le
      linarith
    exact hη_δ.trans h1
  have hθk_def : ∀ k : Fin K, GloballySubanalyticOn univ (θk k) := by
    intro k
    exact W.hθ.add ((GloballySubanalyticOn.const GloballySubanalytic.univ W.s).mul
      ((GloballySubanalyticOn.const GloballySubanalytic.univ (tk k)).mul hτ_def
        GloballySubanalytic.univ) GloballySubanalytic.univ) GloballySubanalytic.univ
  have hητ_def : GloballySubanalyticOn univ (fun p => η * τ p) :=
    (GloballySubanalyticOn.const GloballySubanalytic.univ η).mul hτ_def GloballySubanalytic.univ
  let piece : Fin K → Fin 4 → Set (Space (n + 1)) := fun k i =>
    match i with
    | ⟨0, _⟩ => {z ∈ D | z (Fin.last n) = θk k (Fin.init z) ∧ 0 < (1 : ℝ) * z (Fin.last n)}
    | ⟨1, _⟩ => {z ∈ D | z (Fin.last n) = θk k (Fin.init z) ∧ 0 < (-1 : ℝ) * z (Fin.last n)}
    | ⟨2, _⟩ => {z ∈ D | 0 < (1 : ℝ) * (z (Fin.last n) - θk k (Fin.init z)) ∧
        writingDist (θk k) z ≤ η * τ (Fin.init z)}
    | ⟨3, _⟩ => {z ∈ D | 0 < (-1 : ℝ) * (z (Fin.last n) - θk k (Fin.init z)) ∧
        writingDist (θk k) z ≤ η * τ (Fin.init z)}
  have hpiece_def : ∀ (k : Fin K) (i : Fin 4), GloballySubanalytic (piece k i) := by
    intro k i
    have hlast : GloballySubanalyticOn D (fun z => z (Fin.last n)) :=
      GloballySubanalyticOn.coordinate hD (Fin.last n)
    have hθ_comp : GloballySubanalyticOn D (fun z : Space (n + 1) => θk k (Fin.init z)) :=
      (hθk_def k).comp_init hD
    have hsub : GloballySubanalyticOn D
        (fun z : Space (n + 1) => z (Fin.last n) - θk k (Fin.init z)) :=
      hlast.sub hθ_comp hD
    have heq_loc : GloballySubanalytic {z ∈ D | z (Fin.last n) = θk k (Fin.init z)} := by
      convert hsub.eq_const 0 using 1
      ext z
      simp [sub_eq_zero]
    have hdist_le : GloballySubanalytic
        {z ∈ D | writingDist (θk k) z ≤ η * τ (Fin.init z)} :=
      GloballySubanalyticOn.le_locus hD (GloballySubanalyticOn.writingDist hD (hθk_def k))
        (hητ_def.comp_init hD)
    fin_cases i
    · have hpos : GloballySubanalytic {z ∈ D | 0 < (1 : ℝ) * z (Fin.last n)} :=
        ((GloballySubanalyticOn.const hD (1 : ℝ)).mul hlast hD).positive
      convert heq_loc.inter hpos using 1
      ext z; simp only [piece, mem_ofPred_eq, mem_inter_iff]; tauto
    · have hneg : GloballySubanalytic {z ∈ D | 0 < (-1 : ℝ) * z (Fin.last n)} :=
        ((GloballySubanalyticOn.const hD (-1 : ℝ)).mul hlast hD).positive
      convert heq_loc.inter hneg using 1
      ext z; simp only [piece, mem_ofPred_eq, mem_inter_iff]; tauto
    · have hpos : GloballySubanalytic
          {z ∈ D | 0 < (1 : ℝ) * (z (Fin.last n) - θk k (Fin.init z))} :=
        ((GloballySubanalyticOn.const hD (1 : ℝ)).mul hsub hD).positive
      convert hpos.inter hdist_le using 1
      ext z; simp only [piece, mem_ofPred_eq, mem_inter_iff]; tauto
    · have hneg : GloballySubanalytic
          {z ∈ D | 0 < (-1 : ℝ) * (z (Fin.last n) - θk k (Fin.init z))} :=
        ((GloballySubanalyticOn.const hD (-1 : ℝ)).mul hsub hD).positive
      convert hneg.inter hdist_le using 1
      ext z; simp only [piece, mem_ofPred_eq, mem_inter_iff]; tauto
  have hpiece_cube : ∀ (k : Fin K) (i : Fin 4), Nonempty (CubeReducedWriting (piece k i) f) := by
    intro k i
    fin_cases i
    · exact ⟨CubeReducedWriting.of_box_graph W w h hh hbox_O hD_box (hθk_def k) 1 (Or.inl rfl)⟩
    · exact ⟨CubeReducedWriting.of_box_graph W w h hh hbox_O hD_box (hθk_def k) (-1) (Or.inr rfl)⟩
    · exact ⟨CubeReducedWriting.of_box_strip W w h hh hbox_O hD_box hτ_def hτ_pos ha_star_pos
        (fun z hz => (hdist_bounds z hz).1) hδ₀_pos hδ₀_lt hI1 hI2 hη_pos hη_a
        (htk_a k) (hη_tk k) 1 (Or.inl rfl)⟩
    · exact ⟨CubeReducedWriting.of_box_strip W w h hh hbox_O hD_box hτ_def hτ_pos ha_star_pos
        (fun z hz => (hdist_bounds z hz).1) hδ₀_pos hδ₀_lt hI1 hI2 hη_pos hη_a
        (htk_a k) (hη_tk k) (-1) (Or.inr rfl)⟩
  let I := Fin K × Fin 4
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨Fintype.card I, fun l => piece (e.symm l).1 (e.symm l).2,
    fun l => hpiece_def (e.symm l).1 (e.symm l).2, ?_,
    fun l => hpiece_cube (e.symm l).1 (e.symm l).2⟩
  intro z hz
  have hbounds := hdist_bounds z hz
  set u : ℝ := writingDist W.θ z / τ (Fin.init z)
  have hu_low : a_star ≤ u := (le_div_iff₀ (hτ_pos (Fin.init z))).mpr hbounds.1
  have hu_high : u ≤ b_star := (div_le_iff₀ (hτ_pos (Fin.init z))).mpr hbounds.2
  have hquot_nonneg : 0 ≤ (u - a_star) / η := div_nonneg (by linarith) hη_pos.le
  let m : ℕ := Nat.floor ((u - a_star) / η)
  have hm_le_quot : (m : ℝ) ≤ (u - a_star) / η := Nat.floor_le hquot_nonneg
  have hquot_lt_succ : (u - a_star) / η < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hquot_le_ceil : (u - a_star) / η ≤ (Nat.ceil ((b_star - a_star) / η) : ℝ) := by
    have h1 : (u - a_star) / η ≤ (b_star - a_star) / η :=
      div_le_div_of_nonneg_right (by linarith) hη_pos.le
    exact h1.trans (Nat.le_ceil _)
  have hm_lt : m < K :=
    Nat.lt_succ_of_le (Nat.floor_le_of_le hquot_le_ceil)
  let k : Fin K := ⟨m, hm_lt⟩
  have htk_le_u : tk k ≤ u := by
    have := (le_div_iff₀ hη_pos).mp hm_le_quot
    dsimp [tk, k]
    linarith
  have hu_le_tk : u ≤ tk k + η := by
    have := (div_lt_iff₀ hη_pos).mp hquot_lt_succ
    dsimp [tk, k]
    linarith
  have hu_abs : |u - tk k| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdist_sub : |writingDist W.θ z - tk k * τ (Fin.init z)| ≤ η * τ (Fin.init z) := by
    have heq : writingDist W.θ z - tk k * τ (Fin.init z) = (u - tk k) * τ (Fin.init z) := by
      dsimp [u]
      have hτ_ne : τ (Fin.init z) ≠ 0 := (hτ_pos (Fin.init z)).ne'
      field_simp [hτ_ne]
    rw [heq, abs_mul, abs_of_pos (hτ_pos (Fin.init z))]
    exact mul_le_mul_of_nonneg_right hu_abs (hτ_pos (Fin.init z)).le
  have hdist_k : writingDist (θk k) z ≤ η * τ (Fin.init z) := by
    have hsubW := W.sub_center_eq_s_mul_dist hz
    have hdiff : z (Fin.last n) - θk k (Fin.init z) =
        W.s * (writingDist W.θ z - tk k * τ (Fin.init z)) := by
      dsimp [θk]
      linarith [hsubW]
    have hs_abs : |W.s| = 1 := by rcases W.hs with h1 | h1 <;> rw [h1] <;> norm_num
    change |z (Fin.last n) - θk k (Fin.init z)| ≤ η * τ (Fin.init z)
    rw [hdiff, abs_mul, hs_abs, one_mul]
    exact hdist_sub
  rw [mem_iUnion]
  rcases lt_trichotomy (z (Fin.last n) - θk k (Fin.init z)) 0 with hlt | heq | hgt
  · refine ⟨e (k, ⟨3, by decide⟩), ?_⟩
    simp only [Equiv.symm_apply_apply, piece]
    exact ⟨hz, by linarith, hdist_k⟩
  · have hzeq : z (Fin.last n) = θk k (Fin.init z) := sub_eq_zero.mp heq
    rcases lt_or_gt_of_ne (W.last_ne_zero hz) with hzn | hzn
    · refine ⟨e (k, ⟨1, by decide⟩), ?_⟩
      simp only [Equiv.symm_apply_apply, piece]
      exact ⟨hz, hzeq, by linarith⟩
    · refine ⟨e (k, ⟨0, by decide⟩), ?_⟩
      simp only [Equiv.symm_apply_apply, piece]
      exact ⟨hz, hzeq, by linarith⟩
  · refine ⟨e (k, ⟨2, by decide⟩), ?_⟩
    simp only [Equiv.symm_apply_apply, piece]
    exact ⟨hz, by linarith, hdist_k⟩

/-- Combined Step 3 (`exists_cube_cover_of_box`): any box-localized `CloseReducedWriting`
on a globally subanalytic set `D` can be covered by finitely many globally subanalytic
pieces admitting `CubeReducedWriting`s. -/
theorem CloseReducedWriting.exists_cube_cover_of_box {n : ℕ}
    {D : Set (Space (n + 1))} (hD : GloballySubanalytic D)
    {f : Space (n + 1) → ℝ} (W : CloseReducedWriting D f)
    (w : Space W.M) (h : ℝ) (hh : 0 < h)
    (hbox_O : {v : Space W.M | ∀ j : Fin W.M, |v j - w j| < 2 * h} ⊆ W.O)
    (hsep : ∀ j : Fin W.M, w j ≠ 0 → 3 * h ≤ |w j|)
    (hD_box : ∀ z ∈ D, ∀ j : Fin W.M, |writingMonoArgs W.θ W.c W.q z j - w j| ≤ h) :
    ∃ (N : ℕ) (C' : Fin N → Set (Space (n + 1))),
      (∀ i, GloballySubanalytic (C' i)) ∧
      D ⊆ ⋃ i, C' i ∧
      ∀ i, Nonempty (CubeReducedWriting (C' i) f) := by
  classical
  by_cases hzero : ∀ j : Fin W.M, W.q j ≠ 0 → w j = 0
  · refine ⟨1, fun _ => D, fun _ => hD, ?_,
      fun _ => ⟨CubeReducedWriting.of_box_zero_exponents W w h hh hbox_O hD_box hzero⟩⟩
    intro z hz
    exact mem_iUnion.mpr ⟨0, hz⟩
  · push Not at hzero
    obtain ⟨j₀, hq₀, hw₀⟩ := hzero
    exact W.exists_cube_cover_of_box_nonzero hD w h hh hbox_O hsep hD_box j₀ hq₀ hw₀

/-! ### Step 2: Compact box localization (`CloseReducedWriting.exists_cube_cover`) -/

/-- Any `CloseReducedWriting D f` on a globally subanalytic set `D` can be covered
by finitely many globally subanalytic pieces admitting `CubeReducedWriting`s. -/
theorem CloseReducedWriting.exists_cube_cover {n : ℕ}
    {D : Set (Space (n + 1))} (hD : GloballySubanalytic D)
    {f : Space (n + 1) → ℝ} (W : CloseReducedWriting D f) :
    ∃ (N : ℕ) (C' : Fin N → Set (Space (n + 1))),
      (∀ i, GloballySubanalytic (C' i)) ∧
      D ⊆ ⋃ i, C' i ∧
      ∀ i, Nonempty (CubeReducedWriting (C' i) f) := by
  classical
  let K : Set (Space W.M) := closure (writingMonoArgs W.θ W.c W.q '' D)
  have hK_compact : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure W.hbdd.closure
  have hex_h : ∀ x : K, ∃ h : ℝ, 0 < h ∧
      {v : Space W.M | ∀ j : Fin W.M, |v j - x.1 j| < 2 * h} ⊆ W.O ∧
      ∀ j : Fin W.M, x.1 j ≠ 0 → 3 * h ≤ |x.1 j| := by
    intro x
    obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.isOpen_iff.mp W.hO x.1 (W.hclosure x.2)
    obtain ⟨h, hh_pos, hh_r₁, hh_sep⟩ :=
      exists_pos_forall_le_of_finset Finset.univ (P := fun j : Fin W.M => x.1 j ≠ 0)
        (f := fun j => |x.1 j| / 3)
        (fun j _ hj => div_pos (abs_pos.mpr hj) (by norm_num))
        (r₁ / 2) (half_pos hr₁_pos)
    refine ⟨h, hh_pos, ?_, ?_⟩
    · intro v hv
      apply hr₁_ball
      rw [Metric.mem_ball, dist_pi_lt_iff hr₁_pos]
      intro j
      have hvj : |v j - x.1 j| < 2 * h := hv j
      rw [Real.dist_eq]
      linarith
    · intro j hj
      have hle := hh_sep j (Finset.mem_univ j) hj
      linarith
  choose hw_rad hrad_pos hrad_O hrad_sep using hex_h
  let U : K → Set (Space W.M) :=
    fun x => {v : Space W.M | ∀ j : Fin W.M, |v j - x.1 j| < hw_rad x}
  have hU_open : ∀ x : K, IsOpen (U x) := by
    intro x
    have hU_eq : U x = ⋂ j : Fin W.M, {v : Space W.M | |v j - x.1 j| < hw_rad x} := by
      ext v; simp [U]
    rw [hU_eq]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_abs.comp ((continuous_apply j).sub continuous_const)) continuous_const
  have hK_sub : K ⊆ ⋃ x : K, U x := by
    intro w hw
    refine mem_iUnion.mpr ⟨⟨w, hw⟩, ?_⟩
    intro j
    simp [hrad_pos ⟨w, hw⟩]
  obtain ⟨t, ht_cov⟩ := hK_compact.elim_finite_subcover U hU_open hK_sub
  let Dw : t → Set (Space (n + 1)) := fun x =>
    {z ∈ D | ∀ j : Fin W.M, |writingMonoArgs W.θ W.c W.q z j - x.1.1 j| ≤ hw_rad x.1}
  have hDw_def : ∀ x : t, GloballySubanalytic (Dw x) := by
    intro x
    have hDw_eq : Dw x = D ∩ ⋂ j : Fin W.M,
        {z ∈ D | |writingMonoArgs W.θ W.c W.q z j - x.1.1 j| ≤ hw_rad x.1} := by
      ext z
      simp only [Dw, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun hz => ⟨hz.1, fun j => ⟨hz.1, hz.2 j⟩⟩,
        fun hz => ⟨hz.1, fun j => (hz.2 j).2⟩⟩
    rw [hDw_eq]
    refine hD.inter (GloballySubanalytic.iInter_of_finite fun j => ?_)
    have hu_def : GloballySubanalyticOn D
        (fun z : Space (n + 1) => |writingMonoArgs W.θ W.c W.q z j - x.1.1 j|) :=
      ((W.monoArgs_definable hD j).sub
        (GloballySubanalyticOn.const hD (x.1.1 j)) hD).abs_on hD
    exact GloballySubanalyticOn.le_locus hD hu_def
      (GloballySubanalyticOn.const hD (hw_rad x.1))
  have hDw_cov : ∀ x : t,
      ∃ (N : ℕ) (C' : Fin N → Set (Space (n + 1))),
        (∀ i, GloballySubanalytic (C' i)) ∧
        Dw x ⊆ ⋃ i, C' i ∧
        ∀ i, Nonempty (CubeReducedWriting (C' i) f) := by
    intro x
    exact (W.restrict (fun _ hz => hz.1)).exists_cube_cover_of_box (hDw_def x)
      x.1.1 (hw_rad x.1) (hrad_pos x.1) (hrad_O x.1) (hrad_sep x.1) (fun _ hz => hz.2)
  choose Nw Cw hCw_def hCw_cov hCw_cube using hDw_cov
  let I := Σ x : t, Fin (Nw x)
  let pieceI : I → Set (Space (n + 1)) := fun s => Cw s.1 s.2
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨Fintype.card I, fun l => pieceI (e.symm l),
    fun l => hCw_def (e.symm l).1 (e.symm l).2, ?_,
    fun l => hCw_cube (e.symm l).1 (e.symm l).2⟩
  intro z hz
  have hmemK : writingMonoArgs W.θ W.c W.q z ∈ K :=
    subset_closure (mem_image_of_mem _ hz)
  obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.mp (ht_cov hmemK)
  have hzDw : z ∈ Dw ⟨x, hxt⟩ := ⟨hz, fun j => (hzx j).le⟩
  obtain ⟨i, hzi⟩ := mem_iUnion.mp (hCw_cov ⟨x, hxt⟩ hzDw)
  refine mem_iUnion.mpr ⟨e ⟨⟨x, hxt⟩, i⟩, ?_⟩
  simpa only [pieceI, Equiv.symm_apply_apply] using hzi

/-! ### Complete chain: `DefinableReducedWriting` to finite `PreparedFamily` cover -/

/-- Any `DefinableReducedWriting C f` on a globally subanalytic set `C` refines to
a finite globally subanalytic cover of the punctured domain `{z ∈ C | z (Fin.last n) ≠ 0}`
by `PreparedFamily`s. -/
theorem DefinableReducedWriting.exists_prepared_cover {n : ℕ}
    {C : Set (Space (n + 1))} (hC : GloballySubanalytic C)
    {f : Space (n + 1) → ℝ} (W : DefinableReducedWriting C f)
    (hsets : CompatibleAnalyticCellDecomposition) :
    ∃ (J : ℕ) (A : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (A k)) ∧
      (∀ z ∈ {z ∈ C | z (Fin.last n) ≠ 0}, ∃ k, z ∈ A k) ∧
      ∀ k, Nonempty (PreparedFamily (A k) (fun (_ : Fin 1) => f)) := by
  classical
  let C_ne : Set (Space (n + 1)) := {z ∈ C | z (Fin.last n) ≠ 0}
  have hlast : GloballySubanalyticOn C (fun z => z (Fin.last n)) :=
    GloballySubanalyticOn.coordinate hC (Fin.last n)
  have hC_ne : GloballySubanalytic C_ne := by
    convert hlast.positive.union (hlast.neg_on hC).positive using 1
    ext z
    simp only [C_ne, mem_ofPred_eq, mem_union, neg_pos]
    exact ⟨fun ⟨hz, hne⟩ => (lt_or_gt_of_ne hne).elim (fun h => Or.inr ⟨hz, h⟩) (fun h => Or.inl ⟨hz, h⟩),
      fun h => h.elim (fun ⟨hz, hp⟩ => ⟨hz, hp.ne'⟩) (fun ⟨hz, hn⟩ => ⟨hz, hn.ne⟩)⟩
  let W_ne : DefinableReducedWriting C_ne f := W.restrict (fun _ hz => hz.1)
  obtain ⟨N₁, C₁, hC₁_def, hC₁_cov, hC₁_close⟩ :=
    W_ne.exists_close_cover hC_ne (fun _ hz => hz.2)
  have hC₁_cube : ∀ i : Fin N₁,
      ∃ (N₂ : ℕ) (C₂ : Fin N₂ → Set (Space (n + 1))),
        (∀ j, GloballySubanalytic (C₂ j)) ∧
        C₁ i ⊆ ⋃ j, C₂ j ∧
        ∀ j, Nonempty (CubeReducedWriting (C₂ j) f) := by
    intro i
    obtain ⟨W₁⟩ := hC₁_close i
    exact W₁.exists_cube_cover (hC₁_def i)
  choose N₂ C₂ hC₂_def hC₂_cov hC₂_cube using hC₁_cube
  have hC₂_prep : ∀ (i : Fin N₁) (j : Fin (N₂ i)),
      ∃ (N₃ : ℕ) (A : Fin N₃ → Set (Space (n + 1))),
        (∀ k, GloballySubanalytic (A k)) ∧
        (∀ z ∈ C₂ i j, ∃ k, z ∈ A k) ∧
        ∀ k, Nonempty (PreparedFamily (A k) (fun (_ : Fin 1) => f)) := by
    intro i j
    obtain ⟨W₂⟩ := hC₂_cube i j
    exact W₂.exists_prepared_cover (hC₂_def i j) hsets
  choose N₃ A₃ hA₃_def hA₃_cov hA₃_prep using hC₂_prep
  let I := Σ (i : Fin N₁) (j : Fin (N₂ i)), Fin (N₃ i j)
  let pieceI : I → Set (Space (n + 1)) := fun s => A₃ s.1 s.2.1 s.2.2
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨Fintype.card I, fun l => pieceI (e.symm l),
    fun l => hA₃_def (e.symm l).1 (e.symm l).2.1 (e.symm l).2.2, ?_,
    fun l => hA₃_prep (e.symm l).1 (e.symm l).2.1 (e.symm l).2.2⟩
  intro z hz
  obtain ⟨i, hzi⟩ := hC₁_cov z hz
  obtain ⟨j, hzj⟩ := mem_iUnion.mp (hC₂_cov i hzi)
  obtain ⟨k, hzk⟩ := hA₃_cov i j z hzj
  refine ⟨e ⟨i, j, k⟩, ?_⟩
  simpa only [pieceI, Equiv.symm_apply_apply] using hzk

end Hilbert16.Preparation
