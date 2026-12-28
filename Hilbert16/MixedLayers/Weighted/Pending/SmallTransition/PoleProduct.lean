import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
/-!
# Products of inverse pole distances with sorted costs

Costs `A j ≥ 0` indexed by `Fin (r + 1)` with `f |i - j| ≤ A i + A j` grow at least like `f/2` times their rank. If
the distances `d j` are at least `τ A j` for the costs above a threshold `Y` and at least `λ (μ + (A j - Y₀)⁺)` below it,
the product of the inverse distances is at most a constant depending on `Y`, `Y₀` times `(2/(τ f))^r / r!`.
-/

noncomputable section

open Classical

namespace Hilbert16.MixedLayers

/- Proof sketch. Rank: `rk j := #{i | A i < A j ∨ (A i = A j ∧ i < j)}`; `rk` is a bijection `Fin (r+1) → Fin (r+1)`
(injective: of two distinct indices one is ranked below the other) and `A i ≤ A j` when `rk i ≤ rk j`.
(1) `f * rk j ≤ 2 * A j`: the `rk j + 1` indices of rank `≤ rk j` are distinct elements of `Fin (r+1)`, so two of them
`i, i'` satisfy `rk j ≤ |i - i'|`; `hpair i i'` and `A i, A i' ≤ A j`.
(2) Let `m := #{j | A j < Y}`; the near indices are exactly the ranks `< m`. If `m ≥ 1`, the near index of rank `m-1`
gives `f (m-1) ≤ 2 A < 2 Y`, so `m - 1 < 2Y/f`.
(3) Far indices (rank `i ≥ m`): `(d j)⁻¹ ≤ (τ A j)⁻¹ ≤ 2/(τ f i)` for `i ≥ 1` by (1); for `m = 0` the rank-0 index has
`(d j)⁻¹ ≤ (τ Y)⁻¹`. Near indices (rank `i < m`): `(d j)⁻¹ ≤ (λ (μ + (f i/2 - Y₀)⁺))⁻¹` by (1) and monotonicity of
`max 0 (· - Y₀)`.
(4) Reindex the product by rank (`Finset.prod_bij` / `Equiv.prod_comp`) to `∏ i in range (r+1)`. For `m = 0` the
result is `(τY)⁻¹ (2/(τf))^r / r!`. For `m ≥ 1`, `∏_{i=m}^{r} 2/(τ f i) = (2/(τf))^(r-m+1) (m-1)!/r!` and the
remaining factor is `(λμ)⁻¹ ∏_{i=1}^{m-1} (τ f i/2) / (λ (μ + (f i/2 - Y₀)⁺))`; each factor is `≤ 2τ/λ` when
`f i/2 ≥ 2 Y₀` (then `f i/2 - Y₀ ≥ f i/4`), and `≤ 2 τ Y₀/(λ μ)` otherwise, which happens for fewer than `4Y₀/f + 1`
values of `i`. With `Λ ≥ 1`, `Λ^k ≤ exp (x log Λ)` for `k ≤ x` (`Real.exp_log`, `Real.log_nonneg`); all other factors
are `≥ 1` or bounded by the first summand. -/

/-! ### Auxiliary: ordering the indices by cost -/

/-- Strict order of indices by the cost `A`, ties broken by the index. -/
private def costLt {n : ℕ} (A : Fin n → ℝ) (i j : Fin n) : Prop :=
  A i < A j ∨ (A i = A j ∧ i < j)

private lemma costLt_trans {n : ℕ} {A : Fin n → ℝ} {i j k : Fin n}
    (hij : costLt A i j) (hjk : costLt A j k) : costLt A i k := by
  rcases hij with h | ⟨h, h'⟩
  · rcases hjk with g | ⟨g, _⟩
    · exact Or.inl (h.trans g)
    · exact Or.inl (h.trans_eq g)
  · rcases hjk with g | ⟨g, g'⟩
    · exact Or.inl (h.trans_lt g)
    · exact Or.inr ⟨h.trans g, h'.trans g'⟩

private lemma costLt_irrefl {n : ℕ} (A : Fin n → ℝ) (i : Fin n) : ¬ costLt A i i := by
  rintro (h | ⟨_, h⟩)
  · exact absurd h (lt_irrefl _)
  · exact absurd h (lt_irrefl _)

private lemma costLt_of_ne {n : ℕ} {A : Fin n → ℝ} {i j : Fin n} (h : i ≠ j) :
    costLt A i j ∨ costLt A j i := by
  rcases lt_trichotomy (A i) (A j) with h' | h' | h'
  · exact Or.inl (Or.inl h')
  · rcases lt_trichotomy i j with h'' | h'' | h''
    · exact Or.inl (Or.inr ⟨h', h''⟩)
    · exact absurd h'' h
    · exact Or.inr (Or.inr ⟨h'.symm, h''⟩)
  · exact Or.inr (Or.inl h')

private lemma le_of_costLt {n : ℕ} {A : Fin n → ℝ} {i j : Fin n} (h : costLt A i j) :
    A i ≤ A j := by
  rcases h with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

/-- The rank of an index: the number of indices strictly below it in the cost order. -/
private def costRank {n : ℕ} (A : Fin n → ℝ) (j : Fin n) : ℕ :=
  (Finset.univ.filter (fun i => costLt A i j)).card

private lemma costRank_lt {n : ℕ} (A : Fin n → ℝ) (j : Fin n) : costRank A j < n := by
  have hsub : Finset.univ.filter (fun i : Fin n => costLt A i j) ⊆ Finset.univ.erase j := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_erase]
    exact ⟨fun hji => costLt_irrefl A j (hji ▸ hi.2), Finset.mem_univ i⟩
  calc costRank A j ≤ (Finset.univ.erase j).card := Finset.card_le_card hsub
    _ = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    _ < n := by
        have h := j.isLt
        omega

private lemma costRank_lt_of_costLt {n : ℕ} {A : Fin n → ℝ} {i j : Fin n}
    (h : costLt A i j) : costRank A i < costRank A j := by
  have hsub : Finset.univ.filter (fun x : Fin n => costLt A x i) ⊆
      Finset.univ.filter (fun x : Fin n => costLt A x j) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ x, costLt_trans hx.2 h⟩
  have hssub : Finset.univ.filter (fun x : Fin n => costLt A x i) ⊂
      Finset.univ.filter (fun x : Fin n => costLt A x j) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub, fun heq => ?_⟩
    have hi : i ∈ Finset.univ.filter (fun x : Fin n => costLt A x j) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ i, h⟩
    rw [← heq] at hi
    rw [Finset.mem_filter] at hi
    exact costLt_irrefl A i hi.2
  exact Finset.card_lt_card hssub

private lemma costRank_injective {n : ℕ} (A : Fin n → ℝ) : Function.Injective (costRank A) := by
  intro i j hij
  by_contra hne
  rcases costLt_of_ne (A := A) hne with h | h
  · have := costRank_lt_of_costLt h
    omega
  · have := costRank_lt_of_costLt h
    omega

private lemma le_of_costRank_le {n : ℕ} {A : Fin n → ℝ} {i j : Fin n}
    (h : costRank A i ≤ costRank A j) : A i ≤ A j := by
  rcases lt_or_eq_of_le h with h' | h'
  · by_contra hle
    have hlt : A j < A i := lt_of_not_ge hle
    have := costRank_lt_of_costLt (A := A) (Or.inl hlt)
    omega
  · exact le_of_eq (congrArg A (costRank_injective A h'))

/-- An enumeration of the indices by increasing rank: the inverse of `costRank`. -/
private lemma exists_rank_equiv {n : ℕ} (A : Fin n → ℝ) :
    ∃ e : Fin n ≃ Fin n, ∀ k : Fin n, costRank A (e k) = k.val := by
  have hlt : ∀ j, costRank A j < n := costRank_lt A
  let ρ : Fin n → Fin n := fun j => ⟨costRank A j, hlt j⟩
  have hρinj : Function.Injective ρ := fun i j h =>
    costRank_injective A (congrArg Fin.val h)
  have hbij : Function.Bijective ρ :=
    (Fintype.bijective_iff_injective_and_card ρ).2 ⟨hρinj, by simp⟩
  let σ : Fin n ≃ Fin n := Equiv.ofBijective ρ hbij
  refine ⟨σ.symm, fun k => ?_⟩
  have h1 : σ (σ.symm k) = k := Equiv.apply_symm_apply σ k
  have h2 : ((σ (σ.symm k) : Fin n) : ℕ) = costRank A (σ.symm k) := rfl
  have h3 : ((σ (σ.symm k) : Fin n) : ℕ) = k.val := congrArg Fin.val h1
  rw [h2] at h3
  exact h3

/-- A finite set of `n + 1` distinct indices spans a range of length at least `n`. -/
private lemma card_le_max_sub_min {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    S.card ≤ (S.max' hS).val - (S.min' hS).val + 1 := by
  have hpS : S.min' hS ∈ S := Finset.min'_mem S hS
  have hqS : S.max' hS ∈ S := Finset.max'_mem S hS
  have hpx : ∀ x ∈ S, (S.min' hS).val ≤ x.val := by
    intro x hx
    exact Finset.min'_le S x hx
  have hxq : ∀ x ∈ S, x.val ≤ (S.max' hS).val := by
    intro x hx
    exact Finset.le_max' S x hx
  have hinj : Set.InjOn (fun x : Fin n => x.val - (S.min' hS).val) ↑S := by
    intro x hx y hy hxy
    have h1 := hpx x hx
    have h2 := hpx y hy
    simp only at hxy
    exact Fin.ext (by omega)
  have hsub : S.image (fun x : Fin n => x.val - (S.min' hS).val) ⊆
      Finset.range ((S.max' hS).val - (S.min' hS).val + 1) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    have h1 := hpx x hx
    have h2 := hxq x hx
    simp only [Finset.mem_range]
    omega
  calc S.card = (S.image (fun x : Fin n => x.val - (S.min' hS).val)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range ((S.max' hS).val - (S.min' hS).val + 1)).card := Finset.card_le_card hsub
    _ = (S.max' hS).val - (S.min' hS).val + 1 := Finset.card_range _

/-- The indices of value at most `k` number `k + 1`. -/
private lemma card_le_fin {n : ℕ} (k : Fin n) :
    (Finset.univ.filter (fun i : Fin n => i.val ≤ k.val)).card = k.val + 1 := by
  rw [← Finset.card_range (k.val + 1)]
  refine Finset.card_bij (fun i (_ : i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ k.val)) => i.val)
    ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_range]
    omega
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro b hb
    simp only [Finset.mem_range] at hb
    refine ⟨⟨b, lt_of_lt_of_le hb (Nat.succ_le_of_lt k.isLt)⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- A finite set of indices with `N` elements contains two elements whose values differ by at least `N - 1`. -/
private lemma exists_pair_card_le {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ p ∈ S, ∃ q ∈ S, p ≤ q ∧ S.card ≤ q.val - p.val + 1 :=
  ⟨S.min' hS, Finset.min'_mem S hS, S.max' hS, Finset.max'_mem S hS,
    Finset.min'_le S (S.max' hS) (Finset.max'_mem S hS), card_le_max_sub_min S hS⟩

/-- The rank bound: the `k`-th smallest cost is at least `f k / 2`. -/
private lemma rank_bound {n : ℕ} {A : Fin n → ℝ} {f : ℝ} (hf : 0 < f)
    (hpair : ∀ i j : Fin n, f * |(i : ℝ) - (j : ℝ)| ≤ A i + A j)
    (e : Fin n ≃ Fin n) (he : ∀ k : Fin n, costRank A (e k) = k.val) :
    ∀ k : Fin n, f * (k : ℝ) ≤ 2 * A (e k) := by
  intro k
  have hmono : ∀ i j : Fin n, i.val ≤ j.val → A (e i) ≤ A (e j) := by
    intro i j hij
    exact le_of_costRank_le (by rw [he, he]; exact hij)
  set S : Finset (Fin n) := (Finset.univ.filter (fun i : Fin n => i.val ≤ k.val)).image e with hS
  have hScard : S.card = k.val + 1 := by
    rw [hS, Finset.card_image_of_injective _ e.injective, card_le_fin k]
  have hSne : S.Nonempty := by
    rw [hS]
    exact ⟨e k, Finset.mem_image.2 ⟨k, by simp, rfl⟩⟩
  have hSA : ∀ x ∈ S, A x ≤ A (e k) := by
    intro x hx
    rw [hS, Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hmono i k hi
  obtain ⟨p, hpS, q, hqS, hpq, hcard⟩ := exists_pair_card_le S hSne
  have hk : k.val ≤ q.val - p.val := by
    rw [hScard] at hcard
    omega
  have hpq' : p.val ≤ q.val := hpq
  have hpA : A p ≤ A (e k) := hSA p hpS
  have hqA : A q ≤ A (e k) := hSA q hqS
  have habs : |(p : ℝ) - (q : ℝ)| = ((q.val - p.val : ℕ) : ℝ) := by
    have hcast : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq'
    rw [abs_sub_comm, abs_of_nonneg (by linarith : (0:ℝ) ≤ (q:ℝ) - (p:ℝ)), Nat.cast_sub hpq']
  calc f * (k : ℝ) ≤ f * ((q.val - p.val : ℕ) : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hf)
        exact_mod_cast hk
    _ = f * |(p : ℝ) - (q : ℝ)| := by rw [habs]
    _ ≤ A p + A q := hpair p q
    _ ≤ 2 * A (e k) := by linarith

/-- The indices with cost below `Y` are exactly the initial segment of the rank order. -/
private lemma near_iff {n : ℕ} {A : Fin n → ℝ} {Y : ℝ} (e : Fin n ≃ Fin n)
    (he : ∀ k : Fin n, costRank A (e k) = k.val)
    (hmono : ∀ i j : Fin n, i.val ≤ j.val → A (e i) ≤ A (e j)) :
    ∀ k : Fin n, A (e k) < Y ↔
      k.val < (Finset.univ.filter (fun j : Fin n => A j < Y)).card := by
  intro k
  set T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val ≤ k.val) with hT
  set S : Finset (Fin n) := T.image e with hS
  have hTcard : T.card = k.val + 1 := by rw [hT]; exact card_le_fin k
  have hScard : S.card = k.val + 1 := by
    rw [hS, Finset.card_image_of_injective _ e.injective, hTcard]
  have hkS : e k ∈ S := by
    rw [hS]
    exact Finset.mem_image.2 ⟨k, by rw [hT]; simp, rfl⟩
  have hmem : ∀ i : Fin n, i ∈ T ↔ i.val ≤ k.val := by
    intro i
    rw [hT]
    simp
  constructor
  · intro hkY
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin n => A j < Y) := by
      intro x hx
      rw [hS, Finset.mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact Finset.mem_filter.2
        ⟨Finset.mem_univ _, lt_of_le_of_lt (hmono i k ((hmem i).1 hi)) hkY⟩
    have := Finset.card_le_card hsub
    rw [hScard] at this
    omega
  · intro hkm
    by_contra hnot
    have hYA : Y ≤ A (e k) := le_of_not_gt hnot
    have hsub : Finset.univ.filter (fun j : Fin n => A j < Y) ⊆ S.erase (e k) := by
      intro j hj
      have hjY : A j < Y := (Finset.mem_filter.1 hj).2
      have hje : e (e.symm j) = j := Equiv.apply_symm_apply e j
      have hlt : (e.symm j).val ≤ k.val := by
        by_contra hge
        have hle : A (e k) ≤ A (e (e.symm j)) := hmono k (e.symm j) (by omega)
        rw [hje] at hle
        linarith
      have hne : j ≠ e k := by
        intro hEq
        rw [hEq] at hjY
        linarith
      exact Finset.mem_erase.2 ⟨hne, Finset.mem_image.2 ⟨e.symm j, (hmem _).2 hlt, hje⟩⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hkS, hScard] at this
    omega

/-- The number of indices with cost below `Y` exceeds `1 + 2Y/f` never. -/
private lemma near_count_bound {n : ℕ} {A : Fin n → ℝ} {Y f : ℝ} (hf : 0 < f) (hY : 0 < Y)
    (e : Fin n ≃ Fin n) (he : ∀ k : Fin n, costRank A (e k) = k.val)
    (hrank : ∀ k : Fin n, f * (k : ℝ) ≤ 2 * A (e k))
    (hnear : ∀ k : Fin n, A (e k) < Y ↔
      k.val < (Finset.univ.filter (fun j : Fin n => A j < Y)).card) :
    (((Finset.univ.filter (fun j : Fin n => A j < Y)).card - 1 : ℕ) : ℝ) ≤ 2 * Y / f := by
  set m : ℕ := (Finset.univ.filter (fun j : Fin n => A j < Y)).card with hm
  have hmle : m ≤ n := by
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j : Fin n => A j < Y)
    rw [← hm] at h
    simpa using h
  have hmain : ((m - 1 : ℕ) : ℝ) ≤ 2 * Y / f := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0]
      simp only [Nat.zero_sub, Nat.cast_zero]
      have h2 : 0 < 2 * Y / f := by positivity
      linarith
    · have hmn : m - 1 < n := by omega
      have hk : A (e ⟨m - 1, hmn⟩) < Y := by
        rw [hnear]
        simp only
        omega
      have hr := hrank ⟨m - 1, hmn⟩
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]
        norm_num
      rw [hcast] at hr
      have hlt : (m : ℝ) - 1 < 2 * Y / f := by
        rw [lt_div_iff₀ hf]
        linarith
      linarith [hcast]
  rw [hm] at hmain
  exact hmain

/-- The per-index near-cost factor `t (τ f/2) / (λ (μ + (f t/2 - Y₀)⁺))`. -/
private def qFac (f τ lam μ Y₀ t : ℝ) : ℝ :=
  t * (τ * f / 2) * (lam * (μ + max 0 (f * t / 2 - Y₀)))⁻¹

private lemma qFac_mul_div (f τ lam μ Y₀ t : ℝ) (hf : f ≠ 0) (hτ : τ ≠ 0)
    (hl : lam * (μ + max 0 (f * t / 2 - Y₀)) ≠ 0) (ht : t ≠ 0) :
    qFac f τ lam μ Y₀ t * ((2 / (τ * f)) / t)
      = (lam * (μ + max 0 (f * t / 2 - Y₀)))⁻¹ := by
  unfold qFac
  field_simp

private lemma inv_tau_mul (τ f t : ℝ) (hτ : τ ≠ 0) (hf : f ≠ 0) (ht : t ≠ 0) :
    (τ * (f * t / 2))⁻¹ = 2 / (τ * f * t) := by
  field_simp

private lemma two_div_tau_f (τ f t : ℝ) (hτ : τ ≠ 0) (hf : f ≠ 0) (ht : t ≠ 0) :
    (2 / (τ * f)) / t = 2 / (τ * f * t) := by
  field_simp

private lemma card_filter_range_le (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    ((Finset.range N).filter p).card ≤ N := by
  calc ((Finset.range N).filter p).card ≤ (Finset.range N).card := Finset.card_filter_le _ _
    _ = N := Finset.card_range _

private lemma qFac_const (f τ lam : ℝ) (hf : f ≠ 0) (hlam : lam ≠ 0) (t : ℝ) (ht : t ≠ 0) :
    t * (τ * f / 2) * (lam * (f * t / 4))⁻¹ = 2 * τ / lam := by
  field_simp
  ring

private lemma four_le_const (f τ lam μ Y₀ : ℝ) (hf : f ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) :
    (4 * Y₀ / f) * (τ * f / 2) * (lam * μ)⁻¹ = 2 * τ * Y₀ / (lam * μ) := by
  field_simp
  ring

private lemma qFac_le_good (f τ lam μ Y₀ t : ℝ) (hf : 0 < f) (hτ : 0 < τ) (hlam : 0 < lam)
    (hμ : 0 < μ) (ht : 0 < t) (hcase : 2 * Y₀ ≤ f * t / 2) :
    qFac f τ lam μ Y₀ t ≤ max 1 (2 * τ / lam) := by
  have hden : lam * (f * t / 4) ≤ lam * (μ + max 0 (f * t / 2 - Y₀)) := by
    have hmx : f * t / 2 - Y₀ ≤ max 0 (f * t / 2 - Y₀) := le_max_right _ _
    nlinarith [hlam]
  have hdenpos : 0 < lam * (f * t / 4) := by
    have h1 : 0 < f * t := mul_pos hf ht
    have h2 : 0 < f * t / 4 := by linarith
    exact mul_pos hlam h2
  have hposB : 0 < lam * (μ + max 0 (f * t / 2 - Y₀)) := by
    have h3 : 0 ≤ max 0 (f * t / 2 - Y₀) := le_max_left _ _
    nlinarith [hlam, hμ]
  have hinv : (lam * (μ + max 0 (f * t / 2 - Y₀)))⁻¹ ≤ (lam * (f * t / 4))⁻¹ :=
    (inv_le_inv₀ hposB hdenpos).2 hden
  have h1 : qFac f τ lam μ Y₀ t ≤ t * (τ * f / 2) * (lam * (f * t / 4))⁻¹ := by
    rw [qFac]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have h2 : t * (τ * f / 2) * (lam * (f * t / 4))⁻¹ = 2 * τ / lam :=
    qFac_const f τ lam (ne_of_gt hf) (ne_of_gt hlam) t (ne_of_gt ht)
  have h3 : 2 * τ / lam ≤ max 1 (2 * τ / lam) := le_max_right _ _
  linarith [h1, h2, h3]

private lemma qFac_le_bad (f τ lam μ Y₀ t : ℝ) (hf : 0 < f) (hτ : 0 < τ) (hlam : 0 < lam)
    (hμ : 0 < μ) (ht : 0 < t) (hcase : f * t / 2 < 2 * Y₀) :
    qFac f τ lam μ Y₀ t ≤ max 1 (2 * τ * Y₀ / (lam * μ)) := by
  have ht4 : t ≤ 4 * Y₀ / f := by
    rw [le_div_iff₀ hf]
    linarith
  have hden : lam * μ ≤ lam * (μ + max 0 (f * t / 2 - Y₀)) := by
    have h3 : 0 ≤ max 0 (f * t / 2 - Y₀) := le_max_left _ _
    nlinarith [hlam]
  have hposB : 0 < lam * (μ + max 0 (f * t / 2 - Y₀)) := by
    have h3 : 0 ≤ max 0 (f * t / 2 - Y₀) := le_max_left _ _
    nlinarith [hlam, hμ]
  have hinv : (lam * (μ + max 0 (f * t / 2 - Y₀)))⁻¹ ≤ (lam * μ)⁻¹ :=
    (inv_le_inv₀ hposB (mul_pos hlam hμ)).2 hden
  have h1 : qFac f τ lam μ Y₀ t ≤ t * (τ * f / 2) * (lam * μ)⁻¹ := by
    rw [qFac]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have hX : t * (τ * f / 2) ≤ (4 * Y₀ / f) * (τ * f / 2) :=
    mul_le_mul_of_nonneg_right ht4 (by positivity)
  have h2 : t * (τ * f / 2) * (lam * μ)⁻¹ ≤ (4 * Y₀ / f) * (τ * f / 2) * (lam * μ)⁻¹ :=
    mul_le_mul_of_nonneg_right hX (by positivity)
  have h3 : (4 * Y₀ / f) * (τ * f / 2) * (lam * μ)⁻¹ = 2 * τ * Y₀ / (lam * μ) :=
    four_le_const f τ lam μ Y₀ (ne_of_gt hf) (ne_of_gt hlam) (ne_of_gt hμ)
  have h4 : 2 * τ * Y₀ / (lam * μ) ≤ max 1 (2 * τ * Y₀ / (lam * μ)) := le_max_right _ _
  linarith [h1, h2, h3, h4]

set_option maxHeartbeats 1000000 in
/-- Products of inverse pole distances with costs separated by their sorted position: near costs (below `Y`) cost
`(λ (μ + (A - Y₀)⁺))⁻¹` each, far costs `(τ A)⁻¹`, and together the product is the factorial bound
`(2/(τ f))^r / r!` times a constant exponential in `Y` and `Y₀`. -/
theorem prod_inv_le_of_sorted_costs (r : ℕ) (A d : Fin (r + 1) → ℝ) {f τ lam μ Y Y₀ : ℝ}
    (hf : 0 < f) (hτ : 0 < τ) (hlam : 0 < lam) (hμ : 0 < μ) (hY : 0 < Y) (hY₀ : 0 ≤ Y₀)
    (hA : ∀ j, 0 ≤ A j) (hpair : ∀ i j : Fin (r + 1), f * |(i : ℝ) - (j : ℝ)| ≤ A i + A j)
    (hfar : ∀ j, Y ≤ A j → τ * A j ≤ d j)
    (hnear : ∀ j, A j < Y → lam * (μ + max 0 (A j - Y₀)) ≤ d j) :
    ∏ j, (d j)⁻¹ ≤ (1 / (τ * Y) + 1 / (lam * μ)) *
      Real.exp ((2 * Y / f + 1) * Real.log (max 1 (2 * τ / lam)) +
        (4 * Y₀ / f + 1) * Real.log (max 1 (2 * τ * Y₀ / (lam * μ)))) *
      ((2 / (τ * f)) ^ r / (r.factorial : ℝ)) := by
  classical
  -- Every distance is positive.
  have hdpos : ∀ j : Fin (r + 1), 0 < d j := by
    intro j
    rcases le_or_gt Y (A j) with h | h
    · have h1 : τ * A j ≤ d j := hfar j h
      have h2 : 0 < τ * A j := mul_pos hτ (lt_of_lt_of_le hY h)
      linarith
    · have h1 : lam * (μ + max 0 (A j - Y₀)) ≤ d j := hnear j h
      have h3 : 0 ≤ max 0 (A j - Y₀) := le_max_left _ _
      have h2 : 0 < lam * (μ + max 0 (A j - Y₀)) := by nlinarith [hlam, hμ]
      linarith
  -- Enumerate the indices by increasing rank.
  obtain ⟨e, he⟩ := exists_rank_equiv A
  have hmono : ∀ i j : Fin (r + 1), i.val ≤ j.val → A (e i) ≤ A (e j) := by
    intro i j hij
    exact le_of_costRank_le (by rw [he, he]; exact hij)
  have hrank : ∀ k : Fin (r + 1), f * (k : ℝ) ≤ 2 * A (e k) := rank_bound hf hpair e he
  have hnearK : ∀ k : Fin (r + 1), A (e k) < Y ↔
      k.val < (Finset.univ.filter (fun j : Fin (r + 1) => A j < Y)).card := near_iff e he hmono
  set m : ℕ := (Finset.univ.filter (fun j : Fin (r + 1) => A j < Y)).card with hm
  have hmo : ∀ k : Fin (r + 1), A (e k) < Y ↔ k.val < m := by
    intro k
    rw [hnearK k, hm]
  have hmle : m ≤ r + 1 := by
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin (r + 1)))
      (fun j : Fin (r + 1) => A j < Y)
    rw [← hm] at h
    simpa using h
  have hmbound : ((m - 1 : ℕ) : ℝ) ≤ 2 * Y / f := by
    rw [hm]
    exact near_count_bound hf hY e he hrank hnearK
  -- Abbreviations for the constant.
  set x : ℝ := 2 / (τ * f) with hx
  set D : ℝ := 1 / (τ * Y) + 1 / (lam * μ) with hD
  set L1 : ℝ := max 1 (2 * τ / lam) with hL1
  set L2 : ℝ := max 1 (2 * τ * Y₀ / (lam * μ)) with hL2
  set Cst : ℝ := (2 * Y / f + 1) * Real.log L1 + (4 * Y₀ / f + 1) * Real.log L2 with hCst
  have hxpos : 0 < x := by rw [hx]; positivity
  have hDpos : 0 < D := by rw [hD]; positivity
  have hL1ge : 1 ≤ L1 := by rw [hL1]; exact le_max_left _ _
  have hL2ge : 1 ≤ L2 := by rw [hL2]; exact le_max_left _ _
  have hL1pos : 0 < L1 := lt_of_lt_of_le one_pos hL1ge
  have hL2pos : 0 < L2 := lt_of_lt_of_le one_pos hL2ge
  have hL1le : 2 * τ / lam ≤ L1 := by rw [hL1]; exact le_max_right _ _
  have hL2le : 2 * τ * Y₀ / (lam * μ) ≤ L2 := by rw [hL2]; exact le_max_right _ _
  have hlog1 : 0 ≤ Real.log L1 := Real.log_nonneg hL1ge
  have hlog2 : 0 ≤ Real.log L2 := Real.log_nonneg hL2ge
  -- The rank-zero factor.
  have hfac0 : (d (e 0))⁻¹ ≤ D := by
    have hd : 0 < d (e 0) := hdpos _
    rcases le_or_gt Y (A (e 0)) with h0 | h0
    · have hdge : τ * A (e 0) ≤ d (e 0) := hfar _ h0
      have hpos : 0 < τ * A (e 0) := mul_pos hτ (lt_of_lt_of_le hY h0)
      have hinv : (d (e 0))⁻¹ ≤ (τ * A (e 0))⁻¹ := (inv_le_inv₀ hd hpos).2 hdge
      have hle : (τ * A (e 0))⁻¹ ≤ (τ * Y)⁻¹ := by
        have h1 : τ * Y ≤ τ * A (e 0) := by nlinarith [hτ]
        exact (inv_le_inv₀ hpos (mul_pos hτ hY)).2 h1
      have hDge : (τ * Y)⁻¹ ≤ D := by
        rw [hD, one_div, one_div]
        exact le_add_of_nonneg_right (inv_nonneg.2 (by positivity))
      linarith
    · have hdge : lam * (μ + max 0 (A (e 0) - Y₀)) ≤ d (e 0) := hnear _ h0
      have h3 : 0 ≤ max 0 (A (e 0) - Y₀) := le_max_left _ _
      have hpos : 0 < lam * (μ + max 0 (A (e 0) - Y₀)) := by nlinarith [hlam, hμ]
      have hinv : (d (e 0))⁻¹ ≤ (lam * (μ + max 0 (A (e 0) - Y₀)))⁻¹ :=
        (inv_le_inv₀ hd hpos).2 hdge
      have hle : (lam * (μ + max 0 (A (e 0) - Y₀)))⁻¹ ≤ (lam * μ)⁻¹ := by
        have h1 : lam * μ ≤ lam * (μ + max 0 (A (e 0) - Y₀)) := by nlinarith [hlam]
        exact (inv_le_inv₀ hpos (mul_pos hlam hμ)).2 h1
      have hDge : (lam * μ)⁻¹ ≤ D := by
        rw [hD, one_div, one_div]
        exact le_add_of_nonneg_left (inv_nonneg.2 (by positivity))
      linarith
  -- Every factor of rank at least one.
  have hfac : ∀ k : Fin (r + 1), 1 ≤ k.val →
      (d (e k))⁻¹ ≤ (if k.val < m then qFac f τ lam μ Y₀ (k : ℝ) else 1) * (x / (k : ℝ)) := by
    intro k hk1
    have hkpos : (0:ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkpos
    have hd : 0 < d (e k) := hdpos _
    by_cases hkm : k.val < m
    · rw [if_pos hkm]
      have hAeY : A (e k) < Y := (hmo k).2 hkm
      have hdge : lam * (μ + max 0 (A (e k) - Y₀)) ≤ d (e k) := hnear _ hAeY
      have hposA : 0 < lam * (μ + max 0 (A (e k) - Y₀)) := by
        have h3 : 0 ≤ max 0 (A (e k) - Y₀) := le_max_left _ _
        nlinarith [hlam, hμ]
      have hinv : (d (e k))⁻¹ ≤ (lam * (μ + max 0 (A (e k) - Y₀)))⁻¹ :=
        (inv_le_inv₀ hd hposA).2 hdge
      have hfr := hrank k
      have hmaxle : max 0 (f * (k:ℝ) / 2 - Y₀) ≤ max 0 (A (e k) - Y₀) := by
        apply max_le_max (le_refl 0)
        linarith
      have hposB : 0 < lam * (μ + max 0 (f * (k:ℝ) / 2 - Y₀)) := by
        have h3 : 0 ≤ max 0 (f * (k:ℝ) / 2 - Y₀) := le_max_left _ _
        nlinarith [hlam, hμ]
      have hstep : (lam * (μ + max 0 (A (e k) - Y₀)))⁻¹
          ≤ (lam * (μ + max 0 (f * (k:ℝ) / 2 - Y₀)))⁻¹ := by
        refine (inv_le_inv₀ hposA hposB).2 ?_
        exact mul_le_mul_of_nonneg_left (add_le_add_right hmaxle μ) (le_of_lt hlam)
      have hE : (lam * (μ + max 0 (f * (k:ℝ) / 2 - Y₀)))⁻¹
          = qFac f τ lam μ Y₀ (k : ℝ) * (x / (k : ℝ)) := by
        have hne : lam * (μ + max 0 (f * (k:ℝ) / 2 - Y₀)) ≠ 0 := ne_of_gt hposB
        rw [hx]
        exact (qFac_mul_div f τ lam μ Y₀ (k:ℝ) (ne_of_gt hf) (ne_of_gt hτ) hne hk0).symm
      calc (d (e k))⁻¹ ≤ (lam * (μ + max 0 (A (e k) - Y₀)))⁻¹ := hinv
        _ ≤ (lam * (μ + max 0 (f * (k:ℝ) / 2 - Y₀)))⁻¹ := hstep
        _ = qFac f τ lam μ Y₀ (k : ℝ) * (x / (k : ℝ)) := hE
    · rw [if_neg hkm, one_mul]
      have hYA : Y ≤ A (e k) := by
        rcases lt_or_ge (A (e k)) Y with h | h
        · exact absurd ((hmo k).1 h) (by omega)
        · exact h
      have hdge : τ * A (e k) ≤ d (e k) := hfar _ hYA
      have hposA : 0 < τ * A (e k) := mul_pos hτ (lt_of_lt_of_le hY hYA)
      have hinv : (d (e k))⁻¹ ≤ (τ * A (e k))⁻¹ := (inv_le_inv₀ hd hposA).2 hdge
      have hfr := hrank k
      have h1 : τ * (f * (k:ℝ) / 2) ≤ τ * A (e k) := by
        have h := mul_le_mul_of_nonneg_left hfr (le_of_lt hτ)
        linarith
      have h2 : 0 < τ * (f * (k:ℝ) / 2) := by positivity
      have h3 : (τ * A (e k))⁻¹ ≤ (τ * (f * (k:ℝ) / 2))⁻¹ := (inv_le_inv₀ hposA h2).2 h1
      have h4 : (τ * (f * (k:ℝ) / 2))⁻¹ = 2 / (τ * f * (k:ℝ)) :=
        inv_tau_mul τ f (k:ℝ) (ne_of_gt hτ) (ne_of_gt hf) hk0
      have hxdiv : x / (k : ℝ) = 2 / (τ * f * (k:ℝ)) := by
        rw [hx]
        exact two_div_tau_f τ f (k:ℝ) (ne_of_gt hτ) (ne_of_gt hf) hk0
      calc (d (e k))⁻¹ ≤ (τ * A (e k))⁻¹ := hinv
        _ ≤ (τ * (f * (k:ℝ) / 2))⁻¹ := h3
        _ = 2 / (τ * f * (k:ℝ)) := h4
        _ = x / (k : ℝ) := hxdiv.symm
  -- Nonnegativity of the per-index factors.
  have hq_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ qFac f τ lam μ Y₀ t := by
    intro t ht
    have h1 : 0 ≤ (lam * (μ + max 0 (f * t / 2 - Y₀)))⁻¹ := by
      apply inv_nonneg.2
      have h3 : 0 ≤ max 0 (f * t / 2 - Y₀) := le_max_left _ _
      nlinarith [hlam, hμ]
    have h2 : 0 ≤ t * (τ * f / 2) := mul_nonneg ht (by positivity)
    rw [qFac]
    exact mul_nonneg h2 h1
  have hfact : ∀ n : ℕ, ((n.factorial : ℕ) : ℝ) = ∏ j ∈ Finset.range n, ((j : ℝ) + 1) := by
    intro n
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
    exact Finset.prod_congr rfl (fun j _ => by push_cast; ring)
  have hxprod : ∏ i : Fin r, x / ((i : ℝ) + 1) = x ^ r / (r.factorial : ℝ) := by
    rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => x / ((j : ℝ) + 1)) r,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, ← hfact r]
  -- The tail product.
  have htail : ∏ i : Fin r, (d (e i.succ))⁻¹
      ≤ (∏ i : Fin r, (if (i.val + 1) < m then qFac f τ lam μ Y₀ ((i : ℝ) + 1) else 1))
        * (x ^ r / (r.factorial : ℝ)) := by
    have hle : ∀ i : Fin r, (d (e i.succ))⁻¹
        ≤ (if (i.val + 1) < m then qFac f τ lam μ Y₀ ((i : ℝ) + 1) else 1)
          * (x / ((i : ℝ) + 1)) := by
      intro i
      have h1 := hfac i.succ (by simp)
      simpa [Fin.val_succ] using h1
    calc ∏ i : Fin r, (d (e i.succ))⁻¹
        ≤ ∏ i : Fin r, ((if (i.val + 1) < m then qFac f τ lam μ Y₀ ((i : ℝ) + 1) else 1)
            * (x / ((i : ℝ) + 1))) :=
          Finset.prod_le_prod₀ (fun i _ => inv_nonneg.2 (le_of_lt (hdpos _)))
            (fun i _ => hle i)
      _ = (∏ i : Fin r, (if (i.val + 1) < m then qFac f τ lam μ Y₀ ((i : ℝ) + 1) else 1))
            * (∏ i : Fin r, x / ((i : ℝ) + 1)) := Finset.prod_mul_distrib
      _ = (∏ i : Fin r, (if (i.val + 1) < m then qFac f τ lam μ Y₀ ((i : ℝ) + 1) else 1))
            * (x ^ r / (r.factorial : ℝ)) := by rw [hxprod]
  -- The count of the exceptional near factors.
  have hbad : ((Finset.range (m - 1)).filter
      (fun j : ℕ => ¬ (2 * Y₀ ≤ f * ((j : ℝ) + 1) / 2))).card ≤ ⌊4 * Y₀ / f⌋₊ + 1 := by
    have hsub : (Finset.range (m - 1)).filter
        (fun j : ℕ => ¬ (2 * Y₀ ≤ f * ((j : ℝ) + 1) / 2))
        ⊆ Finset.range (⌊4 * Y₀ / f⌋₊ + 1) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      have hj2 : f * ((j : ℝ) + 1) / 2 < 2 * Y₀ := lt_of_not_ge hj.2
      have hlt : (j : ℝ) < 4 * Y₀ / f := by
        rw [lt_div_iff₀ hf]
        linarith
      have hfl := Nat.le_floor (le_of_lt hlt)
      omega
    calc ((Finset.range (m - 1)).filter
          (fun j : ℕ => ¬ (2 * Y₀ ≤ f * ((j : ℝ) + 1) / 2))).card
        ≤ (Finset.range (⌊4 * Y₀ / f⌋₊ + 1)).card := Finset.card_le_card hsub
      _ = ⌊4 * Y₀ / f⌋₊ + 1 := Finset.card_range _
  -- The product of the near factors.
  have hqprod : ∏ i : Fin r, (if (i.val + 1) < m then qFac f τ lam μ Y₀ ((i : ℝ) + 1) else 1)
      ≤ Real.exp Cst := by
    rw [Fin.prod_univ_eq_prod_range
      (fun j : ℕ => if j + 1 < m then qFac f τ lam μ Y₀ ((j : ℝ) + 1) else 1) r,
      ← Finset.prod_filter]
    have hfilt : (Finset.range r).filter (fun j : ℕ => j + 1 < m) = Finset.range (m - 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
    have hterm : ∀ j ∈ Finset.range (m - 1),
        qFac f τ lam μ Y₀ ((j : ℝ) + 1)
          ≤ (if 2 * Y₀ ≤ f * ((j : ℝ) + 1) / 2 then L1 else L2) := by
      intro j hj
      have ht : (0:ℝ) < (j : ℝ) + 1 := by positivity
      by_cases hcase : 2 * Y₀ ≤ f * ((j : ℝ) + 1) / 2
      · rw [if_pos hcase, hL1]
        exact qFac_le_good f τ lam μ Y₀ _ hf hτ hlam hμ ht hcase
      · rw [if_neg hcase, hL2]
        exact qFac_le_bad f τ lam μ Y₀ _ hf hτ hlam hμ ht (lt_of_not_ge hcase)
    calc ∏ j ∈ Finset.range (m - 1), qFac f τ lam μ Y₀ ((j : ℝ) + 1)
        ≤ ∏ j ∈ Finset.range (m - 1),
            (if 2 * Y₀ ≤ f * ((j : ℝ) + 1) / 2 then L1 else L2) :=
          Finset.prod_le_prod₀ (fun j _ => hq_nonneg _ (by positivity))
            (fun j _ => hterm j ‹j ∈ Finset.range (m - 1)›)
      _ = L1 ^ ((Finset.range (m - 1)).filter
            (fun j : ℕ => 2 * Y₀ ≤ f * ((j : ℝ) + 1) / 2)).card
            * L2 ^ ((Finset.range (m - 1)).filter
              (fun j : ℕ => ¬ (2 * Y₀ ≤ f * ((j : ℝ) + 1) / 2))).card := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      _ ≤ L1 ^ (m - 1) * L2 ^ (⌊4 * Y₀ / f⌋₊ + 1) := by
          apply mul_le_mul
          · exact pow_le_pow_right₀ hL1ge
              (card_filter_range_le (fun j : ℕ => 2 * Y₀ ≤ f * ((j : ℝ) + 1) / 2) (m - 1))
          · exact pow_le_pow_right₀ hL2ge hbad
          · positivity
          · positivity
      _ ≤ Real.exp Cst := by
          have e1 : L1 ^ (m - 1) = Real.exp (((m - 1 : ℕ) : ℝ) * Real.log L1) := by
            rw [Real.exp_nat_mul, Real.exp_log hL1pos]
          have e2 : L2 ^ (⌊4 * Y₀ / f⌋₊ + 1)
              = Real.exp (((⌊4 * Y₀ / f⌋₊ + 1 : ℕ) : ℝ) * Real.log L2) := by
            rw [Real.exp_nat_mul, Real.exp_log hL2pos]
          rw [e1, e2, ← Real.exp_add]
          apply Real.exp_le_exp.2
          rw [hCst]
          have hbl : ((⌊4 * Y₀ / f⌋₊ + 1 : ℕ) : ℝ) ≤ 4 * Y₀ / f + 1 := by
            have h1 : ((⌊4 * Y₀ / f⌋₊ : ℕ) : ℝ) ≤ 4 * Y₀ / f :=
              Nat.floor_le (by positivity)
            push_cast
            linarith
          have h1 : ((m - 1 : ℕ) : ℝ) ≤ 2 * Y / f := hmbound
          nlinarith [h1, hbl, hlog1, hlog2]
  -- Assemble.
  have hprod1 : ∏ j : Fin (r + 1), (d j)⁻¹ = ∏ k : Fin (r + 1), (d (e k))⁻¹ :=
    (Equiv.prod_comp e (fun j => (d j)⁻¹)).symm
  have hprod2 : ∏ k : Fin (r + 1), (d (e k))⁻¹
      = (d (e 0))⁻¹ * ∏ i : Fin r, (d (e i.succ))⁻¹ :=
    Fin.prod_univ_succ (fun k : Fin (r + 1) => (d (e k))⁻¹)
  have hqn : 0 ≤ ∏ i : Fin r,
      (if (i.val + 1) < m then qFac f τ lam μ Y₀ ((i : ℝ) + 1) else 1) := by
    apply Finset.prod_nonneg
    intro i _
    by_cases h : (i.val + 1) < m
    · rw [if_pos h]
      exact hq_nonneg _ (by positivity)
    · rw [if_neg h]
      norm_num
  calc ∏ j : Fin (r + 1), (d j)⁻¹
      = (d (e 0))⁻¹ * ∏ i : Fin r, (d (e i.succ))⁻¹ := by rw [hprod1, hprod2]
    _ ≤ D * ((∏ i : Fin r, (if (i.val + 1) < m then qFac f τ lam μ Y₀ ((i : ℝ) + 1) else 1))
        * (x ^ r / (r.factorial : ℝ))) := by
        refine mul_le_mul hfac0 htail ?_ (le_of_lt hDpos)
        exact Finset.prod_nonneg (fun i _ => inv_nonneg.2 (le_of_lt (hdpos _)))
    _ ≤ D * (Real.exp Cst * (x ^ r / (r.factorial : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hDpos)
        exact mul_le_mul_of_nonneg_right hqprod (by positivity)
    _ = D * Real.exp Cst * (x ^ r / (r.factorial : ℝ)) := by ring

end Hilbert16.MixedLayers
