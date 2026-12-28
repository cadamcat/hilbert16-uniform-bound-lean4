import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Pending.Tschirnhaus
import Hilbert16.SetCells.Pending.TschirnhausOrder
import Hilbert16.SetCells.Reduced.Affine
import Hilbert16.SetCells.Reduced.AnalyticDefs
import Hilbert16.SetCells.Reduced.Claims
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Localize
import Hilbert16.SetCells.Reduced.Prop2Defs
import Hilbert16.SetCells.Reduced.Pullback
import Hilbert16.SetCells.Reduced.RSets
import Hilbert16.SetCells.Reduced.ReducedOnNN
import Hilbert16.SetCells.Reduced.TwoCenters
import Hilbert16.SetCells.Reduced.Writing
import Hilbert16.SetCells.Reduced.WritingOps
import Hilbert16.SetCells.Reduced.WritingTools
/-!
# Claim C_{d+1} on a Weierstrass box

A unit times a monic polynomial of degree `d + 1` in the last variable, composed
with the evaluation map, is reduced: after the Tschirnhaus transform the
coefficient scales decide regions where the polynomial is a pure power times a
unit, or a scaled polynomial of order at most `d` (claim C_d).
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

variable {n : ℕ}

/-- Splitting a power on one side: `(ε a) ^ j = ε ^ D a ^ D (ε ^ (j + D) a ^ (j − D))`. -/
theorem side_pow_split {ε a : ℝ} (hε : ε * ε = 1) (ha : 0 < a) (j D : ℕ) :
    (ε * a) ^ j = ε ^ D * a ^ D * (ε ^ (j + D) * a ^ ((j : ℝ) - D)) := by
  have h1 : ε ^ D * ε ^ (j + D) = ε ^ j := by
    rw [← pow_add, show D + (j + D) = j + 2 * D by ring, pow_add, pow_mul, sq, hε, one_pow,
      mul_one]
  have h2 : a ^ D * a ^ ((j : ℝ) - D) = a ^ j := by
    rw [← Real.rpow_natCast a D, ← Real.rpow_add ha, add_sub_cancel, Real.rpow_natCast]
  calc (ε * a) ^ j = ε ^ j * a ^ j := mul_pow _ _ _
    _ = _ := by rw [← h1, ← h2]; ring

/-- On a region where all normalized coefficients are small compared to the
distance to the Tschirnhaus center, a unit times the shifted polynomial is a pure
power of the distance times a unit of bounded monomials.
Source: refs/lion-rolin-1997-aif-1583.txt:684–690 (écriture réduite sur `D_k`). -/
theorem monic_unit (hB : ReducedAlgebra (R n)) {d : ℕ}
    {T : Set (Space (n + 1))} (hT : RSet (R (n + 1)) T)
    {N : ℕ} {φ : Fin N → Space n → ℝ} (hφ : ∀ i, R n (φ i))
    (hbdd : Bornology.IsBounded (prop2Args φ '' T))
    {U : Set (Space (N + 1))} (hUo : IsOpen U) {u : Space (N + 1) → ℝ}
    (hu : AnalyticOnNhd ℝ u U) {εu : ℝ} (hεu : εu = 1 ∨ εu = -1)
    (hupos : ∀ w ∈ U, 0 < εu * u w) (hTU : closure (prop2Args φ '' T) ⊆ U)
    {θ : Space n → ℝ} (hθ : R n θ) {Kθ : ℝ} (hθb : ∀ z ∈ T, |θ (Fin.init z)| ≤ Kθ)
    {β : Fin d → Space n → ℝ} (hβ : ∀ j, R n (β j)) (side : Bool)
    (hside : T ⊆ sideSet θ side)
    (hsmall : ∀ z ∈ T, ∀ j, |β j (Fin.init z)| * dist₁ θ z ^ ((j : ℝ) - (d + 1 : ℕ)) ≤
      1 / (2 * (d + 1))) :
    ReducedOnNN T (fun z => u (prop2Args φ z) *
      ((z (Fin.last n) - θ (Fin.init z)) ^ (d + 1) +
        ∑ j : Fin d, β j (Fin.init z) * (z (Fin.last n) - θ (Fin.init z)) ^ (j : ℕ))) := by
  classical
  set ε : ℝ := if side then 1 else -1 with hεdef
  have hε : ε * ε = 1 := by cases side <;> simp [hεdef]
  have hεabs : |ε| = 1 := by cases side <;> simp [hεdef]
  have hzside : ∀ z ∈ T, z (Fin.last n) - θ (Fin.init z) = ε * dist₁ θ z := by
    intro z hz
    have h := hside hz
    cases side
    · simp only [sideSet, Bool.false_eq_true, ite_false, mem_setOf_eq] at h
      simp [hεdef, dist₁, abs_of_neg (sub_neg.mpr h)]
    · simp only [sideSet, ite_true, mem_setOf_eq] at h
      simp [hεdef, dist₁, abs_of_pos (sub_pos.mpr h)]
  have hdpos : ∀ z ∈ T, 0 < dist₁ θ z := by
    intro z hz
    have h := hside hz
    have hne : z (Fin.last n) ≠ θ (Fin.init z) := by
      cases side
      · simp only [sideSet, Bool.false_eq_true, ite_false, mem_setOf_eq] at h; exact h.ne
      · simp only [sideSet, ite_true, mem_setOf_eq] at h; exact h.ne'
    exact abs_pos.mpr (sub_ne_zero.mpr hne)
  -- the data of the writing
  let c : Fin (N + (2 + d)) → Space n → ℝ := Fin.append φ
    (Fin.append ![θ, fun _ => 1] (fun j x => ε ^ ((j : ℕ) + (d + 1)) * β j x))
  let q : Fin (N + (2 + d)) → ℚ := Fin.append (fun _ => 0)
    (Fin.append ![0, 1] (fun j => ((j : ℕ) : ℚ) - ((d + 1 : ℕ) : ℚ)))
  have hc : ∀ i, R n (c i) := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [c] using hφ i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · fin_cases i
        · simpa [c] using hθ
        · simpa [c] using hB.const 1
      · simpa [c] using hB.mul _ _ (hB.const _) (hβ j)
  have hargφ (z : Space (n + 1)) (i : Fin N) :
      monoArgs θ c q z (Fin.castAdd (2 + d) i) = φ i (Fin.init z) := by
    simp [monoArgs, c, q]
  have hargθ (z : Space (n + 1)) :
      monoArgs θ c q z (Fin.natAdd N (Fin.castAdd d 0)) = θ (Fin.init z) := by
    simp [monoArgs, c, q]
  have hargd (z : Space (n + 1)) :
      monoArgs θ c q z (Fin.natAdd N (Fin.castAdd d 1)) = dist₁ θ z := by
    simp [monoArgs, c, q]
  have hargβ (z : Space (n + 1)) (j : Fin d) :
      monoArgs θ c q z (Fin.natAdd N (Fin.natAdd 2 j)) =
        ε ^ ((j : ℕ) + (d + 1)) * β j (Fin.init z) * dist₁ θ z ^ ((j : ℝ) - (d + 1 : ℕ)) := by
    simp [monoArgs, c, q]
  -- the unit
  let P : Space (N + (2 + d)) → Space (N + 1) := fun v =>
    Fin.snoc (fun i => v (Fin.castAdd (2 + d) i))
      (v (Fin.natAdd N (Fin.castAdd d 0)) + ε * v (Fin.natAdd N (Fin.castAdd d 1)))
  have hPa : ∀ v, AnalyticAt ℝ P v := by
    intro v
    apply AnalyticAt.pi
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [P, Fin.snoc_last]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + (2 + d)) => ℝ)
        _).analyticAt v).add (analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (N + (2 + d)) => ℝ) _).analyticAt v))
    · simp only [P, Fin.snoc_castSucc]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + (2 + d)) => ℝ)
        _).analyticAt v
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun v => (hPa v).continuousAt
  have hP (z : Space (n + 1)) (hz : z ∈ T) : P (monoArgs θ c q z) = prop2Args φ z := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [P, Fin.snoc_last, hargθ, hargd, prop2Args]
      rw [← hzside z hz]; ring
    · simp only [P, Fin.snoc_castSucc, hargφ, prop2Args]
  let S : Space (N + (2 + d)) → ℝ := fun v => ∑ j : Fin d, v (Fin.natAdd N (Fin.natAdd 2 j))
  have hSc : Continuous S := continuous_finset_sum _ fun j _ => continuous_apply _
  let V : Space (N + (2 + d)) → ℝ := fun v => εu * u (P v) * (1 + S v)
  let O : Set (Space (N + (2 + d))) := P ⁻¹' U ∩ {v | 0 < 1 + S v}
  have hO : IsOpen O :=
    (hUo.preimage hPc).inter (isOpen_lt continuous_const (continuous_const.add hSc))
  have hV : AnalyticOnNhd ℝ V O := by
    intro v hv
    refine (analyticAt_const.mul (AnalyticAt.comp (g := u) (f := P) (hu _ hv.1) (hPa v))).mul
      (analyticAt_const.add ?_)
    exact Finset.analyticAt_fun_sum _ fun j _ =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + (2 + d)) => ℝ) _).analyticAt v
  have hVpos : ∀ v ∈ O, 0 < V v := fun v hv => mul_pos (hupos _ hv.1) hv.2
  -- bounds
  obtain ⟨K, hK⟩ := coord_bound hbdd
  have hβarg : ∀ z ∈ T, ∀ j, |monoArgs θ c q z (Fin.natAdd N (Fin.natAdd 2 j))| ≤
      1 / (2 * (d + 1)) := by
    intro z hz j
    rw [hargβ, abs_mul, abs_mul, abs_pow, hεabs, one_pow, one_mul,
      abs_of_pos (Real.rpow_pos_of_pos (hdpos z hz) _)]
    exact hsmall z hz j
  have hbddA : Bornology.IsBounded (monoArgs θ c q '' T) := by
    refine isBounded_of_coord (|K| + |Kθ| + 1) ?_
    rintro _ ⟨z, hz, rfl⟩ i
    have hKy := hK _ (mem_image_of_mem _ hz) (Fin.last N)
    simp only [prop2Args, Fin.snoc_last] at hKy
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [hargφ]
      have := hK _ (mem_image_of_mem _ hz) (Fin.castSucc i)
      simp only [prop2Args, Fin.snoc_castSucc] at this
      linarith [le_abs_self K, abs_nonneg Kθ]
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · fin_cases i
        · show |monoArgs θ c q z (Fin.natAdd N (Fin.castAdd d 0))| ≤ _
          rw [hargθ]; linarith [hθb z hz, le_abs_self Kθ, abs_nonneg K]
        · show |monoArgs θ c q z (Fin.natAdd N (Fin.castAdd d 1))| ≤ _
          rw [hargd, abs_of_nonneg (dist₁_nonneg _ _)]
          have : dist₁ θ z ≤ |z (Fin.last n)| + |θ (Fin.init z)| := by
            simpa [dist₁] using abs_sub (z (Fin.last n)) (θ (Fin.init z))
          linarith [hθb z hz, le_abs_self Kθ, le_abs_self K]
      · have h1 := hβarg z hz j
        have h2 : 1 / (2 * ((d : ℝ) + 1)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
        linarith [abs_nonneg K, abs_nonneg Kθ]
  have hGO : ∀ w ∈ closure (monoArgs θ c q '' T), id w ∈ O := by
    intro w hw
    refine ⟨?_, ?_⟩
    · have hPimg : P '' (monoArgs θ c q '' T) ⊆ prop2Args φ '' T := by
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        rw [hP z hz]; exact mem_image_of_mem _ hz
      exact hTU (closure_mono hPimg (map_mem_closure hPc hw (fun v hv => mem_image_of_mem P hv)))
    · have hbnd : ∀ j : Fin d, |w (Fin.natAdd N (Fin.natAdd 2 j))| ≤ 1 / (2 * (d + 1)) := by
        intro j
        have hcl : IsClosed {v : Space (N + (2 + d)) |
            |v (Fin.natAdd N (Fin.natAdd 2 j))| ≤ 1 / (2 * (d + 1))} :=
          isClosed_le ((continuous_apply _).abs) continuous_const
        exact closure_minimal (by rintro _ ⟨z, hz, rfl⟩; exact hβarg z hz j) hcl hw
      have hsum : -(d / (2 * ((d : ℝ) + 1))) ≤ S w := by
        have : -(∑ j : Fin d, 1 / (2 * ((d : ℝ) + 1))) ≤ S w := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_le_sum fun j _ => neg_le_of_abs_le (hbnd j)
        simpa [Finset.sum_const, Finset.card_univ, div_eq_mul_inv] using this
      have hlt : d / (2 * ((d : ℝ) + 1)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      show 0 < 1 + S w
      linarith
  refine ReducedOnNN.of_writing hT (Writing.ofFactor (A := fun _ => εu * ε ^ (d + 1)) hθ
    (hB.const _) (d + 1 : ℕ) hc q (monoArgs θ c q) hbddA id continuous_id (fun z _ => rfl) hO hV
    hVpos hGO (Or.inl fun z hz => ?_) (fun z hz => ?_))
    (show (0 : ℚ) ≤ ((d + 1 : ℕ) : ℚ) by positivity)
  · have := hdpos z hz
    intro h
    simp [dist₁, h] at this
  · have hd := hdpos z hz
    have key : (ε * dist₁ θ z) ^ (d + 1) + ∑ j : Fin d, β j (Fin.init z) *
        (ε * dist₁ θ z) ^ (j : ℕ) = ε ^ (d + 1) * dist₁ θ z ^ (d + 1) *
          (1 + ∑ j : Fin d, ε ^ ((j : ℕ) + (d + 1)) * β j (Fin.init z) *
            dist₁ θ z ^ ((j : ℝ) - (d + 1 : ℕ))) := by
      rw [mul_add, mul_one, Finset.mul_sum, mul_pow]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [side_pow_split hε hd j (d + 1)]
      ring
    simp only [V, S, hP z hz, hargβ]
    rw [hzside z hz, key, show ((((d + 1 : ℕ) : ℚ) : ℝ)) = ((d + 1 : ℕ) : ℝ) by norm_cast,
      Real.rpow_natCast]
    rcases hεu with rfl | rfl <;> ring

/-- On a region where the distance to the Tschirnhaus center is at most a fixed
multiple of the largest coefficient scale `τ`, a unit times the shifted polynomial
is `τ ^ (d + 1)` times a function of `w = (y − θ) / τ` general of order at most `d`:
claim C_d in `w` and the affine change of variables.
Source: refs/lion-rolin-1997-aif-1583.txt:690–700 (cylindres inclus dans `C_k`). -/
theorem monic_scaled (hB : ReducedAlgebra (R n)) {d : ℕ} (IH : Prop2Claim n d)
    {T : Set (Space (n + 1))} (hT : RSet (R (n + 1)) T)
    {N : ℕ} {φ : Fin N → Space n → ℝ} (hφ : ∀ i, R n (φ i))
    (hbdd : Bornology.IsBounded (prop2Args φ '' T))
    {U : Set (Space (N + 1))} (hUo : IsOpen U) {u : Space (N + 1) → ℝ}
    (hu : AnalyticOnNhd ℝ u U) (hu0 : ∀ w ∈ U, u w ≠ 0) (hTU : closure (prop2Args φ '' T) ⊆ U)
    {θ τ : Space n → ℝ} (hθ : R n θ) (hτ : R n τ) (hτpos : ∀ x, 0 < τ x)
    {K : ℝ} (hθb : ∀ z ∈ T, |θ (Fin.init z)| ≤ K) (hτb : ∀ z ∈ T, τ (Fin.init z) ≤ K)
    {β : Fin d → Space n → ℝ} (hβ : ∀ j, R n (β j)) {L : ℝ}
    (hnear : ∀ z ∈ T, |z (Fin.last n) - θ (Fin.init z)| ≤ L * τ (Fin.init z))
    (hβle : ∀ z ∈ T, ∀ j, |β j (Fin.init z)| ≤ τ (Fin.init z) ^ (d + 1 - (j : ℕ)))
    (k : Fin d) (hβk : ∀ z ∈ T, |β k (Fin.init z)| = τ (Fin.init z) ^ (d + 1 - (k : ℕ))) :
    ReducedOnNN T (fun z => u (prop2Args φ z) *
      ((z (Fin.last n) - θ (Fin.init z)) ^ (d + 1) +
        ∑ j : Fin d, β j (Fin.init z) * (z (Fin.last n) - θ (Fin.init z)) ^ (j : ℕ))) := by
  classical
  have hτ0 : ∀ x, τ x ≠ 0 := fun x => (hτpos x).ne'
  let c : Fin d → Space n → ℝ := fun j x => β j x * (τ x ^ (d + 1 - (j : ℕ)))⁻¹
  have hc (j : Fin d) : R n (c j) :=
    hB.mul _ _ (hβ j) (hB.inv _ (hB.pow hτ _) (fun x => pow_ne_zero _ (hτ0 x)))
  let φ₃ : Fin (N + (2 + d)) → Space n → ℝ := Fin.append φ (Fin.append ![θ, τ] c)
  have hφ₃ (i : Fin (N + (2 + d))) : R n (φ₃ i) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [φ₃] using hφ i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · fin_cases i
        · simpa [φ₃] using hθ
        · simpa [φ₃] using hτ
      · simpa [φ₃] using hc j
  set T' := affMap θ τ ⁻¹' T with hT'def
  have hT' : RSet (R (n + 1)) T' := rset_affMap_preimage hB hθ hτ hτ0 hT
  -- coordinates of the new evaluation map
  have hev_φ (z : Space (n + 1)) (i : Fin N) :
      prop2Args φ₃ z (Fin.castSucc (Fin.castAdd (2 + d) i)) = φ i (Fin.init z) := by
    simp only [prop2Args, Fin.snoc_castSucc, φ₃, Fin.append_left]
  have hev_θ (z : Space (n + 1)) :
      prop2Args φ₃ z (Fin.castSucc (Fin.natAdd N (Fin.castAdd d 0))) = θ (Fin.init z) := by
    simp only [prop2Args, Fin.snoc_castSucc, φ₃, Fin.append_left, Fin.append_right]
    rfl
  have hev_τ (z : Space (n + 1)) :
      prop2Args φ₃ z (Fin.castSucc (Fin.natAdd N (Fin.castAdd d 1))) = τ (Fin.init z) := by
    simp only [prop2Args, Fin.snoc_castSucc, φ₃, Fin.append_left, Fin.append_right]
    rfl
  have hev_c (z : Space (n + 1)) (j : Fin d) :
      prop2Args φ₃ z (Fin.castSucc (Fin.natAdd N (Fin.natAdd 2 j))) = c j (Fin.init z) := by
    simp only [prop2Args, Fin.snoc_castSucc, φ₃, Fin.append_right]
  have hev_w (z : Space (n + 1)) : prop2Args φ₃ z (Fin.last _) = z (Fin.last n) := by
    simp only [prop2Args, Fin.snoc_last]
  -- the map back to the old evaluation space and the new function
  let Q : Space (N + (2 + d) + 1) → Space (N + 1) := fun v =>
    Fin.snoc (fun i => v (Fin.castSucc (Fin.castAdd (2 + d) i)))
      (v (Fin.castSucc (Fin.natAdd N (Fin.castAdd d 0))) +
        v (Fin.castSucc (Fin.natAdd N (Fin.castAdd d 1))) * v (Fin.last _))
  have hQa : ∀ v, AnalyticAt ℝ Q v := by
    intro v
    apply AnalyticAt.pi
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Q, Fin.snoc_last]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + (2 + d) + 1) => ℝ)
        _).analyticAt v).add (((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (N + (2 + d) + 1) => ℝ) _).analyticAt v).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + (2 + d) + 1) => ℝ)
        _).analyticAt v))
    · simp only [Q, Fin.snoc_castSucc]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + (2 + d) + 1) => ℝ)
        _).analyticAt v
  have hQc : Continuous Q := continuous_iff_continuousAt.mpr fun v => (hQa v).continuousAt
  have hQ (z : Space (n + 1)) : Q (prop2Args φ₃ z) = prop2Args φ (affMap θ τ z) := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Q, Fin.snoc_last]
      rw [hev_θ, hev_τ, hev_w]
      simp only [prop2Args, Fin.snoc_last, affMap_last, affMap_init]
    · simp only [Q, Fin.snoc_castSucc]
      rw [hev_φ]
      simp only [prop2Args, Fin.snoc_castSucc, affMap_init]
  let Rpoly : Space (N + (2 + d) + 1) → ℝ := fun v => v (Fin.last _) ^ (d + 1) +
    ∑ j : Fin d, v (Fin.castSucc (Fin.natAdd N (Fin.natAdd 2 j))) * v (Fin.last _) ^ (j : ℕ)
  let G : Space (N + (2 + d) + 1) → ℝ := fun v => u (Q v) * Rpoly v
  have hRa : ∀ v, AnalyticAt ℝ Rpoly v := by
    intro v
    refine (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + (2 + d) + 1) => ℝ)
      _).analyticAt v).pow _).add (Finset.analyticAt_fun_sum _ fun j _ => ?_)
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + (2 + d) + 1) => ℝ)
      _).analyticAt v).mul (((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (N + (2 + d) + 1) => ℝ) _).analyticAt v).pow _)
  let OG : Set (Space (N + (2 + d) + 1)) := Q ⁻¹' U
  have hOG : IsOpen OG := hUo.preimage hQc
  have hG : AnalyticOnNhd ℝ G OG := fun v hv =>
    (AnalyticAt.comp (g := u) (f := Q) (hu _ hv) (hQa v)).mul (hRa v)
  -- bounds on the new evaluation map
  obtain ⟨K₀, hK₀⟩ := coord_bound hbdd
  have hc1 : ∀ z ∈ T, ∀ j, |c j (Fin.init z)| ≤ 1 := by
    intro z hz j
    have hp : 0 < τ (Fin.init z) ^ (d + 1 - (j : ℕ)) := pow_pos (hτpos _) _
    simp only [c, abs_mul, abs_inv, abs_of_pos hp]
    rw [mul_inv_le_iff₀ hp, one_mul]
    exact hβle z hz j
  have hbdd₃ : Bornology.IsBounded (prop2Args φ₃ '' T') := by
    refine isBounded_of_coord (|K₀| + |K| + |L| + 1) ?_
    rintro _ ⟨z, hz, rfl⟩ j
    have hz' : affMap θ τ z ∈ T := hz
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hev_w]
      have h1 := hnear _ hz'
      simp only [affMap_last, affMap_init, add_sub_cancel_left, abs_mul,
        abs_of_pos (hτpos (Fin.init z))] at h1
      have h2 : |z (Fin.last n)| ≤ L := by
        have := hτpos (Fin.init z)
        nlinarith [abs_nonneg (z (Fin.last n))]
      linarith [le_abs_self L, abs_nonneg K₀, abs_nonneg K]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [hev_φ]
        have := hK₀ _ (mem_image_of_mem _ hz') (Fin.castSucc i)
        simp only [prop2Args, Fin.snoc_castSucc, affMap_init] at this
        linarith [le_abs_self K₀, abs_nonneg K, abs_nonneg L]
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · fin_cases i
          · show |prop2Args φ₃ z (Fin.castSucc (Fin.natAdd N (Fin.castAdd d 0)))| ≤ _
            rw [hev_θ]
            have := hθb _ hz'
            rw [affMap_init] at this
            linarith [le_abs_self K, abs_nonneg K₀, abs_nonneg L]
          · show |prop2Args φ₃ z (Fin.castSucc (Fin.natAdd N (Fin.castAdd d 1)))| ≤ _
            rw [hev_τ, abs_of_pos (hτpos _)]
            have := hτb _ hz'
            rw [affMap_init] at this
            linarith [le_abs_self K, abs_nonneg K₀, abs_nonneg L]
        · rw [hev_c]
          have := hc1 _ hz' j
          rw [affMap_init] at this
          linarith [abs_nonneg K, abs_nonneg K₀, abs_nonneg L]
  have hQimg : Q '' (prop2Args φ₃ '' T') ⊆ prop2Args φ '' T := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hQ]
    exact mem_image_of_mem _ hz
  have hQcl : ∀ v ∈ closure (prop2Args φ₃ '' T'), Q v ∈ U := fun v hv =>
    hTU (closure_mono hQimg (map_mem_closure hQc hv (fun w hw => mem_image_of_mem Q hw)))
  have hgen : ∀ v ∈ closure (prop2Args φ₃ '' T'), yGeneralLE G v d := by
    intro v hv
    have hck : |v (Fin.castSucc (Fin.natAdd N (Fin.natAdd 2 k)))| = 1 := by
      have hcl : IsClosed {w : Space (N + (2 + d) + 1) |
          |w (Fin.castSucc (Fin.natAdd N (Fin.natAdd 2 k)))| = 1} :=
        isClosed_eq ((continuous_apply _).abs) continuous_const
      refine closure_minimal ?_ hcl hv
      rintro _ ⟨z, hz, rfl⟩
      show |prop2Args φ₃ z (Fin.castSucc (Fin.natAdd N (Fin.natAdd 2 k)))| = 1
      have hz' : affMap θ τ z ∈ T := hz
      have hp : 0 < τ (Fin.init z) ^ (d + 1 - (k : ℕ)) := pow_pos (hτpos _) _
      rw [hev_c]
      simp only [c, abs_mul, abs_inv, abs_of_pos hp]
      have := hβk _ hz'
      rw [affMap_init] at this
      rw [this, mul_inv_cancel₀ hp.ne']
    let cv : Fin d → ℝ := fun j => v (Fin.castSucc (Fin.natAdd N (Fin.natAdd 2 j)))
    have hcv : cv ≠ 0 := fun h => by
      have := congrFun h k
      simp only [cv, Pi.zero_apply] at this
      rw [this, abs_zero] at hck
      exact zero_ne_one hck
    let line : ℝ → Space (N + (2 + d) + 1) := fun t => Fin.snoc (Fin.init v) (v (Fin.last _) + t)
    have hline : AnalyticAt ℝ line 0 := by
      apply AnalyticAt.pi
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [line, Fin.snoc_last]
        exact analyticAt_const.add analyticAt_id
      · simp only [line, Fin.snoc_castSucc]
        exact analyticAt_const
    have hline0 : line 0 = v := by simp [line]
    have h1 : AnalyticAt ℝ (fun t => u (Q (line t))) 0 := by
      have := hQcl v hv
      rw [← hline0] at this
      exact AnalyticAt.comp (g := u) (f := fun t => Q (line t)) (hu _ this)
        (AnalyticAt.comp (g := Q) (f := line) (hQa _) hline)
    have h1ne : u (Q (line 0)) ≠ 0 := by rw [hline0]; exact hu0 _ (hQcl v hv)
    have h2 : AnalyticAt ℝ (fun t => Rpoly (line t)) 0 :=
      AnalyticAt.comp (g := Rpoly) (f := line) (hRa _) hline
    have hRline : (fun t => Rpoly (line t)) = fun t => (v (Fin.last _) + t) ^ (d + 1) +
        ∑ j : Fin d, cv j * (v (Fin.last _) + t) ^ (j : ℕ) := by
      funext t
      simp only [Rpoly, line, cv, Fin.snoc_castSucc, Fin.snoc_last, Fin.init]
    unfold yGeneralLE
    have hmul : (fun t : ℝ => G (Fin.snoc (Fin.init v) (v (Fin.last _) + t))) =
        (fun t => u (Q (line t))) * (fun t => Rpoly (line t)) := rfl
    rw [hmul, analyticOrderAt_mul h1 h2, h1.analyticOrderAt_eq_zero.mpr h1ne, zero_add, hRline]
    exact tschirnhaus_order_le cv hcv _
  have h1 := IH (N + (2 + d)) hT' hφ₃ hbdd₃ hOG hG (fun v hv => hQcl v hv) hgen
  -- back to the old coordinates
  have hs : R n (fun x => -θ x * (τ x)⁻¹) := hB.mul _ _ (hB.neg hθ) (hB.inv _ hτ hτ0)
  have ht : R n (fun x => (τ x)⁻¹) := hB.inv _ hτ hτ0
  have h2 := h1.comp_affMap hB hs ht (fun x => inv_ne_zero (hτ0 x))
  have haff (z : Space (n + 1)) : affMap θ τ (affMap (fun x => -θ x * (τ x)⁻¹)
      (fun x => (τ x)⁻¹) z) = z := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [affMap_last, affMap_init]
      field_simp [hτ0 (Fin.init z)]
      ring
    · simp [affMap, Fin.init]
  have h3 := (h2.mono (fun z hz => show affMap θ τ (affMap _ _ z) ∈ T by rw [haff]; exact hz)).mul_base
    hB (hB.pow hτ (d + 1))
  refine h3.congr hT (fun z hz => ?_)
  simp only [G, hQ, haff, Rpoly, hev_w, hev_c, affMap_last, affMap_init]
  have hτz := hτ0 (Fin.init z)
  set Y := z (Fin.last n) - θ (Fin.init z) with hY
  have hw : -θ (Fin.init z) * (τ (Fin.init z))⁻¹ + (τ (Fin.init z))⁻¹ * z (Fin.last n) =
      Y / τ (Fin.init z) := by rw [hY]; field_simp; ring
  rw [hw, mul_comm (τ (Fin.init z) ^ (d + 1)), mul_assoc]
  congr 1
  rw [add_mul, Finset.sum_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hτz)]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [c]
  have hj : (j : ℕ) ≤ d + 1 := by omega
  have hsplit : τ (Fin.init z) ^ (d + 1) =
      τ (Fin.init z) ^ (d + 1 - (j : ℕ)) * τ (Fin.init z) ^ (j : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  rw [hsplit, div_pow]
  field_simp

/-- A continuous function of the base functions is bounded on the set, when it is
continuous near the base parts of the closure of the image. -/
theorem bound_on_of_comp {C : Set (Space (n + 1))} {N : ℕ} {φ : Fin N → Space n → ℝ}
    (hbdd : Bornology.IsBounded (prop2Args φ '' C)) {G : Space N → ℝ} {A' : Set (Space N)}
    (hG : ContinuousOn G A') (hsub : ∀ w ∈ closure (prop2Args φ '' C), Fin.init w ∈ A') :
    ∃ K : ℝ, ∀ z ∈ C, |G (fun j => φ j (Fin.init z))| ≤ K := by
  have hinit : Continuous (fun w : Space (N + 1) => (Fin.init w : Space N)) :=
    continuous_pi fun i => continuous_apply _
  have hK : IsCompact ((fun w : Space (N + 1) => (Fin.init w : Space N)) ''
      closure (prop2Args φ '' C)) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure).image hinit
  obtain ⟨K, hKb⟩ := hK.exists_bound_of_continuousOn
    (hG.mono (by rintro _ ⟨w, hw, rfl⟩; exact hsub w hw))
  refine ⟨K, fun z hz => ?_⟩
  have hmem : (fun j => φ j (Fin.init z)) ∈ (fun w : Space (N + 1) => (Fin.init w : Space N)) ''
      closure (prop2Args φ '' C) :=
    ⟨prop2Args φ z, subset_closure (mem_image_of_mem _ hz), by
      funext j; simp [prop2Args, Fin.init]⟩
  have := hKb _ hmem
  rwa [Real.norm_eq_abs] at this

/-- Claim C_{d+1} on a piece where the unit has one sign.
Source: refs/lion-rolin-1997-aif-1583.txt:676–700 (§1.5, preuve des C_d). -/
theorem monic_piece (hA : AClaim n) (hB : ReducedAlgebra (R n)) {d : ℕ} (IH : Prop2Claim n d)
    {C : Set (Space (n + 1))} (hC : RSet (R (n + 1)) C)
    {N : ℕ} {φ : Fin N → Space n → ℝ} (hφ : ∀ i, R n (φ i))
    (hbdd : Bornology.IsBounded (prop2Args φ '' C))
    {A' : Set (Space N)} (hA'o : IsOpen A') {U : Set (Space (N + 1))} (hUo : IsOpen U)
    (hUA : ∀ w ∈ U, Fin.init w ∈ A') (hTU : closure (prop2Args φ '' C) ⊆ U)
    {a : Fin (d + 1) → Space N → ℝ} {u : Space (N + 1) → ℝ} {t₀ : ℝ}
    (ha : ∀ i, AnalyticOnNhd ℝ (a i) A') (hu : AnalyticOnNhd ℝ u U)
    {εu : ℝ} (hεu : εu = 1 ∨ εu = -1) (hupos : ∀ w ∈ U, 0 < εu * u w) :
    ReducedOnNN C (fun z => u (prop2Args φ z) *
      ((z (Fin.last n) - t₀) ^ (d + 1) + ∑ i : Fin (d + 1),
        a i (fun j => φ j (Fin.init z)) * (z (Fin.last n) - t₀) ^ (i : ℕ))) := by
  classical
  have hsubA : ∀ w ∈ closure (prop2Args φ '' C), Fin.init w ∈ A' := fun w hw => hUA w (hTU hw)
  have hu0 : ∀ w ∈ U, u w ≠ 0 := fun w hw h => by
    have := hupos w hw; rw [h, mul_zero] at this; exact lt_irrefl _ this
  -- the Tschirnhaus center and coefficients as reduced functions of the base
  have hσan : AnalyticOnNhd ℝ (fun x' : Space N => t₀ - tschShift (fun i => a i x')) A' := by
    intro x hx
    simp only [tschShift]
    exact analyticAt_const.sub ((ha _ x hx).div_const)
  have hβan (j : Fin d) :
      AnalyticOnNhd ℝ (fun x' : Space N => tschCoeff (fun i => a i x') j) A' := by
    intro x hx
    simp only [tschCoeff, tschShift]
    refine (analyticAt_const.mul (((ha _ x hx).div_const).neg.pow _)).add
      (Finset.analyticAt_fun_sum _ fun i _ => ?_)
    exact ((ha i x hx).mul analyticAt_const).mul (((ha _ x hx).div_const).neg.pow _)
  obtain ⟨θ, hθ, hθeq⟩ := exists_R_comp_on hA hB hC hφ hbdd hA'o hσan hsubA
  choose β hβ hβeq using fun j : Fin d => exists_R_comp_on hA hB hC hφ hbdd hA'o (hβan j) hsubA
  obtain ⟨Kθ, hKθ⟩ := bound_on_of_comp hbdd hσan.continuousOn hsubA
  have hKβ' (j : Fin d) := bound_on_of_comp hbdd (hβan j).continuousOn hsubA
  choose Kβ hKβ using hKβ'
  have hθb : ∀ z ∈ C, |θ (Fin.init z)| ≤ Kθ := fun z hz => by rw [hθeq z hz]; exact hKθ z hz
  have hβb : ∀ z ∈ C, ∀ j, |β j (Fin.init z)| ≤ Kβ j := fun z hz j => by
    rw [hβeq j z hz]; exact hKβ j z hz
  -- the value after the transform
  have hval : ∀ z ∈ C, u (prop2Args φ z) * ((z (Fin.last n) - t₀) ^ (d + 1) +
      ∑ i : Fin (d + 1), a i (fun j => φ j (Fin.init z)) * (z (Fin.last n) - t₀) ^ (i : ℕ)) =
      u (prop2Args φ z) * ((z (Fin.last n) - θ (Fin.init z)) ^ (d + 1) +
        ∑ j : Fin d, β j (Fin.init z) * (z (Fin.last n) - θ (Fin.init z)) ^ (j : ℕ)) := by
    intro z hz
    rw [tschirnhaus_identity, hθeq z hz]
    simp_rw [hβeq _ z hz]
    rw [show z (Fin.last n) - (t₀ - tschShift (fun i => a i (fun j => φ j (Fin.init z)))) =
      z (Fin.last n) - t₀ + tschShift (fun i => a i (fun j => φ j (Fin.init z))) by ring]
  refine ReducedOnNN.congr hC ?_ (fun z hz => (hval z hz).symm)
  -- scales of the coefficients
  let e : Fin d → ℕ := fun j => d + 1 - (j : ℕ)
  have he (j : Fin d) : e j ≠ 0 := by simp only [e]; omega
  let t : Fin d → Space n → ℝ := fun j x => |β j x| ^ ((((e j : ℚ))⁻¹ : ℚ) : ℝ)
  have ht (j : Fin d) : R n (t j) :=
    hB.abs_rpow (hβ j) (inv_ne_zero (by exact_mod_cast he j))
  have hexp (j : Fin d) : ((((e j : ℚ))⁻¹ : ℚ) : ℝ) = ((e j : ℕ) : ℝ)⁻¹ := by push_cast; rfl
  have htpow (j : Fin d) (x : Space n) : t j x ^ e j = |β j x| := by
    simp only [t, hexp]
    exact Real.rpow_inv_natCast_pow (abs_nonneg _) (he j)
  have htnn (j : Fin d) (x : Space n) : 0 ≤ t j x := Real.rpow_nonneg (abs_nonneg _) _
  have htpos (j : Fin d) (x : Space n) (h : β j x ≠ 0) : 0 < t j x :=
    Real.rpow_pos_of_pos (abs_pos.mpr h) _
  have hside (b : Bool) : RSet (R (n + 1)) (sideSet θ b) := by
    cases b
    · simpa [sideSet] using rset_succ_last_lt hB hθ
    · simpa [sideSet] using rset_succ_lt_last hB hθ
  let Einf : Set (Space n) := {x | ∀ j, β j x = 0}
  let Ek : Fin d → Set (Space n) := fun k => {x | β k x ≠ 0 ∧ ∀ j, t j x ≤ t k x}
  have hEinf : RSet (R n) Einf :=
    (RSet.iInter fun j => RSet.zero (hβ j)).congr (by ext x; simp [Einf])
  have hEk (k : Fin d) : RSet (R n) (Ek k) :=
    ((RSet.zero (hβ k)).compl.inter (RSet.iInter fun j => RSet.le hB (ht j) (ht k))).congr
      (by ext x; simp [Ek])
  have hbddS (S : Set (Space (n + 1))) (hS : S ⊆ C) : Bornology.IsBounded (prop2Args φ '' S) :=
    hbdd.subset (image_mono hS)
  have hclS (S : Set (Space (n + 1))) (hS : S ⊆ C) : closure (prop2Args φ '' S) ⊆ U :=
    (closure_mono (image_mono hS)).trans hTU
  refine ReducedOnNN.of_cover (Fin.cons (C ∩ {z | Fin.init z ∈ Einf})
    (fun k => C ∩ {z | Fin.init z ∈ Ek k})) (fun z hz => ?_) (fun i => ?_)
  · by_cases h0 : ∀ j, β j (Fin.init z) = 0
    · exact ⟨0, by simpa using ⟨hz, h0⟩⟩
    · push_neg at h0
      obtain ⟨j, hj⟩ := h0
      obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => t i (Fin.init z))
        ⟨j, Finset.mem_univ j⟩
      have hkne : β k (Fin.init z) ≠ 0 := by
        intro h
        have h1 := hk j (Finset.mem_univ j)
        have h2 := htpos j _ hj
        have h3 : t k (Fin.init z) = 0 := by simp [t, h, Real.zero_rpow, hexp, he k]
        linarith
      exact ⟨k.succ, by simpa using ⟨hz, hkne, fun i => hk i (Finset.mem_univ i)⟩⟩
  refine Fin.cases ?_ (fun k => ?_) i
  · -- all coefficients vanish
    simp only [Fin.cons_zero]
    set S := C ∩ {z | Fin.init z ∈ Einf} with hSdef
    have hS : RSet (R (n + 1)) S := hC.inter (rset_succ_base hB hEinf)
    refine ReducedOnNN.of_cover ![S ∩ {z | z (Fin.last n) = θ (Fin.init z)}, S ∩ sideSet θ true,
      S ∩ sideSet θ false] (fun z hz => ?_) (fun i => ?_)
    · by_cases h : z (Fin.last n) = θ (Fin.init z)
      · exact ⟨0, hz, h⟩
      · obtain ⟨b, hb⟩ := side_mem θ h
        cases b
        · exact ⟨2, hz, hb⟩
        · exact ⟨1, hz, hb⟩
    fin_cases i
    · refine ReducedOnNN.of_writing (hS.inter (rset_succ_last_eq hB hθ))
        ((Writing.ofBase hB _ (hB.const 0)).congr (fun z hz => ?_)) le_rfl
      have h0 : ∀ j, β j (Fin.init z) = 0 := hz.1.2
      have hy : z (Fin.last n) = θ (Fin.init z) := hz.2
      simp [h0, hy]
    · exact monic_unit hB (hS.inter (hside true)) hφ (hbddS _ (inter_subset_left.trans
        inter_subset_left)) hUo hu hεu hupos (hclS _ (inter_subset_left.trans inter_subset_left))
        hθ (fun z hz => hθb z hz.1.1) hβ true inter_subset_right
        (fun z hz j => by
          have h0 : β j (Fin.init z) = 0 := hz.1.2 j
          rw [h0, abs_zero, zero_mul]; positivity)
    · exact monic_unit hB (hS.inter (hside false)) hφ (hbddS _ (inter_subset_left.trans
        inter_subset_left)) hUo hu hεu hupos (hclS _ (inter_subset_left.trans inter_subset_left))
        hθ (fun z hz => hθb z hz.1.1) hβ false inter_subset_right
        (fun z hz j => by
          have h0 : β j (Fin.init z) = 0 := hz.1.2 j
          rw [h0, abs_zero, zero_mul]; positivity)
  · -- the coefficient `k` has the largest scale
    simp only [Fin.cons_succ]
    set S := C ∩ {z | Fin.init z ∈ Ek k} with hSdef
    have hS : RSet (R (n + 1)) S := hC.inter (rset_succ_base hB (hEk k))
    obtain ⟨τ, hτ, hτpos, hτeq⟩ := hB.exists_pos_modify (ht k)
    have hτt : ∀ z ∈ S, τ (Fin.init z) = t k (Fin.init z) := fun z hz =>
      hτeq _ (htpos k _ hz.2.1)
    obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 2 * (d + 1) := ⟨_, rfl⟩
    have hL : 1 ≤ L := by rw [hLdef]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    have hLτ : R n (fun x => L * τ x) := hB.mul _ _ (hB.const L) hτ
    have hnear : RSet (R (n + 1)) {z : Space (n + 1) |
        |z (Fin.last n) - θ (Fin.init z)| ≤ L * τ (Fin.init z)} := rset_succ_abs_le hB hθ hLτ
    -- bounds on the scale
    have hτb : ∀ z ∈ S, τ (Fin.init z) ≤ max 1 (Kβ k) := by
      intro z hz
      rw [hτt z hz]
      by_cases h1 : t k (Fin.init z) ≤ 1
      · exact le_trans h1 (le_max_left _ _)
      · have h2 : t k (Fin.init z) ≤ t k (Fin.init z) ^ e k :=
          le_self_pow₀ (le_of_lt (not_le.mp h1)) (he k)
        rw [htpow] at h2
        exact le_trans (le_trans h2 (hβb z hz.1 k)) (le_max_right _ _)
    have hβle : ∀ z ∈ S, ∀ j, |β j (Fin.init z)| ≤ τ (Fin.init z) ^ (d + 1 - (j : ℕ)) := by
      intro z hz j
      rw [← htpow j, hτt z hz]
      exact pow_le_pow_left₀ (htnn j _) (hz.2.2 j) _
    have hβk : ∀ z ∈ S, |β k (Fin.init z)| = τ (Fin.init z) ^ (d + 1 - (k : ℕ)) := by
      intro z hz
      rw [← htpow k, hτt z hz]
    refine ReducedOnNN.of_cover ![S ∩ {z | |z (Fin.last n) - θ (Fin.init z)| ≤
      L * τ (Fin.init z)}, S ∩ {z | |z (Fin.last n) - θ (Fin.init z)| ≤
      L * τ (Fin.init z)}ᶜ ∩ sideSet θ true, S ∩ {z | |z (Fin.last n) - θ (Fin.init z)| ≤
      L * τ (Fin.init z)}ᶜ ∩ sideSet θ false] (fun z hz => ?_) (fun i => ?_)
    · by_cases h : |z (Fin.last n) - θ (Fin.init z)| ≤ L * τ (Fin.init z)
      · exact ⟨0, hz, h⟩
      · have hne : z (Fin.last n) ≠ θ (Fin.init z) := by
          intro he'
          rw [he', sub_self, abs_zero] at h
          exact h (by have := hτpos (Fin.init z); positivity)
        obtain ⟨b, hb⟩ := side_mem θ hne
        cases b
        · exact ⟨2, ⟨hz, h⟩, hb⟩
        · exact ⟨1, ⟨hz, h⟩, hb⟩
    have hsmall : ∀ z ∈ S ∩ {z | |z (Fin.last n) - θ (Fin.init z)| ≤ L * τ (Fin.init z)}ᶜ,
        ∀ j, |β j (Fin.init z)| * dist₁ θ z ^ ((j : ℝ) - (d + 1 : ℕ)) ≤ 1 / (2 * (d + 1)) := by
      intro z hz j
      have hfar : L * τ (Fin.init z) < dist₁ θ z := not_le.mp hz.2
      have hτz := hτpos (Fin.init z)
      have hdpos : 0 < dist₁ θ z := lt_of_lt_of_le (by positivity) hfar.le
      have hej : ((j : ℝ) - (d + 1 : ℕ)) = -((e j : ℕ) : ℝ) := by
        simp only [e]; push_cast [Nat.cast_sub (show (j : ℕ) ≤ d + 1 by omega)]; ring
      rw [hej, Real.rpow_neg hdpos.le, Real.rpow_natCast]
      have h1 : |β j (Fin.init z)| ≤ τ (Fin.init z) ^ e j := hβle z hz.1 j
      have h2 : (L * τ (Fin.init z)) ^ e j ≤ dist₁ θ z ^ e j :=
        pow_le_pow_left₀ (by positivity) hfar.le _
      have h3 : |β j (Fin.init z)| * (dist₁ θ z ^ e j)⁻¹ ≤ (L ^ e j)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hdpos _)]
        calc |β j (Fin.init z)| ≤ τ (Fin.init z) ^ e j := h1
          _ = (L ^ e j)⁻¹ * (L * τ (Fin.init z)) ^ e j := by
            rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by positivity)), one_mul]
          _ ≤ (L ^ e j)⁻¹ * dist₁ θ z ^ e j :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (pow_nonneg (by positivity) _))
      have h4 : (L ^ e j)⁻¹ ≤ L⁻¹ := by
        rw [inv_le_inv₀ (pow_pos (by positivity) _) (by positivity)]
        exact le_self_pow₀ hL (he j)
      calc |β j (Fin.init z)| * (dist₁ θ z ^ e j)⁻¹ ≤ L⁻¹ := h3.trans h4
        _ = 1 / (2 * (d + 1)) := by rw [hLdef]; ring
    fin_cases i
    · exact monic_scaled hB IH (hS.inter hnear) hφ (hbddS _ (inter_subset_left.trans
        inter_subset_left)) hUo hu hu0 (hclS _ (inter_subset_left.trans inter_subset_left))
        hθ hτ hτpos (K := max |Kθ| (max 1 (Kβ k)))
        (fun z hz => le_trans (hθb z hz.1.1) (le_trans (le_abs_self _) (le_max_left _ _)))
        (fun z hz => le_trans (hτb z hz.1) (le_max_right _ _)) hβ (fun z hz => hz.2)
        (fun z hz => hβle z hz.1) k (fun z hz => hβk z hz.1)
    · exact monic_unit hB ((hS.inter hnear.compl).inter (hside true)) hφ
        (hbddS _ (inter_subset_left.trans (inter_subset_left.trans inter_subset_left))) hUo hu
        hεu hupos (hclS _ (inter_subset_left.trans (inter_subset_left.trans inter_subset_left)))
        hθ (fun z hz => hθb z hz.1.1.1) hβ true inter_subset_right
        (fun z hz j => hsmall z hz.1 j)
    · exact monic_unit hB ((hS.inter hnear.compl).inter (hside false)) hφ
        (hbddS _ (inter_subset_left.trans (inter_subset_left.trans inter_subset_left))) hUo hu
        hεu hupos (hclS _ (inter_subset_left.trans (inter_subset_left.trans inter_subset_left)))
        hθ (fun z hz => hθb z hz.1.1.1) hβ false inter_subset_right
        (fun z hz j => hsmall z hz.1 j)

/-- Claim C_{d+1} on a Weierstrass box: a unit times a monic polynomial of
degree `d + 1` in the last variable. After the Tschirnhaus transform the
coefficient scales `t_k = |b_k|^{1/(d+1-k)}` decide regions: where all `b_k`
vanish the polynomial is a pure power, where `|z| > 2 t_k` for the largest
scale it is a pure power times a unit, and where `|z| ≤ 2 t_k` it is
`t_k^{d+1}` times a polynomial in `w = z / t_k` of order at most `d`
(claim C_d after the affine change `w = z / t_k`).
Source: refs/lion-rolin-1997-aif-1583.txt:630–700 (§1.5, preuve des C_d). -/
theorem prop2_monic (hA : AClaim n) (hB : ReducedAlgebra (R n)) {d : ℕ} (IH : Prop2Claim n d)
    {C : Set (Space (n + 1))} (hC : RSet (R (n + 1)) C)
    {N : ℕ} {φ : Fin N → Space n → ℝ} (hφ : ∀ i, R n (φ i))
    (hbdd : Bornology.IsBounded (prop2Args φ '' C))
    {A' : Set (Space N)} {I : Set ℝ} (hA'o : IsOpen A') (hIo : IsOpen I)
    (hsub : closure (prop2Args φ '' C) ⊆ snocBox '' (A' ×ˢ I))
    {a : Fin (d + 1) → Space N → ℝ} {u : Space (N + 1) → ℝ} {t₀ : ℝ}
    (ha : ∀ i, AnalyticOnNhd ℝ (a i) A') (hu : AnalyticOnNhd ℝ u (snocBox '' (A' ×ˢ I)))
    (hu0 : ∀ w ∈ snocBox '' (A' ×ˢ I), u w ≠ 0) :
    ReducedOnNN C (fun z => u (prop2Args φ z) *
      ((z (Fin.last n) - t₀) ^ (d + 1) + ∑ i : Fin (d + 1),
        a i (fun j => φ j (Fin.init z)) * (z (Fin.last n) - t₀) ^ (i : ℕ))) := by
  classical
  have hbox := isOpen_snocBox hA'o hIo
  have huc : ContinuousOn u (snocBox '' (A' ×ˢ I)) := hu.continuousOn
  let U : Bool → Set (Space (N + 1)) := fun b =>
    snocBox '' (A' ×ˢ I) ∩ u ⁻¹' (if b then Ioi 0 else Iio 0)
  have hU (b : Bool) : IsOpen (U b) := by
    cases b
    · exact huc.isOpen_inter_preimage hbox isOpen_Iio
    · exact huc.isOpen_inter_preimage hbox isOpen_Ioi
  have hcov : closure (prop2Args φ '' C) ⊆ ⋃ b, U b := by
    intro w hw
    rcases lt_or_gt_of_ne (hu0 w (hsub hw)) with h | h
    · exact mem_iUnion.mpr ⟨false, hsub hw, by simpa using h⟩
    · exact mem_iUnion.mpr ⟨true, hsub hw, by simpa using h⟩
  obtain ⟨k, T, hT, hTC, hTcov, hTU⟩ :=
    localize (prop2Args φ) (rset_prop2_box hB hC hφ) hbdd U hU hcov
  refine ReducedOnNN.of_cover T hTcov (fun l => ?_)
  obtain ⟨b, hb⟩ := hTU l
  have hUA : ∀ w ∈ U b, Fin.init w ∈ A' := by
    intro w hw
    have := hw.1
    rw [snocBox_image] at this
    exact this.1
  refine monic_piece hA hB IH (hT l) hφ (hbdd.subset (image_mono (hTC l))) hA'o (hU b) hUA hb ha
    (fun w hw => hu w hw.1) (εu := if b then 1 else -1) (by cases b <;> simp) (fun w hw => ?_)
  cases b
  · have : u w < 0 := by simpa using hw.2
    simp only [Bool.false_eq_true, ite_false]; linarith
  · have : 0 < u w := by simpa using hw.2
    simp only [ite_true]; linarith

end Hilbert16.SetCells.Reduced
