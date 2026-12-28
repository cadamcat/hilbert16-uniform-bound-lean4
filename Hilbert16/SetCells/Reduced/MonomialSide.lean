import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.AnalyticDefs
import Hilbert16.SetCells.Reduced.Claims
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Level
import Hilbert16.SetCells.Reduced.Power
import Hilbert16.SetCells.Reduced.PowerComp
import Hilbert16.SetCells.Reduced.Prop1
import Hilbert16.SetCells.Reduced.Pullback
import Hilbert16.SetCells.Reduced.RSets
import Hilbert16.SetCells.Reduced.ReducedOn
import Hilbert16.SetCells.Reduced.TwoCenters
import Hilbert16.SetCells.Reduced.Writing
import Hilbert16.SetCells.Reduced.WritingOps
import Hilbert16.SetCells.Reduced.WritingTools
/-!
# Analytic functions of bounded monomials on one side of the center

On one side of a reduced center, bounded monomials `c_j(x) d ^ {q_j}` in the
distance `d = |y − θ(x)|` are polynomials in `u = (d / a) ^ {1/p}` and
`v = (b / d) ^ {1/p}`, where `p` is a common denominator of the exponents,
`a` is the reciprocal of the scale `Σ_{q_j > 0} (|c_j| / K) ^ {1/q_j}` of the
positive exponents and `b` the scale `Σ_{q_j < 0} (|c_j| / K) ^ {1/|q_j|}` of the
negative ones. Both `u` and `v` are bounded and `u v = (b / a) ^ {1/p}` is a
function of the base, so Proposition 1 in the variable `u` (or `v`) and the
power substitution give the claim.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

variable {n : ℕ}

/-- The scale of the positive exponents. -/
noncomputable def posScale {M : ℕ} (K : ℝ) (c : Fin M → Space n → ℝ) (q : Fin M → ℚ)
    (x : Space n) : ℝ :=
  ∑ j, if 0 < q j then (|c j x| / K) ^ (((q j)⁻¹ : ℚ) : ℝ) else 0

/-- The scale of the negative exponents. -/
noncomputable def negScale {M : ℕ} (K : ℝ) (c : Fin M → Space n → ℝ) (q : Fin M → ℚ)
    (x : Space n) : ℝ :=
  ∑ j, if q j < 0 then (|c j x| / K) ^ (((-q j)⁻¹ : ℚ) : ℝ) else 0

/-- Proposition 1 in a power of the distance: if `F` is analytic near the closure
of the image of the Proposition 1 evaluation map after the power substitution,
then the composite is reduced on the set. -/
theorem side_via_power (hA : AClaim n) (hB : ReducedAlgebra (R n))
    {S : Set (Space (n + 1))} (hS : RSet (R (n + 1)) S)
    {θ₀ a : Space n → ℝ} (hθ₀ : R n θ₀) (ha : R n a) (hapos : ∀ x, 0 < a x)
    {s : ℚ} (hs : s ≠ 0) {side : Bool} (hside : S ⊆ sideSet θ₀ side)
    {N : ℕ} {φ : Fin N → Space n → ℝ} (hφ : ∀ i, R n (φ i)) {β : Space n → ℝ} (hβ : R n β)
    (hbdd : Bornology.IsBounded (prop1Args φ β '' (powMap θ₀ a s '' S)))
    {F : Space (N + 2) → ℝ} {O : Set (Space (N + 2))} (hO : IsOpen O)
    (hF : AnalyticOnNhd ℝ F O) (hcl : closure (prop1Args φ β '' (powMap θ₀ a s '' S)) ⊆ O) :
    ReducedOn S (fun z => F (prop1Args φ β (powMap θ₀ a s z))) := by
  have hS' := rset_powMap_image hB hθ₀ ha hapos hs hS hside
  have hne : ∀ z ∈ powMap θ₀ a s '' S, z (Fin.last n) ≠ 0 := by
    rintro _ ⟨z, hz, rfl⟩
    exact (powMap_last_pos hapos s (hside hz)).ne'
  have h1 := prop1_reduced hA hB hS' hφ hβ hbdd hne hO hF hcl
  have h2 := ReducedOn.comp_powMap hB hθ₀ ha hapos hs side h1
  exact h2.mono fun z hz => ⟨hside hz, mem_image_of_mem _ hz⟩

/-- If on `S` every monomial is `φ_j(x) u ^ {e_j} (β(x) / u) ^ {f_j}` in the power
coordinate `u`, and the arguments of Proposition 1 stay bounded, then analytic
functions of the monomials are reduced on `S`. -/
theorem monomial_via_power (hA : AClaim n) (hB : ReducedAlgebra (R n))
    {S : Set (Space (n + 1))} (hS : RSet (R (n + 1)) S)
    {θ₀ a : Space n → ℝ} (hθ₀ : R n θ₀) (ha : R n a) (hapos : ∀ x, 0 < a x)
    {s : ℚ} (hs : s ≠ 0) {side : Bool} (hside : S ⊆ sideSet θ₀ side)
    {M : ℕ} {c : Fin M → Space n → ℝ} {q : Fin M → ℚ}
    {H : Space M → ℝ} {O : Set (Space M)} (hO : IsOpen O) (hH : AnalyticOnNhd ℝ H O)
    (hcl : closure (monoArgs θ₀ c q '' S) ⊆ O)
    {φ : Fin M → Space n → ℝ} (hφ : ∀ j, R n (φ j)) {β : Space n → ℝ} (hβ : R n β)
    (e f : Fin M → ℕ)
    (hrep : ∀ z ∈ S, ∀ j, monoArgs θ₀ c q z j = φ j (Fin.init z) *
      powMap θ₀ a s z (Fin.last n) ^ e j *
      (β (Fin.init z) / powMap θ₀ a s z (Fin.last n)) ^ f j)
    (hbdd : Bornology.IsBounded (prop1Args φ β '' (powMap θ₀ a s '' S))) :
    ReducedOn S (fun z => H (monoArgs θ₀ c q z)) := by
  let G : Space (M + 2) → Space M := fun v j =>
    v (Fin.castSucc (Fin.castSucc j)) * v (Fin.castSucc (Fin.last M)) ^ e j *
      v (Fin.last (M + 1)) ^ f j
  have hGc : Continuous G := continuous_pi fun j => by fun_prop
  have hGa : ∀ v, AnalyticAt ℝ G v := fun v => by
    apply AnalyticAt.pi
    intro j
    have hp (i : Fin (M + 2)) : AnalyticAt ℝ (fun v : Space (M + 2) => v i) v :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (M + 2) => ℝ) i).analyticAt v
    exact ((hp _).mul ((hp _).pow _)).mul ((hp _).pow _)
  have hGS : ∀ z ∈ S, G (prop1Args φ β (powMap θ₀ a s z)) = monoArgs θ₀ c q z := by
    intro z hz
    funext j
    rw [hrep z hz j]
    simp [G, prop1Args]
  have hcl' : closure (prop1Args φ β '' (powMap θ₀ a s '' S)) ⊆ G ⁻¹' O := by
    intro v hv
    have h1 := image_closure_subset_closure_image hGc ⟨v, hv, rfl⟩
    refine hcl (closure_mono ?_ h1)
    rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    exact ⟨z, hz, (hGS z hz).symm⟩
  have h := side_via_power hA hB hS hθ₀ ha hapos hs hside hφ hβ hbdd (hO.preimage hGc)
    (F := fun v => H (G v)) (fun v hv => (hH _ hv).comp (hGa v)) hcl'
  exact h.congr hS (fun z hz => by simp only [hGS z hz])

/-! ### Common denominators and bounds -/

/-- A common denominator of the exponents. -/
def commonDen {M : ℕ} (q : Fin M → ℚ) : ℕ := ∏ j, (q j).den

theorem commonDen_pos {M : ℕ} (q : Fin M → ℚ) : 0 < commonDen q :=
  Finset.prod_pos fun j _ => Rat.den_pos (q j)

theorem exists_int_mul_commonDen {M : ℕ} (q : Fin M → ℚ) (j : Fin M) :
    ∃ m : ℤ, (m : ℚ) = q j * commonDen q := by
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ j)
  refine ⟨(q j).num * k, ?_⟩
  rw [commonDen, hk]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

/-- The exponents times the common denominator. -/
noncomputable def mExp {M : ℕ} (q : Fin M → ℚ) (j : Fin M) : ℤ :=
  Classical.choose (exists_int_mul_commonDen q j)

theorem mExp_spec {M : ℕ} (q : Fin M → ℚ) (j : Fin M) :
    (mExp q j : ℚ) = q j * commonDen q :=
  Classical.choose_spec (exists_int_mul_commonDen q j)

theorem natExp_pos {M : ℕ} (q : Fin M → ℚ) {j : Fin M} (hj : 0 < q j) :
    (((mExp q j).toNat : ℕ) : ℝ) = (q j : ℝ) * commonDen q := by
  have h := mExp_spec q j
  have hp : (0 : ℚ) < commonDen q := by exact_mod_cast commonDen_pos q
  have hm : 0 < mExp q j := by
    have : (0 : ℚ) < mExp q j := by rw [h]; positivity
    exact_mod_cast this
  rw [show (((mExp q j).toNat : ℕ) : ℝ) = ((mExp q j : ℤ) : ℝ) by
    exact_mod_cast Int.toNat_of_nonneg hm.le, ← Rat.cast_intCast, h]
  push_cast; ring

theorem natExp_neg {M : ℕ} (q : Fin M → ℚ) {j : Fin M} (hj : q j < 0) :
    (((-mExp q j).toNat : ℕ) : ℝ) = -(q j : ℝ) * commonDen q := by
  have h := mExp_spec q j
  have hp : (0 : ℚ) < commonDen q := by exact_mod_cast commonDen_pos q
  have hm : mExp q j < 0 := by
    have : (mExp q j : ℚ) < 0 := by rw [h]; exact mul_neg_of_neg_of_pos hj hp
    exact_mod_cast this
  rw [show (((-mExp q j).toNat : ℕ) : ℝ) = ((-mExp q j : ℤ) : ℝ) by
    exact_mod_cast Int.toNat_of_nonneg (by omega), Int.cast_neg, ← Rat.cast_intCast, h]
  push_cast; ring

theorem rpow_inv_pow_eq {x : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : 0 < p) {e : ℕ} {t : ℝ}
    (he : (e : ℝ) = t * p) : (x ^ ((p : ℝ)⁻¹)) ^ e = x ^ t := by
  rw [← Real.rpow_mul_natCast hx, he]
  congr 1
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

theorem le_max_of_pow_le {t B : ℝ} (ht : 0 ≤ t) {p : ℕ} (hp : p ≠ 0) (h : t ^ p ≤ B) :
    t ≤ max 1 B := by
  rcases le_or_gt t 1 with h1 | h1
  · exact le_trans h1 (le_max_left _ _)
  · exact le_trans (le_trans (le_self_pow₀ h1.le hp) h) (le_max_right _ _)

theorem bdd_prop1Args {S : Set (Space (n + 1))} {N : ℕ} {φ : Fin N → Space n → ℝ}
    {β : Space n → ℝ} {B : ℝ}
    (h : ∀ z ∈ S, (∀ j, |φ j (Fin.init z)| ≤ B) ∧ |z (Fin.last n)| ≤ B ∧
      |β (Fin.init z) / z (Fin.last n)| ≤ B) :
    Bornology.IsBounded (prop1Args φ β '' S) := by
  refine isBounded_of_coord B ?_
  rintro _ ⟨z, hz, rfl⟩ i
  obtain ⟨h1, h2, h3⟩ := h z hz
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa [prop1Args] using h3
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [prop1Args] using h2
    · simpa [prop1Args] using h1 j

theorem monoArgs_apply {M : ℕ} (θ : Space n → ℝ) (c : Fin M → Space n → ℝ) (q : Fin M → ℚ)
    (z : Space (n + 1)) (j : Fin M) :
    monoArgs θ c q z j = c j (Fin.init z) * dist₁ θ z ^ (q j : ℝ) := rfl


theorem ReducedAlgebra.fin_sum {P : (Space n → ℝ) → Prop} (hP : ReducedAlgebra P) :
    ∀ {M : ℕ} (f : Fin M → Space n → ℝ), (∀ j, P (f j)) → P (fun x => ∑ j, f j x)
  | 0, f, _ => by simpa using hP.const 0
  | M + 1, f, hf => by
    simp only [Fin.sum_univ_succ]
    exact hP.add _ _ (hf 0) (hP.fin_sum (fun j => f j.succ) (fun j => hf _))

theorem R_scale_term (hB : ReducedAlgebra (R n)) {K : ℝ} (hK : 0 < K) {g : Space n → ℝ}
    (hg : R n g) (t : ℚ) : R n (fun x => (|g x| / K) ^ (t : ℝ)) := by
  refine hB.congr (hB.abs_rpow' (hB.mul _ _ hg (hB.const K⁻¹)) t) (fun x => ?_)
  rw [abs_mul, abs_inv, abs_of_pos hK, div_eq_mul_inv]

/-- The scales are reduced functions of the base. -/
theorem R_posScale (hB : ReducedAlgebra (R n)) {M : ℕ} {K : ℝ} (hK : 0 < K)
    {c : Fin M → Space n → ℝ} (hc : ∀ j, R n (c j)) (q : Fin M → ℚ) :
    R n (posScale K c q) := by
  refine hB.fin_sum _ (fun j => ?_)
  by_cases h : 0 < q j
  · simpa [h] using R_scale_term hB hK (hc j) (q j)⁻¹
  · simpa [h] using hB.const 0

theorem R_negScale (hB : ReducedAlgebra (R n)) {M : ℕ} {K : ℝ} (hK : 0 < K)
    {c : Fin M → Space n → ℝ} (hc : ∀ j, R n (c j)) (q : Fin M → ℚ) :
    R n (negScale K c q) := by
  refine hB.fin_sum _ (fun j => ?_)
  by_cases h : q j < 0
  · simpa [h] using R_scale_term hB hK (hc j) (-q j)⁻¹
  · simpa [h] using hB.const 0

theorem posScale_nonneg {M : ℕ} {K : ℝ} (hK : 0 < K) (c : Fin M → Space n → ℝ) (q : Fin M → ℚ)
    (x : Space n) : 0 ≤ posScale K c q x := by
  refine Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact Real.rpow_nonneg (div_nonneg (abs_nonneg _) hK.le) _
  · exact le_rfl

theorem negScale_nonneg {M : ℕ} {K : ℝ} (hK : 0 < K) (c : Fin M → Space n → ℝ) (q : Fin M → ℚ)
    (x : Space n) : 0 ≤ negScale K c q x := by
  refine Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact Real.rpow_nonneg (div_nonneg (abs_nonneg _) hK.le) _
  · exact le_rfl

theorem posScale_term_le {M : ℕ} {K : ℝ} (hK : 0 < K) (c : Fin M → Space n → ℝ)
    (q : Fin M → ℚ) (x : Space n) {j : Fin M} (hj : 0 < q j) :
    (|c j x| / K) ^ (((q j)⁻¹ : ℚ) : ℝ) ≤ posScale K c q x := by
  have := Finset.single_le_sum (f := fun i => if 0 < q i then
    (|c i x| / K) ^ (((q i)⁻¹ : ℚ) : ℝ) else 0) (fun i _ => by
      split_ifs
      · exact Real.rpow_nonneg (div_nonneg (abs_nonneg _) hK.le) _
      · exact le_rfl) (Finset.mem_univ j)
  simpa [hj, posScale, negScale] using this

theorem negScale_term_le {M : ℕ} {K : ℝ} (hK : 0 < K) (c : Fin M → Space n → ℝ)
    (q : Fin M → ℚ) (x : Space n) {j : Fin M} (hj : q j < 0) :
    (|c j x| / K) ^ (((-q j)⁻¹ : ℚ) : ℝ) ≤ negScale K c q x := by
  have := Finset.single_le_sum (f := fun i => if q i < 0 then
    (|c i x| / K) ^ (((-q i)⁻¹ : ℚ) : ℝ) else 0) (fun i _ => by
      split_ifs
      · exact Real.rpow_nonneg (div_nonneg (abs_nonneg _) hK.le) _
      · exact le_rfl) (Finset.mem_univ j)
  simpa [hj, posScale, negScale] using this

/-- Coefficients of positive exponents are bounded by the scale. -/
theorem abs_le_posScale {M : ℕ} {K : ℝ} (hK : 0 < K) (c : Fin M → Space n → ℝ)
    (q : Fin M → ℚ) (x : Space n) {j : Fin M} (hj : 0 < q j) :
    |c j x| ≤ K * posScale K c q x ^ (q j : ℝ) := by
  have hq : (0 : ℝ) < q j := by exact_mod_cast hj
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hK.le) _)
    (posScale_term_le hK c q x hj) hq.le
  rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hK.le), Rat.cast_inv,
    inv_mul_cancel₀ hq.ne', Real.rpow_one, div_le_iff₀ hK] at h1
  linarith

theorem abs_le_negScale {M : ℕ} {K : ℝ} (hK : 0 < K) (c : Fin M → Space n → ℝ)
    (q : Fin M → ℚ) (x : Space n) {j : Fin M} (hj : q j < 0) :
    |c j x| ≤ K * negScale K c q x ^ ((-q j : ℚ) : ℝ) := by
  have hq : (0 : ℝ) < ((-q j : ℚ) : ℝ) := by push_cast; exact_mod_cast neg_pos.mpr hj
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hK.le) _)
    (negScale_term_le hK c q x hj) hq.le
  rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hK.le), Rat.cast_inv,
    inv_mul_cancel₀ hq.ne', Real.rpow_one, div_le_iff₀ hK] at h1
  linarith

/-- The distance times the scale of positive exponents is at most the number
of arguments. -/
theorem dist_mul_posScale_le {M : ℕ} {K : ℝ} (hK : 0 < K) (c : Fin M → Space n → ℝ)
    (q : Fin M → ℚ) (x : Space n) {d : ℝ} (hd : 0 ≤ d)
    (hb : ∀ j, |c j x * d ^ (q j : ℝ)| ≤ K) : d * posScale K c q x ≤ M := by
  unfold posScale
  rw [Finset.mul_sum]
  calc ∑ j, d * (if 0 < q j then (|c j x| / K) ^ (((q j)⁻¹ : ℚ) : ℝ) else 0)
      ≤ ∑ _j : Fin M, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        split_ifs with hj
        · have hq : (0 : ℝ) < q j := by exact_mod_cast hj
          have hb' := hb j
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hd _)] at hb'
          have e : d * (|c j x| / K) ^ (((q j)⁻¹ : ℚ) : ℝ) =
              (|c j x| * d ^ (q j : ℝ) / K) ^ (((q j)⁻¹ : ℚ) : ℝ) := by
            rw [mul_div_right_comm, Real.mul_rpow (div_nonneg (abs_nonneg _) hK.le)
              (Real.rpow_nonneg hd _), Rat.cast_inv, Real.rpow_rpow_inv hd hq.ne', mul_comm]
          rw [e]
          exact Real.rpow_le_one (div_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hd _))
            hK.le) ((div_le_one hK).mpr hb') (by rw [Rat.cast_inv]; exact inv_nonneg.mpr hq.le)
        · simp
    _ = M := by simp

/-- The scale of negative exponents divided by the distance is at most the
number of arguments. -/
theorem negScale_div_le {M : ℕ} {K : ℝ} (hK : 0 < K) (c : Fin M → Space n → ℝ)
    (q : Fin M → ℚ) (x : Space n) {d : ℝ} (hd : 0 < d)
    (hb : ∀ j, |c j x * d ^ (q j : ℝ)| ≤ K) : negScale K c q x / d ≤ M := by
  unfold negScale
  rw [Finset.sum_div]
  calc ∑ j, (if q j < 0 then (|c j x| / K) ^ (((-q j)⁻¹ : ℚ) : ℝ) else 0) / d
      ≤ ∑ _j : Fin M, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        split_ifs with hj
        · have hq : (0 : ℝ) < ((-q j : ℚ) : ℝ) := by push_cast; exact_mod_cast neg_pos.mpr hj
          have hb' := hb j
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hd.le _)] at hb'
          have e : (|c j x| / K) ^ (((-q j)⁻¹ : ℚ) : ℝ) / d =
              (|c j x| * d ^ (q j : ℝ) / K) ^ (((-q j)⁻¹ : ℚ) : ℝ) := by
            have hdq : d ^ (q j : ℝ) = (d ^ ((-q j : ℚ) : ℝ))⁻¹ := by
              rw [Rat.cast_neg, Real.rpow_neg hd.le, inv_inv]
            rw [hdq, mul_div_right_comm, ← div_eq_mul_inv, Real.div_rpow
              (div_nonneg (abs_nonneg _) hK.le) (Real.rpow_nonneg hd.le _), Rat.cast_inv,
              Real.rpow_rpow_inv hd.le hq.ne']
          rw [e]
          exact Real.rpow_le_one (div_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hd.le _))
            hK.le) ((div_le_one hK).mpr hb') (by rw [Rat.cast_inv]; exact inv_nonneg.mpr hq.le)
        · simp
    _ = M := by simp

theorem coeff_eq_zero_of_posScale {M : ℕ} {K : ℝ} (hK : 0 < K) (c : Fin M → Space n → ℝ)
    (q : Fin M → ℚ) (x : Space n) (h0 : posScale K c q x = 0) {j : Fin M} (hj : 0 < q j) :
    c j x = 0 := by
  have h := posScale_term_le hK c q x hj
  rw [h0] at h
  have h' := le_antisymm h (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hK.le) _)
  have hq : (((q j)⁻¹ : ℚ) : ℝ) ≠ 0 := by push_cast; exact inv_ne_zero (by exact_mod_cast hj.ne')
  rw [Real.rpow_eq_zero (div_nonneg (abs_nonneg _) hK.le) hq, div_eq_zero_iff] at h'
  rcases h' with h' | h'
  · exact abs_eq_zero.mp h'
  · exact absurd h' hK.ne'

theorem coeff_eq_zero_of_negScale {M : ℕ} {K : ℝ} (hK : 0 < K) (c : Fin M → Space n → ℝ)
    (q : Fin M → ℚ) (x : Space n) (h0 : negScale K c q x = 0) {j : Fin M} (hj : q j < 0) :
    c j x = 0 := by
  have h := negScale_term_le hK c q x hj
  rw [h0] at h
  have h' := le_antisymm h (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hK.le) _)
  have hq : (((-q j)⁻¹ : ℚ) : ℝ) ≠ 0 := by
    push_cast; exact inv_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hj.ne))
  rw [Real.rpow_eq_zero (div_nonneg (abs_nonneg _) hK.le) hq, div_eq_zero_iff] at h'
  rcases h' with h' | h'
  · exact abs_eq_zero.mp h'
  · exact absurd h' hK.ne'

section Cases

variable (hA : AClaim n) (hB : ReducedAlgebra (R n))
  {S : Set (Space (n + 1))} (hS : RSet (R (n + 1)) S)
  {θ : Space n → ℝ} (hθ : R n θ) (side : Bool) (hside : S ⊆ sideSet θ side)
  {M : ℕ} {c : Fin M → Space n → ℝ} (hc : ∀ j, R n (c j)) (q : Fin M → ℚ)
  {K : ℝ} (hK : 0 < K) (hKb : ∀ z ∈ S, ∀ j, |monoArgs θ c q z j| ≤ K)
  {H : Space M → ℝ} {O : Set (Space M)} (hO : IsOpen O) (hH : AnalyticOnNhd ℝ H O)
  (hcl : closure (monoArgs θ c q '' S) ⊆ O)

include hA hB hS hθ hside hc hK hKb hO hH hcl

/-- No coefficient with a nonzero exponent survives: the monomials are reduced
functions of the base (claim `A` in the base). -/
theorem monomial_side_none
    (hbase : ∀ z ∈ S, posScale K c q (Fin.init z) = 0 ∧ negScale K c q (Fin.init z) = 0) :
    ReducedOn S (fun z => H (monoArgs θ c q z)) := by
  classical
  -- on `S` the monomials are the coefficients
  have hmono : ∀ z ∈ S, monoArgs θ c q z = fun j => c j (Fin.init z) := by
    intro z hz
    funext j
    rw [monoArgs_apply]
    obtain ⟨h1, h2⟩ := hbase z hz
    rcases lt_trichotomy (q j) 0 with hj | hj | hj
    · rw [coeff_eq_zero_of_negScale hK c q _ h2 hj, zero_mul]
    · rw [hj, Rat.cast_zero, Real.rpow_zero, mul_one]
    · rw [coeff_eq_zero_of_posScale hK c q _ h1 hj, zero_mul]
  rcases S.eq_empty_or_nonempty with hSe | ⟨z₀, hz₀⟩
  · subst hSe
    exact ⟨0, Fin.elim0, fun l => Fin.elim0 l, fun z hz => absurd hz (Set.notMem_empty z),
      fun l => Fin.elim0 l⟩
  set B : Set (Space n) := {x | ∃ t, (Fin.snoc x t : Space (n + 1)) ∈ S} with hBdef
  have hBr : RSet (R n) B := rset_proj hB hS
  let c' : Fin M → Space n → ℝ := fun j x => if x ∈ B then c j x else c j (Fin.init z₀)
  have hc' : ∀ j, R n (c' j) := fun j => hB.ite hBr (hc j) (hB.const _)
  have hrange : (range fun x i => c' i x) ⊆ monoArgs θ c q '' S := by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ B
    · obtain ⟨t, ht⟩ := hx
      refine ⟨_, ht, ?_⟩
      rw [hmono _ ht]
      funext j
      simp [c', show x ∈ B from ⟨t, ht⟩]
    · refine ⟨z₀, hz₀, ?_⟩
      rw [hmono _ hz₀]
      funext j
      simp [c', hx]
  have hbd : Bornology.IsBounded (monoArgs θ c q '' S) :=
    isBounded_of_coord K (by rintro _ ⟨z, hz, rfl⟩ j; exact hKb z hz j)
  have hR := hA M c' hc' (hbd.subset hrange) H O hO ((closure_mono hrange).trans hcl) hH
  refine ReducedOn.of_writing hS ((Writing.ofBase hB S hR).congr fun z hz => ?_)
  have hzB : Fin.init z ∈ B := ⟨z (Fin.last n), by rw [Fin.snoc_init_self]; exact hz⟩
  show H (fun i => c' i (Fin.init z)) = H (monoArgs θ c q z)
  rw [hmono z hz]
  congr 1
  funext j
  simp [c', hzB]

/-- Only positive exponents survive: Proposition 1 (with zero quotient) in
`u = (d / a) ^ {1/p}`, `a = 1 / posScale`. -/
theorem monomial_side_pos
    (hbase : ∀ z ∈ S, 0 < posScale K c q (Fin.init z) ∧ negScale K c q (Fin.init z) = 0) :
    ReducedOn S (fun z => H (monoArgs θ c q z)) := by
  classical
  set p := commonDen q with hpdef
  have hp := commonDen_pos q
  obtain ⟨P', hP', hP'pos, hP'eq⟩ := hB.exists_pos_modify (R_posScale hB hK hc q)
  set a : Space n → ℝ := fun x => (P' x)⁻¹ with hadef
  have ha : R n a := hB.inv _ hP' (fun x => (hP'pos x).ne')
  have hapos : ∀ x, 0 < a x := fun x => inv_pos.mpr (hP'pos x)
  set s : ℚ := (p : ℚ)⁻¹ with hsdef
  have hs : s ≠ 0 := inv_ne_zero (by exact_mod_cast hp.ne')
  have hsR : ((s : ℚ) : ℝ) = (p : ℝ)⁻¹ := by simp [s]
  let φ : Fin M → Space n → ℝ := fun j =>
    if 0 < q j then (fun x => c j x * a x ^ (q j : ℝ)) else c j
  have hφ : ∀ j, R n (φ j) := by
    intro j
    by_cases h1 : 0 < q j
    · simp only [φ, h1, ite_true]; exact hB.mul _ _ (hc j) (hB.rpow _ ha hapos _)
    · simp only [φ, h1, ite_false]; exact hc j
  let e : Fin M → ℕ := fun j => if 0 < q j then (mExp q j).toNat else 0
  have pt (z : Space (n + 1)) (hz : z ∈ S) :
      0 < dist₁ θ z ∧ P' (Fin.init z) = posScale K c q (Fin.init z) ∧
      powMap θ a s z (Fin.last n) = (dist₁ θ z / a (Fin.init z)) ^ ((p : ℝ)⁻¹) := by
    have hd := dist_pos_of_side (hside hz)
    obtain ⟨h1, -⟩ := hbase z hz
    exact ⟨hd, hP'eq _ h1, by rw [powMap_last, hsR]⟩
  have hrep : ∀ z ∈ S, ∀ j, monoArgs θ c q z j = φ j (Fin.init z) *
      powMap θ a s z (Fin.last n) ^ e j *
      ((fun _ => (0 : ℝ)) (Fin.init z) / powMap θ a s z (Fin.last n)) ^ (fun _ => 0) j := by
    intro z hz j
    obtain ⟨hd, -, hu⟩ := pt z hz
    have hax := hapos (Fin.init z)
    simp only [pow_zero, mul_one]
    rw [monoArgs_apply, hu]
    by_cases h1 : 0 < q j
    · simp only [φ, e, h1, ite_true]
      rw [rpow_inv_pow_eq (div_nonneg hd.le hax.le) hp (natExp_pos q h1), mul_assoc,
        ← Real.mul_rpow hax.le (div_nonneg hd.le hax.le), mul_div_cancel₀ _ hax.ne']
    · have he : e j = 0 := by simp [e, h1]
      simp only [φ, h1, ite_false, he, pow_zero, mul_one]
      rcases (not_lt.mp h1).lt_or_eq with h2 | h0
      · rw [coeff_eq_zero_of_negScale hK c q _ (hbase z hz).2 h2, zero_mul]
      · rw [h0, Rat.cast_zero, Real.rpow_zero, mul_one]
  have hbdd : Bornology.IsBounded (prop1Args φ (fun _ => 0) '' (powMap θ a s '' S)) := by
    refine bdd_prop1Args (B := K + max 1 (M : ℝ)) ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hd, hPe, hu⟩ := pt z hz
    obtain ⟨hPpos, hN0⟩ := hbase z hz
    have hax := hapos (Fin.init z)
    have hM : (0 : ℝ) ≤ max 1 (M : ℝ) := le_trans zero_le_one (le_max_left _ _)
    have hKb' : ∀ j, |c j (Fin.init z) * dist₁ θ z ^ (q j : ℝ)| ≤ K := fun j => hKb z hz j
    rw [powMap_init]
    refine ⟨fun j => ?_, ?_, ?_⟩
    · by_cases h1 : 0 < q j
      · simp only [φ, h1, ite_true]
        have hc' := abs_le_posScale hK c q (Fin.init z) h1
        have hPq : 0 < posScale K c q (Fin.init z) ^ (q j : ℝ) := Real.rpow_pos_of_pos hPpos _
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hax _), hadef]
        simp only
        rw [Real.inv_rpow (hP'pos _).le, hPe, ← div_eq_mul_inv, div_le_iff₀ hPq]
        nlinarith [mul_nonneg hM hPq.le]
      · simp only [φ, h1, ite_false]
        rcases (not_lt.mp h1).lt_or_eq with h2 | h0
        · rw [coeff_eq_zero_of_negScale hK c q _ hN0 h2, abs_zero]; linarith
        · have := hKb' j
          rw [h0, Rat.cast_zero, Real.rpow_zero, mul_one] at this
          linarith
    · rw [hu, abs_of_nonneg (Real.rpow_nonneg (div_nonneg hd.le hax.le) _)]
      have h := le_max_of_pow_le (Real.rpow_nonneg (div_nonneg hd.le hax.le) _) hp.ne'
        (B := (M : ℝ)) (by
          rw [Real.rpow_inv_natCast_pow (div_nonneg hd.le hax.le) hp.ne', hadef]
          simp only
          rw [div_inv_eq_mul, hPe]
          exact dist_mul_posScale_le hK c q _ hd.le hKb')
      linarith
    · simp only [zero_div, abs_zero]; linarith
  exact monomial_via_power hA hB hS hθ ha hapos hs hside hO hH hcl hφ (hB.const 0) e
    (fun _ => 0) hrep hbdd

/-- Only negative exponents survive: Proposition 1 (with zero quotient) in
`v = (d / b) ^ {-1/p}`, `b = negScale`. -/
theorem monomial_side_neg
    (hbase : ∀ z ∈ S, posScale K c q (Fin.init z) = 0 ∧ 0 < negScale K c q (Fin.init z)) :
    ReducedOn S (fun z => H (monoArgs θ c q z)) := by
  classical
  set p := commonDen q with hpdef
  have hp := commonDen_pos q
  obtain ⟨b, hbR, hbpos, hbeq⟩ := hB.exists_pos_modify (R_negScale hB hK hc q)
  set s : ℚ := -(p : ℚ)⁻¹ with hsdef
  have hs : s ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by exact_mod_cast hp.ne'))
  have hsR : ((s : ℚ) : ℝ) = -(p : ℝ)⁻¹ := by simp [s]
  let φ : Fin M → Space n → ℝ := fun j =>
    if q j < 0 then (fun x => c j x * b x ^ (q j : ℝ)) else c j
  have hφ : ∀ j, R n (φ j) := by
    intro j
    by_cases h2 : q j < 0
    · simp only [φ, h2, ite_true]; exact hB.mul _ _ (hc j) (hB.rpow _ hbR hbpos _)
    · simp only [φ, h2, ite_false]; exact hc j
  let e : Fin M → ℕ := fun j => if q j < 0 then (-mExp q j).toNat else 0
  have pt (z : Space (n + 1)) (hz : z ∈ S) :
      0 < dist₁ θ z ∧ b (Fin.init z) = negScale K c q (Fin.init z) ∧
      powMap θ b s z (Fin.last n) = (b (Fin.init z) / dist₁ θ z) ^ ((p : ℝ)⁻¹) := by
    have hd := dist_pos_of_side (hside hz)
    obtain ⟨-, h2⟩ := hbase z hz
    have hbx := hbpos (Fin.init z)
    refine ⟨hd, hbeq _ h2, ?_⟩
    rw [powMap_last, hsR, Real.rpow_neg (div_nonneg hd.le hbx.le),
      ← Real.inv_rpow (div_nonneg hd.le hbx.le), inv_div]
  have hrep : ∀ z ∈ S, ∀ j, monoArgs θ c q z j = φ j (Fin.init z) *
      powMap θ b s z (Fin.last n) ^ e j *
      ((fun _ => (0 : ℝ)) (Fin.init z) / powMap θ b s z (Fin.last n)) ^ (fun _ => 0) j := by
    intro z hz j
    obtain ⟨hd, -, hu⟩ := pt z hz
    have hbx := hbpos (Fin.init z)
    simp only [pow_zero, mul_one]
    rw [monoArgs_apply, hu]
    by_cases h2 : q j < 0
    · simp only [φ, e, h2, ite_true]
      rw [rpow_inv_pow_eq (div_nonneg hbx.le hd.le) hp (natExp_neg q h2), mul_assoc,
        Real.rpow_neg (div_nonneg hbx.le hd.le), ← Real.inv_rpow (div_nonneg hbx.le hd.le),
        inv_div, ← Real.mul_rpow hbx.le (div_nonneg hd.le hbx.le), mul_div_cancel₀ _ hbx.ne']
    · have he : e j = 0 := by simp [e, h2]
      simp only [φ, h2, ite_false, he, pow_zero, mul_one]
      rcases (not_lt.mp h2).lt_or_eq with h1 | h0
      · rw [coeff_eq_zero_of_posScale hK c q _ (hbase z hz).1 h1, zero_mul]
      · rw [← h0, Rat.cast_zero, Real.rpow_zero, mul_one]
  have hbdd : Bornology.IsBounded (prop1Args φ (fun _ => 0) '' (powMap θ b s '' S)) := by
    refine bdd_prop1Args (B := K + max 1 (M : ℝ)) ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hd, hbe, hu⟩ := pt z hz
    obtain ⟨hP0, hNpos⟩ := hbase z hz
    have hbx := hbpos (Fin.init z)
    have hM : (0 : ℝ) ≤ max 1 (M : ℝ) := le_trans zero_le_one (le_max_left _ _)
    have hKb' : ∀ j, |c j (Fin.init z) * dist₁ θ z ^ (q j : ℝ)| ≤ K := fun j => hKb z hz j
    rw [powMap_init]
    refine ⟨fun j => ?_, ?_, ?_⟩
    · by_cases h2 : q j < 0
      · simp only [φ, h2, ite_true]
        have hc' := abs_le_negScale hK c q (Fin.init z) h2
        have hNq : 0 < negScale K c q (Fin.init z) ^ ((-q j : ℚ) : ℝ) :=
          Real.rpow_pos_of_pos hNpos _
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hbx _), hbe]
        rw [show (q j : ℝ) = -((-q j : ℚ) : ℝ) by push_cast; ring, Real.rpow_neg hNpos.le,
          ← div_eq_mul_inv, div_le_iff₀ hNq]
        nlinarith [mul_nonneg hM hNq.le]
      · simp only [φ, h2, ite_false]
        rcases (not_lt.mp h2).lt_or_eq with h1 | h0
        · rw [coeff_eq_zero_of_posScale hK c q _ hP0 h1, abs_zero]; linarith
        · have := hKb' j
          rw [← h0, Rat.cast_zero, Real.rpow_zero, mul_one] at this
          linarith
    · rw [hu, abs_of_nonneg (Real.rpow_nonneg (div_nonneg hbx.le hd.le) _)]
      have h := le_max_of_pow_le (Real.rpow_nonneg (div_nonneg hbx.le hd.le) _) hp.ne'
        (B := (M : ℝ)) (by
          rw [Real.rpow_inv_natCast_pow (div_nonneg hbx.le hd.le) hp.ne', hbe]
          exact negScale_div_le hK c q _ hd hKb')
      linarith
    · simp only [zero_div, abs_zero]; linarith
  exact monomial_via_power hA hB hS hθ hbR hbpos hs hside hO hH hcl hφ (hB.const 0) e
    (fun _ => 0) hrep hbdd

/-- Both signs of exponents survive: Proposition 1 in `u = (d / a) ^ {1/p}` with
quotient `(b / a) ^ {1/p} / u = (b / d) ^ {1/p}`.
Source: refs/lion-rolin-1997-aif-1583.txt:470–490 (réduction de `A_{n+1}` à la
proposition 1). -/
theorem monomial_side_both
    (hbase : ∀ z ∈ S, 0 < posScale K c q (Fin.init z) ∧ 0 < negScale K c q (Fin.init z)) :
    ReducedOn S (fun z => H (monoArgs θ c q z)) := by
  classical
  set p := commonDen q with hpdef
  have hp := commonDen_pos q
  obtain ⟨P', hP', hP'pos, hP'eq⟩ := hB.exists_pos_modify (R_posScale hB hK hc q)
  obtain ⟨b, hbR, hbpos, hbeq⟩ := hB.exists_pos_modify (R_negScale hB hK hc q)
  set a : Space n → ℝ := fun x => (P' x)⁻¹ with hadef
  have ha : R n a := hB.inv _ hP' (fun x => (hP'pos x).ne')
  have hapos : ∀ x, 0 < a x := fun x => inv_pos.mpr (hP'pos x)
  set s : ℚ := (p : ℚ)⁻¹ with hsdef
  have hs : s ≠ 0 := inv_ne_zero (by exact_mod_cast hp.ne')
  have hsR : ((s : ℚ) : ℝ) = (p : ℝ)⁻¹ := by simp [s]
  have hba : R n (fun x => b x / a x) :=
    hB.congr (hB.mul _ _ hbR (hB.inv _ ha (fun x => (hapos x).ne'))) (fun x => by ring)
  set β : Space n → ℝ := fun x => (b x / a x) ^ ((s : ℚ) : ℝ) with hβdef
  have hβ : R n β := hB.rpow _ hba (fun x => div_pos (hbpos x) (hapos x)) s
  let φ : Fin M → Space n → ℝ := fun j =>
    if 0 < q j then (fun x => c j x * a x ^ (q j : ℝ))
    else if q j < 0 then (fun x => c j x * b x ^ (q j : ℝ)) else c j
  have hφ : ∀ j, R n (φ j) := by
    intro j
    by_cases h1 : 0 < q j
    · simp only [φ, h1, ite_true]; exact hB.mul _ _ (hc j) (hB.rpow _ ha hapos _)
    by_cases h2 : q j < 0
    · simp only [φ, h1, h2, ite_true, ite_false]; exact hB.mul _ _ (hc j) (hB.rpow _ hbR hbpos _)
    · simp only [φ, h1, h2, ite_false]; exact hc j
  let e : Fin M → ℕ := fun j => if 0 < q j then (mExp q j).toNat else 0
  let f : Fin M → ℕ := fun j => if q j < 0 then (-mExp q j).toNat else 0
  -- pointwise facts on `S`
  have pt (z : Space (n + 1)) (hz : z ∈ S) :
      0 < dist₁ θ z ∧ P' (Fin.init z) = posScale K c q (Fin.init z) ∧
      b (Fin.init z) = negScale K c q (Fin.init z) ∧
      powMap θ a s z (Fin.last n) = (dist₁ θ z / a (Fin.init z)) ^ ((p : ℝ)⁻¹) ∧
      β (Fin.init z) / powMap θ a s z (Fin.last n) =
        (b (Fin.init z) / dist₁ θ z) ^ ((p : ℝ)⁻¹) := by
    have hd := dist_pos_of_side (hside hz)
    obtain ⟨h1, h2⟩ := hbase z hz
    have hax := hapos (Fin.init z)
    refine ⟨hd, hP'eq _ h1, hbeq _ h2, by rw [powMap_last, hsR], ?_⟩
    rw [powMap_last, hβdef, hsR, ← Real.div_rpow (div_nonneg (hbpos _).le hax.le)
      (div_nonneg hd.le hax.le)]
    congr 1
    field_simp
  have hrep : ∀ z ∈ S, ∀ j, monoArgs θ c q z j = φ j (Fin.init z) *
      powMap θ a s z (Fin.last n) ^ e j *
      (β (Fin.init z) / powMap θ a s z (Fin.last n)) ^ f j := by
    intro z hz j
    obtain ⟨hd, -, -, hu, hw⟩ := pt z hz
    have hax := hapos (Fin.init z)
    have hbx := hbpos (Fin.init z)
    rw [monoArgs_apply, hw, hu]
    by_cases h1 : 0 < q j
    · have hf : f j = 0 := by simp [f, not_lt.mpr h1.le]
      simp only [φ, e, h1, ite_true, hf, pow_zero, mul_one]
      rw [rpow_inv_pow_eq (div_nonneg hd.le hax.le) hp (natExp_pos q h1), mul_assoc,
        ← Real.mul_rpow hax.le (div_nonneg hd.le hax.le), mul_div_cancel₀ _ hax.ne']
    by_cases h2 : q j < 0
    · have he : e j = 0 := by simp [e, h1]
      simp only [φ, f, h1, h2, ite_true, ite_false, he, pow_zero, mul_one]
      rw [rpow_inv_pow_eq (div_nonneg hbx.le hd.le) hp (natExp_neg q h2), mul_assoc,
        Real.rpow_neg (div_nonneg hbx.le hd.le), ← Real.inv_rpow (div_nonneg hbx.le hd.le),
        inv_div, ← Real.mul_rpow hbx.le (div_nonneg hd.le hbx.le), mul_div_cancel₀ _ hbx.ne']
    · have h0 : q j = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      have he : e j = 0 := by simp [e, h1]
      have hf : f j = 0 := by simp [f, h2]
      simp [φ, h1, h2, he, hf, h0]
  have hbdd : Bornology.IsBounded (prop1Args φ β '' (powMap θ a s '' S)) := by
    refine bdd_prop1Args (B := K + max 1 (M : ℝ)) ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hd, hPe, hbe, hu, hw⟩ := pt z hz
    obtain ⟨hPpos, hNpos⟩ := hbase z hz
    have hax := hapos (Fin.init z)
    have hbx := hbpos (Fin.init z)
    have hM : (0 : ℝ) ≤ max 1 (M : ℝ) := le_trans zero_le_one (le_max_left _ _)
    have hKb' : ∀ j, |c j (Fin.init z) * dist₁ θ z ^ (q j : ℝ)| ≤ K := fun j => hKb z hz j
    rw [powMap_init]
    refine ⟨fun j => ?_, ?_, ?_⟩
    · by_cases h1 : 0 < q j
      · simp only [φ, h1, ite_true]
        have hc' := abs_le_posScale hK c q (Fin.init z) h1
        have hPq : 0 < posScale K c q (Fin.init z) ^ (q j : ℝ) := Real.rpow_pos_of_pos hPpos _
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hax _), hadef]
        simp only
        rw [Real.inv_rpow (hP'pos _).le, hPe, ← div_eq_mul_inv, div_le_iff₀ hPq]
        nlinarith [mul_nonneg hM hPq.le]
      by_cases h2 : q j < 0
      · simp only [φ, h1, h2, ite_true, ite_false]
        have hc' := abs_le_negScale hK c q (Fin.init z) h2
        have hNq : 0 < negScale K c q (Fin.init z) ^ ((-q j : ℚ) : ℝ) :=
          Real.rpow_pos_of_pos hNpos _
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hbx _), hbe]
        rw [show (q j : ℝ) = -((-q j : ℚ) : ℝ) by push_cast; ring, Real.rpow_neg hNpos.le,
          ← div_eq_mul_inv, div_le_iff₀ hNq]
        nlinarith [mul_nonneg hM hNq.le]
      · have h0 : q j = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        simp only [φ, h1, h2, ite_false]
        have := hKb' j
        rw [h0, Rat.cast_zero, Real.rpow_zero, mul_one] at this
        linarith
    · rw [hu, abs_of_nonneg (Real.rpow_nonneg (div_nonneg hd.le hax.le) _)]
      have h := le_max_of_pow_le (Real.rpow_nonneg (div_nonneg hd.le hax.le) _) hp.ne'
        (B := (M : ℝ)) (by
          rw [Real.rpow_inv_natCast_pow (div_nonneg hd.le hax.le) hp.ne', hadef]
          simp only
          rw [div_inv_eq_mul, hPe]
          exact dist_mul_posScale_le hK c q _ hd.le hKb')
      linarith
    · rw [hw, abs_of_nonneg (Real.rpow_nonneg (div_nonneg hbx.le hd.le) _)]
      have h := le_max_of_pow_le (Real.rpow_nonneg (div_nonneg hbx.le hd.le) _) hp.ne'
        (B := (M : ℝ)) (by
          rw [Real.rpow_inv_natCast_pow (div_nonneg hbx.le hd.le) hp.ne', hbe]
          exact negScale_div_le hK c q _ hd hKb')
      linarith
  exact monomial_via_power hA hB hS hθ ha hapos hs hside hO hH hcl hφ hβ e f hrep hbdd

end Cases

/-- On one side of the center, analytic functions of bounded monomials are reduced:
split the base by which scales vanish.
Source: refs/lion-rolin-1997-aif-1583.txt:466–509 (§1.3), 667–790 (§§1.6–1.7). -/
theorem monomial_comp_side (hA : AClaim n) (hB : ReducedAlgebra (R n))
    {S : Set (Space (n + 1))} (hS : RSet (R (n + 1)) S)
    {θ : Space n → ℝ} (hθ : R n θ) (s : Bool) (hside : S ⊆ sideSet θ s)
    {M : ℕ} {c : Fin M → Space n → ℝ} (hc : ∀ j, R n (c j))
    (q : Fin M → ℚ) (hbdd : Bornology.IsBounded (monoArgs θ c q '' S))
    {H : Space M → ℝ} {O : Set (Space M)} (hO : IsOpen O) (hH : AnalyticOnNhd ℝ H O)
    (hcl : closure (monoArgs θ c q '' S) ⊆ O) :
    ReducedOn S (fun z => H (monoArgs θ c q z)) := by
  obtain ⟨K₀, hK₀⟩ := coord_bound hbdd
  set K := max K₀ 1 with hKdef
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKb : ∀ z ∈ S, ∀ j, |monoArgs θ c q z j| ≤ K :=
    fun z hz j => le_trans (hK₀ _ (mem_image_of_mem _ hz) j) (le_max_left _ _)
  have hP := R_posScale hB hK hc q
  have hN := R_negScale hB hK hc q
  have hpos (x : Space n) := posScale_nonneg hK c q x
  have hneg (x : Space n) := negScale_nonneg hK c q x
  let B : Fin 4 → Set (Space n) := ![{x | posScale K c q x = 0 ∧ negScale K c q x = 0},
    {x | 0 < posScale K c q x ∧ negScale K c q x = 0},
    {x | posScale K c q x = 0 ∧ 0 < negScale K c q x},
    {x | 0 < posScale K c q x ∧ 0 < negScale K c q x}]
  have hBr (i : Fin 4) : RSet (R n) (B i) := by
    fin_cases i
    · exact (RSet.zero hP).inter (RSet.zero hN)
    · exact (RSet.pos hP).inter (RSet.zero hN)
    · exact (RSet.zero hP).inter (RSet.pos hN)
    · exact (RSet.pos hP).inter (RSet.pos hN)
  have hSi (i : Fin 4) : RSet (R (n + 1)) (S ∩ {z | Fin.init z ∈ B i}) :=
    hS.inter (rset_succ_base hB (hBr i))
  refine ReducedOn.of_cover (fun i => S ∩ {z | Fin.init z ∈ B i}) (fun z hz => ?_)
    (fun i => ?_)
  · rcases (hpos (Fin.init z)).eq_or_lt with h1 | h1 <;>
      rcases (hneg (Fin.init z)).eq_or_lt with h2 | h2
    · exact ⟨0, hz, h1.symm, h2.symm⟩
    · exact ⟨2, hz, h1.symm, h2⟩
    · exact ⟨1, hz, h1, h2.symm⟩
    · exact ⟨3, hz, h1, h2⟩
  have hsub : S ∩ {z | Fin.init z ∈ B i} ⊆ S := inter_subset_left
  have hside' := hsub.trans hside
  have hKb' : ∀ z ∈ S ∩ {z | Fin.init z ∈ B i}, ∀ j, |monoArgs θ c q z j| ≤ K :=
    fun z hz => hKb z hz.1
  have hcl' := (closure_mono (image_mono hsub)).trans hcl
  fin_cases i
  · exact monomial_side_none hA hB (hSi 0) hθ s hside' hc q hK hKb' hO hH hcl'
      (fun z hz => hz.2)
  · exact monomial_side_pos hA hB (hSi 1) hθ s hside' hc q hK hKb' hO hH hcl'
      (fun z hz => hz.2)
  · exact monomial_side_neg hA hB (hSi 2) hθ s hside' hc q hK hKb' hO hH hcl'
      (fun z hz => hz.2)
  · exact monomial_side_both hA hB (hSi 3) hθ s hside' hc q hK hKb' hO hH hcl'
      (fun z hz => hz.2)

end Hilbert16.SetCells.Reduced
