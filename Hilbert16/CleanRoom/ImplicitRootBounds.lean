import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.InverseScaleBounds
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.EliminationNumerics.QuantitativeInverse
import Hilbert16.EliminationNumerics.Replay
import Hilbert16.EliminationNumerics.ReplayMap
/-! # Derivative bounds of an implicit root by powers of the width

Near a regular zero, an implicit root of `E(x, v) = 0` is the unknown block
of the local inverse of the graph map `(x, v) ↦ (x, E(x, v))`, read at
`(x, 0)`. The quantitative local inverse bounds the derivatives of that
inverse by powers of the width, with exponents fixed before the maps. So a
root that stays Lipschitz-close to the zero has such bounds on a source
ball of a fixed power. This supplies the center root bounds of a replayed
solve. Source: `05-elimination.tex:184–218,419–428`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

variable {n p : ℕ}

/-- The graph map `(x, v) ↦ (x, E(x, v))` of an equation. -/
def graphMap (E : Space (n + p) → Space p) (z : Space (n + p)) : Space (n + p) :=
  Fin.append (sourceBlock z) (E z)

theorem graphMap_eq (E : Space (n + p) → Space p) :
    graphMap E = fun z => srcIncl n p (srcProj n p z) + unkIncl n p (E z) := by
  funext z
  rw [graphMap, append_eq_add]
  rfl

theorem graphMap_contDiffOn {E : Space (n + p) → Space p} {D : Set (Space (n + p))}
    {N : WithTop ℕ∞} (h : ContDiffOn ℝ N E D) : ContDiffOn ℝ N (graphMap E) D := by
  rw [graphMap_eq]
  exact ((srcIncl n p).contDiff.comp (srcProj n p).contDiff).contDiffOn.add
    ((unkIncl n p).contDiff.comp_contDiffOn h)

theorem fderiv_graphMap {E : Space (n + p) → Space p} {z : Space (n + p)}
    (h : DifferentiableAt ℝ E z) :
    fderiv ℝ (graphMap E) z = srcIncl n p ∘L srcProj n p + unkIncl n p ∘L fderiv ℝ E z := by
  rw [graphMap_eq]
  have h1 : HasFDerivAt (fun z => srcIncl n p (srcProj n p z)) (srcIncl n p ∘L srcProj n p) z :=
    (srcIncl n p).hasFDerivAt.comp z (srcProj n p).hasFDerivAt
  have h2 : HasFDerivAt (fun z => unkIncl n p (E z)) (unkIncl n p ∘L fderiv ℝ E z) z :=
    (unkIncl n p).hasFDerivAt.comp z h.hasFDerivAt
  exact (h1.add h2).fderiv

/-- Every derivative of positive order of the graph map is bounded by one
plus that of the equation. -/
theorem norm_iteratedFDeriv_graphMap_le {E : Space (n + p) → Space p} {z : Space (n + p)}
    {j : ℕ} (hj : 1 ≤ j) (h : ContDiffAt ℝ j E z) :
    ‖iteratedFDeriv ℝ j (graphMap E) z‖ ≤ 1 + ‖iteratedFDeriv ℝ j E z‖ := by
  rw [graphMap_eq]
  have hA : ContDiffAt ℝ j (fun z => srcIncl n p (srcProj n p z)) z :=
    ((srcIncl n p).contDiff.comp (srcProj n p).contDiff).contDiffAt
  have hB : ContDiffAt ℝ j (fun z => unkIncl n p (E z)) z :=
    (unkIncl n p).contDiff.contDiffAt.comp z h
  have split : (fun z => srcIncl n p (srcProj n p z) + unkIncl n p (E z)) =
      (fun z => srcIncl n p (srcProj n p z)) + fun z => unkIncl n p (E z) := rfl
  rw [split, iteratedFDeriv_add_apply hA hB]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have e : (fun z => srcIncl n p (srcProj n p z)) = ⇑(srcIncl n p ∘L srcProj n p) := rfl
    rw [e]
    exact (norm_iteratedFDeriv_clm_le _ z hj).trans norm_srcIncl_comp_srcProj_le
  · have e : (fun z => unkIncl n p (E z)) = ⇑(unkIncl n p) ∘ E := rfl
    rw [e]
    exact ((unkIncl n p).norm_iteratedFDeriv_comp_left h le_rfl).trans
      (mul_le_of_le_one_left (norm_nonneg _) norm_unkIncl_le)

/-- A derivative of a map read along the source inclusion is no larger
than that of the map. -/
theorem norm_iteratedFDeriv_comp_srcIncl_le {H : Space (n + p) → Space (n + p)}
    {S : Set (Space (n + p))} (hS : IsOpen S) {k : ℕ} (hH : ContDiffOn ℝ k H S)
    {x : Space n} (hx : srcIncl n p x ∈ S) {j : ℕ} (hj : j ≤ k) :
    ‖iteratedFDeriv ℝ j (H ∘ srcIncl n p) x‖ ≤ ‖iteratedFDeriv ℝ j H (srcIncl n p x)‖ := by
  have hS' : IsOpen (srcIncl n p ⁻¹' S) := hS.preimage (srcIncl n p).continuous
  have e := (srcIncl n p).iteratedFDerivWithin_comp_right hH hS.uniqueDiffOn
    hS'.uniqueDiffOn hx (by exact_mod_cast hj)
  rw [iteratedFDerivWithin_of_isOpen j hS' hx, iteratedFDerivWithin_of_isOpen j hS hx] at e
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_srcIncl_le

/-- Derivative bounds of an implicit root by powers of the width. The
exponents depend only on the requested order and on the exponents of the
inputs, not on the equations or the width. The root must solve the
equation on a source ball of power `a` and stay within a fixed Lipschitz
distance of the zero. -/
theorem implicit_root_bounds (k a c : ℕ) (b : ℕ → ℕ) (hk : 1 ≤ k) :
    ∃ (rootExponent : ℕ) (derivativeExponent : ℕ → ℕ),
    ∀ {n p : ℕ} (r : NumericalWidth) (E : ℕ → Space (n + p) → Space p)
      (domain : ℕ → Set (Space (n + p))) (x₀ : ℕ → Space n) (v₀ : ℕ → Space p)
      (root : ℕ → Space n → Space p) {s C L : ℝ},
      0 < s → 0 < C → 0 ≤ L →
      (∀ q, IsOpen (domain q)) →
      (∀ q, AnalyticOnNhd ℝ (E q) (domain q)) →
      (∀ q, ball (Fin.append (x₀ q) (v₀ q)) (s * r.value q ^ a) ⊆ domain q) →
      (∀ q, E q (Fin.append (x₀ q) (v₀ q)) = 0) →
      (∀ q, ∃ e : Space p ≃L[ℝ] Space p,
        (e : Space p →L[ℝ] Space p) = fderiv ℝ (E q) (Fin.append (x₀ q) (v₀ q)) ∘L unkIncl n p ∧
        ‖(e.symm : Space p →L[ℝ] Space p)‖ ≤ C * (r.value q ^ c)⁻¹) →
      (∀ q j, 1 ≤ j → j ≤ max k 2 →
        ∀ z ∈ ball (Fin.append (x₀ q) (v₀ q)) (s * r.value q ^ a),
          ‖iteratedFDeriv ℝ j (E q) z‖ ≤ C * (r.value q ^ b j)⁻¹) →
      (∀ᶠ q in atTop, ∀ x ∈ ball (x₀ q) (s * r.value q ^ a),
        E q (Fin.append x (root q x)) = 0 ∧ ‖root q x - v₀ q‖ ≤ L * ‖x - x₀ q‖) →
      ∃ s' C' : ℝ, 0 < s' ∧ 0 < C' ∧ ∀ᶠ q in atTop,
        ∀ x ∈ ball (x₀ q) (s' * r.value q ^ rootExponent), ∀ j, 1 ≤ j → j ≤ k →
          ‖iteratedFDeriv ℝ j (root q) x‖ ≤ C' * (r.value q ^ derivativeExponent j)⁻¹ := by
  obtain ⟨sExp, iExp, invExp, hQ⟩ :=
    Packages.quantitative_local_inverse_proof k a (c + b 1) b hk
  refine ⟨max (max sExp iExp) a, invExp, ?_⟩
  intro n p r E domain x₀ v₀ root s C L hs hC hL hopen hana hroom hzero hjac hfwd hroot
  set z₀ : ℕ → Space (n + p) := fun q => Fin.append (x₀ q) (v₀ q) with hz₀
  have rpos := r.positive
  have rle := r.small
  have smooth : ∀ q, ContDiffOn ℝ (max k 2) (E q) (domain q) := fun q =>
    (hana q).contDiffOn (hopen q).uniqueDiffOn
  have z₀mem : ∀ q, z₀ q ∈ domain q := fun q =>
    hroom q (mem_ball_self (mul_pos hs (pow_pos (rpos q) a)))
  have diff : ∀ q, DifferentiableAt ℝ (E q) (z₀ q) := fun q =>
    (hana q (z₀ q) (z₀mem q)).differentiableAt
  choose e he using hjac
  have block : ∀ q, ∃ Lq : Space (n + p) ≃L[ℝ] Space (n + p),
      (Lq : Space (n + p) →L[ℝ] Space (n + p)) =
        srcIncl n p ∘L srcProj n p + unkIncl n p ∘L fderiv ℝ (E q) (z₀ q) ∧
      ‖(Lq.symm : Space (n + p) →L[ℝ] Space (n + p))‖ ≤
        1 + ‖((e q).symm : Space p →L[ℝ] Space p)‖ * (1 + ‖fderiv ℝ (E q) (z₀ q)‖) :=
    fun q => exists_block_equiv _ (e q) (he q).1
  choose Lq hLq using block
  set K : ℝ := 1 + C + C * C with hK
  have hK1 : 1 ≤ K := by nlinarith
  have D1 : ∀ q, ‖fderiv ℝ (E q) (z₀ q)‖ ≤ C * (r.value q ^ b 1)⁻¹ := fun q => by
    rw [← norm_iteratedFDeriv_one]
    exact hfwd q 1 le_rfl (le_max_of_le_right (by norm_num)) (z₀ q)
      (mem_ball_self (mul_pos hs (pow_pos (rpos q) a)))
  let B : InverseScaleBounds r (fun q => graphMap (E q)) z₀ k a (c + b 1) b :=
    { domain := domain
      domain_open := hopen
      sourceConstant := s
      sourceConstant_positive := hs
      source_room := hroom
      smooth := fun q => graphMap_contDiffOn (smooth q)
      linearization := Lq
      derivative := fun q => by rw [fderiv_graphMap (diff q), (hLq q).1]
      constant := K
      constant_positive := by linarith
      inverse_bound := fun q => by
        have i1 := one_le_inv_pow (rpos q) (rle q) (c + b 1)
        have ic := inv_pow_le_inv_pow_of_le (rpos q) (rle q) (Nat.le_add_right c (b 1))
        have ib := inv_pow_le_inv_pow_of_le (rpos q) (rle q) (Nat.le_add_left (b 1) c)
        have prod : (r.value q ^ c)⁻¹ * (r.value q ^ b 1)⁻¹ = (r.value q ^ (c + b 1))⁻¹ := by
          rw [pow_add, mul_inv]
        have hes := (he q).2
        have hD := D1 q
        have n0 : 0 ≤ ‖((e q).symm : Space p →L[ℝ] Space p)‖ := norm_nonneg _
        have n1 : 0 ≤ ‖fderiv ℝ (E q) (z₀ q)‖ := norm_nonneg _
        have p0 : 0 ≤ (r.value q ^ c)⁻¹ := inv_nonneg.2 (pow_nonneg (rpos q).le _)
        have p1 : 0 ≤ (r.value q ^ b 1)⁻¹ := inv_nonneg.2 (pow_nonneg (rpos q).le _)
        refine (hLq q).2.trans ?_
        calc 1 + ‖((e q).symm : Space p →L[ℝ] Space p)‖ * (1 + ‖fderiv ℝ (E q) (z₀ q)‖)
            ≤ 1 + C * (r.value q ^ c)⁻¹ * (1 + C * (r.value q ^ b 1)⁻¹) := by gcongr
          _ = 1 + C * (r.value q ^ c)⁻¹ + C * C * ((r.value q ^ c)⁻¹ * (r.value q ^ b 1)⁻¹) := by
            ring
          _ ≤ (r.value q ^ (c + b 1))⁻¹ + C * (r.value q ^ (c + b 1))⁻¹ +
              C * C * (r.value q ^ (c + b 1))⁻¹ := by
            rw [prod]
            gcongr
          _ = K * (r.value q ^ (c + b 1))⁻¹ := by rw [hK]; ring
      forward_bound := fun q j hj1 hj x hx => by
        have hxD : x ∈ domain q := hroom q hx
        have hj' : (j : WithTop ℕ∞) ≤ max (k : WithTop ℕ∞) 2 := by
          rcases le_max_iff.1 hj with h | h
          · exact le_max_of_le_left (by exact_mod_cast h)
          · exact le_max_of_le_right (by exact_mod_cast h)
        have hcd : ContDiffAt ℝ j (E q) x :=
          ((smooth q).contDiffAt ((hopen q).mem_nhds hxD)).of_le hj'
        have i1 := one_le_inv_pow (rpos q) (rle q) (b j)
        refine (norm_iteratedFDeriv_graphMap_le hj1 hcd).trans ?_
        have hb := hfwd q j hj1 hj x hx
        have p1 : 0 ≤ (r.value q ^ b j)⁻¹ := inv_nonneg.2 (pow_nonneg (rpos q).le _)
        calc 1 + ‖iteratedFDeriv ℝ j (E q) x‖ ≤ (r.value q ^ b j)⁻¹ + C * (r.value q ^ b j)⁻¹ :=
              add_le_add i1 hb
          _ ≤ K * (r.value q ^ b j)⁻¹ := by
            rw [hK]
            nlinarith [mul_nonneg (mul_nonneg hC.le hC.le) p1] }
  obtain ⟨sC, iC, invC, hsC, hiC, hinvC, ev⟩ := hQ (n + p) r (fun q => graphMap (E q)) z₀ B
  set s' : ℝ := min (min (sC / (2 * (1 + L))) (iC / 2)) s with hs'
  have hs'pos : 0 < s' := lt_min (lt_min (by positivity) (by positivity)) hs
  refine ⟨s', invC, hs'pos, hinvC, ?_⟩
  filter_upwards [ev, hroot] with q hq hrt x hx j hj1 hjk
  obtain ⟨-, ⟨H⟩⟩ := hq
  set R := max (max sExp iExp) a with hR
  have rq := rpos q
  have pR : 0 < r.value q ^ R := pow_pos rq R
  have le_s : r.value q ^ R ≤ r.value q ^ sExp :=
    pow_le_pow_of_le_one rq.le (rle q) ((le_max_left _ _).trans (le_max_left _ _))
  have le_i : r.value q ^ R ≤ r.value q ^ iExp :=
    pow_le_pow_of_le_one rq.le (rle q) ((le_max_right _ _).trans (le_max_left _ _))
  have le_a : r.value q ^ R ≤ r.value q ^ a := pow_le_pow_of_le_one rq.le (rle q) (le_max_right _ _)
  have hs'1 : s' ≤ sC / (2 * (1 + L)) := (min_le_left _ _).trans (min_le_left _ _)
  have hs'2 : s' ≤ iC / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hs'3 : s' ≤ s := min_le_right _ _
  have G₀ : graphMap (E q) (z₀ q) = srcIncl n p (x₀ q) := by
    simp only [graphMap, hz₀, sourceBlock_append, hzero q, srcIncl_apply]
  -- On the source ball the root is read off the local inverse.
  have ident : ∀ y ∈ ball (x₀ q) (s' * r.value q ^ R),
      root q y = unkProj n p (H.inverse (srcIncl n p y)) := by
    intro y hy
    have dy : ‖y - x₀ q‖ < s' * r.value q ^ R := by rw [← dist_eq_norm]; exact hy
    have ya : y ∈ ball (x₀ q) (s * r.value q ^ a) := by
      rw [mem_ball, dist_eq_norm]
      calc ‖y - x₀ q‖ < s' * r.value q ^ R := dy
        _ ≤ s * r.value q ^ a := mul_le_mul hs'3 le_a pR.le hs.le
    obtain ⟨eqn, lip⟩ := hrt y ya
    have wmem : Fin.append y (root q y) ∈ ball (z₀ q) (sC * r.value q ^ sExp) := by
      rw [mem_ball, dist_eq_norm, hz₀]
      simp only
      rw [append_sub_append]
      refine lt_of_le_of_lt (norm_append_le _ _) ?_
      have hL1 : 0 < 1 + L := by linarith
      have bound : (1 + L) * ‖y - x₀ q‖ < sC * r.value q ^ sExp := by
        calc (1 + L) * ‖y - x₀ q‖ < (1 + L) * (s' * r.value q ^ R) :=
              mul_lt_mul_of_pos_left dy hL1
          _ ≤ (1 + L) * (sC / (2 * (1 + L)) * r.value q ^ sExp) := by gcongr
          _ = sC / 2 * r.value q ^ sExp := by field_simp
          _ < sC * r.value q ^ sExp := by
            have := pow_pos rq sExp
            nlinarith
      refine max_lt ?_ ?_
      · nlinarith [norm_nonneg (y - x₀ q)]
      · exact lt_of_le_of_lt lip (by nlinarith [norm_nonneg (y - x₀ q)])
    have Gw : graphMap (E q) (Fin.append y (root q y)) = srcIncl n p y := by
      simp only [graphMap, sourceBlock_append, eqn, srcIncl_apply]
    have Gmem : graphMap (E q) (Fin.append y (root q y)) ∈
        ball (graphMap (E q) (z₀ q)) (iC * r.value q ^ iExp) := by
      rw [Gw, G₀, mem_ball, dist_eq_norm, ← map_sub]
      refine lt_of_le_of_lt ((srcIncl n p).le_opNorm _) ?_
      refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) norm_srcIncl_le) ?_
      calc ‖y - x₀ q‖ < s' * r.value q ^ R := dy
        _ ≤ iC / 2 * r.value q ^ iExp := mul_le_mul hs'2 le_i pR.le (by positivity)
        _ < iC * r.value q ^ iExp := by have := pow_pos rq iExp; nlinarith
    have left := H.left_inverse _ wmem Gmem
    rw [Gw] at left
    rw [left, unkProj_apply, unknownBlock_append]
  have eventually : root q =ᶠ[𝓝 x] (unkProj n p ∘ (H.inverse ∘ srcIncl n p)) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact ident y hy
  have inImage : srcIncl n p x ∈ ball (graphMap (E q) (z₀ q)) (iC * r.value q ^ iExp) := by
    rw [G₀, mem_ball, dist_eq_norm, ← map_sub]
    refine lt_of_le_of_lt ((srcIncl n p).le_opNorm _) ?_
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) norm_srcIncl_le) ?_
    have dx : ‖x - x₀ q‖ < s' * r.value q ^ R := by rw [← dist_eq_norm]; exact hx
    calc ‖x - x₀ q‖ < s' * r.value q ^ R := dx
      _ ≤ iC / 2 * r.value q ^ iExp := mul_le_mul hs'2 le_i pR.le (by positivity)
      _ < iC * r.value q ^ iExp := by have := pow_pos rq iExp; nlinarith
  have hHc : ContDiffAt ℝ j (H.inverse ∘ srcIncl n p) x :=
    ((H.smooth.contDiffAt (isOpen_ball.mem_nhds inImage)).of_le (by exact_mod_cast hjk)).comp x
      (srcIncl n p).contDiff.contDiffAt
  rw [(eventually.iteratedFDeriv ℝ j).eq_of_nhds]
  calc ‖iteratedFDeriv ℝ j (unkProj n p ∘ (H.inverse ∘ srcIncl n p)) x‖
      ≤ ‖unkProj n p‖ * ‖iteratedFDeriv ℝ j (H.inverse ∘ srcIncl n p) x‖ :=
        (unkProj n p).norm_iteratedFDeriv_comp_left hHc le_rfl
    _ ≤ 1 * ‖iteratedFDeriv ℝ j H.inverse (srcIncl n p x)‖ :=
        mul_le_mul norm_unkProj_le
          (norm_iteratedFDeriv_comp_srcIncl_le isOpen_ball H.smooth inImage hjk)
          (norm_nonneg _) zero_le_one
    _ ≤ invC * (r.value q ^ invExp j)⁻¹ := by
        rw [one_mul]
        exact H.derivative_bound j hj1 hjk _ inImage

#print axioms graphMap_eq
#print axioms norm_iteratedFDeriv_graphMap_le
#print axioms norm_iteratedFDeriv_comp_srcIncl_le
#print axioms implicit_root_bounds

end Hilbert16.CleanRoom
