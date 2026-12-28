import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LogBranchJets
import Hilbert16.ImplicitRoots.Frames
/-! # Derivatives of a function with far jets along a curve in the free logarithms

A curve of ordinary inputs and free logarithms whose ordinary jets are bounded and whose free jets are bounded by a
power of the scale is read in coordinates rescaled by these bounds. In the rescaled coordinates the curve has jets
at most one, and the derivatives of a function whose free derivatives are smaller than a larger power of the
earliest free scale are bounded. Faà di Bruno's bound then bounds every derivative of the function along the curve.
Source: `04-calculus.tex:46–77,540–605,675–687,825–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

/-- Coordinatewise rescaling by nonzero factors. -/
def diagonalEquiv {N : ℕ} (w : Fin N → ℝ) (h : ∀ j, w j ≠ 0) : Space N ≃L[ℝ] Space N :=
  (LinearEquiv.piCongrRight fun j => LinearEquiv.smulOfNeZero ℝ ℝ (w j) (h j)).toContinuousLinearEquiv

theorem diagonalEquiv_apply {N : ℕ} (w : Fin N → ℝ) (h : ∀ j, w j ≠ 0) (v : Space N) (j : Fin N) :
    diagonalEquiv w h v j = w j * v j := rfl

theorem diagonalEquiv_symm_apply {N : ℕ} (w : Fin N → ℝ) (h : ∀ j, w j ≠ 0) (v : Space N) (j : Fin N) :
    (diagonalEquiv w h).symm v j = (w j)⁻¹ * v j := rfl

/-- A multilinear map on coordinate space is bounded by its values at the coordinate vectors. -/
theorem norm_multilinear_le_of_basis {N a : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin a => Space N) E) {B : ℝ} (B0 : 0 ≤ B)
    (each : ∀ word : Fin a → Fin N, ‖T (fun i => Pi.single (word i) (1 : ℝ))‖ ≤ B) :
    ‖T‖ ≤ (N : ℝ) ^ a * B := by
  classical
  refine T.opNorm_le_bound (by positivity) fun v => ?_
  have expand : v = fun i => ∑ j, v i j • (Pi.single j (1 : ℝ) : Space N) := by
    funext i
    rw [← Finset.univ_sum_single (v i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.univ_sum_single, ← Pi.single_smul', smul_eq_mul, mul_one]
  have sum : T v = ∑ word : Fin a → Fin N, (∏ i, v i (word i)) • T (fun i => Pi.single (word i) (1 : ℝ)) := by
    conv_lhs => rw [expand]
    rw [T.map_sum]
    refine Finset.sum_congr rfl fun word _ => ?_
    rw [T.map_smul_univ]
  rw [sum]
  calc ‖∑ word : Fin a → Fin N, (∏ i, v i (word i)) • T (fun i => Pi.single (word i) (1 : ℝ))‖
      ≤ ∑ word : Fin a → Fin N, ‖(∏ i, v i (word i)) • T (fun i => Pi.single (word i) (1 : ℝ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _word : Fin a → Fin N, (∏ i, ‖v i‖) * B := by
        refine Finset.sum_le_sum fun word _ => ?_
        rw [norm_smul, norm_prod]
        refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (v i) _)
          (each word) (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = (N : ℝ) ^ a * B * ∏ i, ‖v i‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

private theorem curveNat_ne_infty (a : ℕ) : ((a : ℕ) : WithTop ℕ∞) ≠ ∞ := by simp

/-- Faà di Bruno's bound along a real curve at a point where both maps are smooth. -/
theorem norm_iteratedFDeriv_comp_le_curve {N M : ℕ} {G : Space N → Space M} {Φ : ℝ → Space N} {x : ℝ} {a : ℕ}
    (hG : ContDiffAt ℝ a G (Φ x)) (hΦ : ContDiffAt ℝ a Φ x) {C B : ℝ}
    (hC : ∀ i ≤ a, ‖iteratedFDeriv ℝ i G (Φ x)‖ ≤ C)
    (hB : ∀ i, 1 ≤ i → i ≤ a → ‖iteratedFDeriv ℝ i Φ x‖ ≤ B ^ i) :
    ‖iteratedFDeriv ℝ a (G ∘ Φ) x‖ ≤ (a.factorial : ℝ) * C * B ^ a := by
  obtain ⟨t, ht, topen, hxt⟩ := _root_.mem_nhds_iff.1 (hG.eventually (curveNat_ne_infty a))
  have near : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ a Φ y ∧ Φ y ∈ t :=
    (hΦ.eventually (curveNat_ne_infty a)).and (hΦ.continuousAt.eventually_mem (topen.mem_nhds hxt))
  obtain ⟨s, hs, sopen, hxs⟩ := _root_.mem_nhds_iff.1 near
  have Gon : ContDiffOn ℝ a G t := fun y hy => (show ContDiffAt ℝ a G y from ht hy).contDiffWithinAt
  have Φon : ContDiffOn ℝ a Φ s := fun y hy => (hs hy).1.contDiffWithinAt
  have maps : MapsTo Φ s t := fun y hy => (hs hy).2
  have fdb := norm_iteratedFDerivWithin_comp_le (g := G) (f := Φ) (n := a)
    (N := ((a : ℕ) : WithTop ℕ∞)) Gon Φon le_rfl topen.uniqueDiffOn sopen.uniqueDiffOn maps hxs
    (C := C) (D := B)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i topen (maps hxs)]
      exact hC i hi)
    (fun i hi1 hi => by
      rw [iteratedFDerivWithin_of_isOpen i sopen hxs]
      exact hB i hi1 hi)
  rwa [iteratedFDerivWithin_of_isOpen a sopen hxs] at fdb

variable {n k q : ℕ}

/-- The scales of the coordinates at a point of a curve: the bound of the ordinary jets, and a power of the free
scale for a free logarithm. -/
def curveScale (n k : ℕ) (size power : ℝ) (z : Space (n + k)) (s : Fin (n + k)) : ℝ :=
  Fin.addCases (motive := fun _ => ℝ) (fun _ => size) (fun l => Real.exp (power * z (Fin.natAdd n l))) s

theorem curveScale_pos {size power : ℝ} (size0 : 0 < size) (z : Space (n + k)) (s : Fin (n + k)) :
    0 < curveScale n k size power z s := by
  refine Fin.addCases (fun j => ?_) (fun l => ?_) s
  · simp only [curveScale, Fin.addCases_left]
    exact size0
  · simp only [curveScale, Fin.addCases_right]
    exact Real.exp_pos _

/-- The coordinates of the iterated derivative of a curve are the iterated derivatives of its coordinates. -/
theorem iteratedDeriv_coordinate {N : ℕ} {γ : ℝ → Space N} {t : ℝ} {a : ℕ} (smooth : ContDiffAt ℝ a γ t)
    (j : Fin N) : iteratedDeriv a γ t j = iteratedDeriv a (fun s => γ s j) t := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j).iteratedFDeriv_comp_left smooth
    (i := a) le_rfl
  have value := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin a => ℝ) ℝ => T fun _ => (1 : ℝ)) h
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply] at value
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  exact value.symm

/-- The weighted derivatives of a function with far jets in the free logarithms are bounded at one point. -/
theorem weighted_word_le {g : Space (n + k) → Space q} {D i : ℕ} {K weight ε size power : ℝ} {z : Space (n + k)}
    (jets : LogJets g D K weight ε z) (size1 : 1 ≤ size) (power0 : 0 ≤ power) (paid : (D : ℝ) * power ≤ weight)
    (big : ∀ l : Fin k, 0 ≤ z (Fin.natAdd n l))
    (ordered : ∀ l r : Fin k, l ≤ r → z (Fin.natAdd n r) ≤ z (Fin.natAdd n l))
    (one : 1 ≤ i) (le : i ≤ D) (word : Fin i → Fin (n + k)) :
    (∏ j, curveScale n k size power z (word j)) *
      ‖iteratedFDeriv ℝ i g z (fun j => Pi.single (word j) (1 : ℝ))‖ ≤ size ^ D * max K ε := by
  classical
  have size0 : 0 ≤ size := zero_le_one.trans size1
  have scaleNonneg : ∀ s, 0 ≤ curveScale n k size power z s := fun s =>
    (curveScale_pos (zero_lt_one.trans_le size1) z s).le
  have total : size ^ i ≤ size ^ D := pow_le_pow_right₀ size1 le
  by_cases free : ∃ l j, word j = Fin.natAdd n l
  · obtain ⟨l, uses, first⟩ : ∃ l : Fin k, (∃ j, word j = Fin.natAdd n l) ∧ ∀ s j, word j = Fin.natAdd n s → l ≤ s := by
      have found : ({l | ∃ j, word j = Fin.natAdd n l} : Set (Fin k)).Nonempty := free
      obtain ⟨l, hl, least⟩ := WellFounded.has_min (wellFounded_lt (α := Fin k)) _ found
      exact ⟨l, hl, fun s j hs => not_lt.mp (least s ⟨j, hs⟩)⟩
    have paidFree := jets.free i one le word l uses first
    change Real.exp (weight * z (Fin.natAdd n l)) * ‖iteratedFDeriv ℝ i g z (fun j => Pi.single (word j) (1 : ℝ))‖ ≤ ε
      at paidFree
    have expOne : 1 ≤ Real.exp (power * z (Fin.natAdd n l)) := Real.one_le_exp (mul_nonneg power0 (big l))
    have factor : ∀ j, curveScale n k size power z (word j) ≤ size * Real.exp (power * z (Fin.natAdd n l)) := by
      intro j
      have key : ∀ s, word j = s → curveScale n k size power z s ≤ size * Real.exp (power * z (Fin.natAdd n l)) := by
        intro s
        refine Fin.addCases (motive := fun s => word j = s →
          curveScale n k size power z s ≤ size * Real.exp (power * z (Fin.natAdd n l))) (fun c _ => ?_) (fun r h => ?_) s
        · simp only [curveScale, Fin.addCases_left]
          nlinarith
        · simp only [curveScale, Fin.addCases_right]
          have lr : l ≤ r := first r j h
          have zle := ordered l r lr
          have e : Real.exp (power * z (Fin.natAdd n r)) ≤ Real.exp (power * z (Fin.natAdd n l)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left zle power0)
          nlinarith [Real.exp_pos (power * z (Fin.natAdd n l))]
      exact key _ rfl
    have product : ∏ j, curveScale n k size power z (word j) ≤
        size ^ i * Real.exp (i * (power * z (Fin.natAdd n l))) := by
      calc ∏ j, curveScale n k size power z (word j) ≤ ∏ _j : Fin i, size * Real.exp (power * z (Fin.natAdd n l)) :=
            Finset.prod_le_prod₀ (fun j _ => scaleNonneg _) fun j _ => factor j
        _ = size ^ i * Real.exp (i * (power * z (Fin.natAdd n l))) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, Real.exp_nat_mul]
    have exponent : Real.exp (i * (power * z (Fin.natAdd n l))) ≤ Real.exp (weight * z (Fin.natAdd n l)) := by
      refine Real.exp_le_exp.mpr ?_
      have ile : (i : ℝ) * power ≤ weight := (mul_le_mul_of_nonneg_right (by exact_mod_cast le) power0).trans paid
      nlinarith [big l]
    calc (∏ j, curveScale n k size power z (word j)) *
          ‖iteratedFDeriv ℝ i g z (fun j => Pi.single (word j) (1 : ℝ))‖
        ≤ size ^ i * Real.exp (weight * z (Fin.natAdd n l)) *
            ‖iteratedFDeriv ℝ i g z (fun j => Pi.single (word j) (1 : ℝ))‖ :=
          mul_le_mul_of_nonneg_right (product.trans (mul_le_mul_of_nonneg_left exponent (pow_nonneg size0 _)))
            (norm_nonneg _)
      _ = size ^ i * (Real.exp (weight * z (Fin.natAdd n l)) *
            ‖iteratedFDeriv ℝ i g z (fun j => Pi.single (word j) (1 : ℝ))‖) := by ring
      _ ≤ size ^ D * max K ε :=
          mul_le_mul total (paidFree.trans (le_max_right _ _)) (by positivity) (pow_nonneg size0 _)
  · simp only [not_exists] at free
    have ordinaryWord : ∀ j, word j ∉ range (Fin.natAdd n : Fin k → Fin (n + k)) := by
      rintro j ⟨l, hl⟩
      exact free l j hl.symm
    have paidOrd := jets.ordinary i one le word ordinaryWord
    change ‖iteratedFDeriv ℝ i g z (fun j => Pi.single (word j) (1 : ℝ))‖ ≤ K at paidOrd
    have factor : ∀ j, curveScale n k size power z (word j) ≤ size := by
      intro j
      have key : ∀ s, word j = s → curveScale n k size power z s ≤ size := by
        intro s
        refine Fin.addCases (motive := fun s => word j = s → curveScale n k size power z s ≤ size)
          (fun c _ => ?_) (fun r h => (free r j h).elim) s
        simp only [curveScale, Fin.addCases_left, le_refl]
      exact key _ rfl
    have product : ∏ j, curveScale n k size power z (word j) ≤ size ^ i := by
      calc ∏ j, curveScale n k size power z (word j) ≤ ∏ _j : Fin i, size :=
            Finset.prod_le_prod₀ (fun j _ => scaleNonneg _) fun j _ => factor j
        _ = size ^ i := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (product.trans total) (paidOrd.trans (le_max_left _ _)) (norm_nonneg _) (pow_nonneg size0 _)

/-- Every derivative of a function with far jets in the free logarithms along a curve whose ordinary jets are
bounded and whose free jets are bounded by a power of the scale is bounded.
Source: `04-calculus.tex:46–77,540–605,825–855`. -/
theorem curve_logJets_le {g : Space (n + k) → Space q} {γ : ℝ → Space (n + k)} {t : ℝ} {D : ℕ}
    {K weight ε size power : ℝ}
    (hg : ContDiffAt ℝ D g (γ t)) (hγ : ContDiffAt ℝ D γ t) (jets : LogJets g D K weight ε (γ t))
    (K0 : 0 ≤ K) (size1 : 1 ≤ size) (power0 : 0 ≤ power) (paid : (D : ℝ) * power ≤ weight)
    (big : ∀ l : Fin k, 0 ≤ γ t (Fin.natAdd n l))
    (ordered : ∀ l r : Fin k, l ≤ r → γ t (Fin.natAdd n r) ≤ γ t (Fin.natAdd n l))
    (ordJets : ∀ a, 1 ≤ a → a ≤ D → ∀ j : Fin n, |iteratedDeriv a (fun s => γ s (Fin.castAdd k j)) t| ≤ size)
    (freeJets : ∀ a, 1 ≤ a → a ≤ D → ∀ l : Fin k,
      |iteratedDeriv a (fun s => γ s (Fin.natAdd n l)) t| ≤ Real.exp (power * γ t (Fin.natAdd n l)))
    {a : ℕ} (le : a ≤ D) :
    ‖iteratedDeriv a (g ∘ γ) t‖ ≤
      (a.factorial : ℝ) * max ‖g (γ t)‖ (((n + k + 1 : ℕ) : ℝ) ^ D * (size ^ D * max K ε)) := by
  classical
  have size0 : 0 ≤ size := zero_le_one.trans size1
  let z := γ t
  let w : Fin (n + k) → ℝ := curveScale n k size power z
  have wpos : ∀ s, 0 < w s := curveScale_pos (zero_lt_one.trans_le size1) z
  let Λ := diagonalEquiv w fun s => (wpos s).ne'
  let G : Space (n + k) → Space q := g ∘ Λ
  let f : ℝ → Space (n + k) := fun s => γ (t + s)
  let Φ : ℝ → Space (n + k) := Λ.symm ∘ f
  have Φ0 : Λ (Φ 0) = z := by
    simp only [Φ, f, Function.comp_apply, add_zero, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have compose : G ∘ Φ = fun s => g (γ (t + s)) := by
    funext s
    simp only [G, Φ, f, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  have shift : ContDiffAt ℝ D f 0 := by
    have h : ContDiffAt ℝ D γ (t + 0) := by rw [add_zero]; exact hγ
    exact h.comp 0 (contDiffAt_const.add contDiffAt_id)
  have hΦ : ContDiffAt ℝ D Φ 0 := Λ.symm.contDiff.contDiffAt.comp 0 shift
  have hG : ContDiffAt ℝ D G (Φ 0) := by
    have h : ContDiffAt ℝ D g (Λ (Φ 0)) := by rw [Φ0]; exact hg
    exact h.comp (Φ 0) Λ.contDiff.contDiffAt
  -- the derivatives of the function in the rescaled coordinates
  let B : ℝ := size ^ D * max K ε
  have B0 : 0 ≤ B := mul_nonneg (pow_nonneg size0 _) (le_max_of_le_left K0)
  let Nk : ℝ := ((n + k + 1 : ℕ) : ℝ)
  have Nk1 : 1 ≤ Nk := by
    have : (1 : ℕ) ≤ n + k + 1 := Nat.le_add_left 1 (n + k)
    show (1 : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ)
    exact_mod_cast this
  let C : ℝ := max ‖g z‖ (Nk ^ D * B)
  have scale (s : Fin (n + k)) : (Λ : Space (n + k) → Space (n + k)) (Pi.single s (1 : ℝ)) =
      w s • (Pi.single s (1 : ℝ) : Space (n + k)) := by
    funext j
    change w j * (Pi.single s (1 : ℝ) : Space (n + k)) j = w s * (Pi.single s (1 : ℝ) : Space (n + k)) j
    by_cases h : j = s
    · subst h
      rfl
    · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]
  have hC : ∀ i ≤ a, ‖iteratedFDeriv ℝ i G (Φ 0)‖ ≤ C := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | pos
    · rw [norm_iteratedFDeriv_zero]
      change ‖g (Λ (Φ 0))‖ ≤ C
      rw [Φ0]
      exact le_max_left _ _
    · have deriv : iteratedFDeriv ℝ i G (Φ 0) =
          (iteratedFDeriv ℝ i g z).compContinuousLinearMap fun _ => (Λ : Space (n + k) →L[ℝ] Space (n + k)) := by
        have h := Λ.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ (mem_univ (Λ (Φ 0))) i
        rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, Φ0] at h
        exact h
      rw [deriv]
      refine (norm_multilinear_le_of_basis _ B0 fun word => ?_).trans ?_
      · rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
        have values : (fun j => (Λ : Space (n + k) →L[ℝ] Space (n + k)) (Pi.single (word j) (1 : ℝ))) =
            fun j => w (word j) • (Pi.single (word j) (1 : ℝ) : Space (n + k)) := funext fun j => scale (word j)
        rw [values, ContinuousMultilinearMap.map_smul_univ, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Finset.prod_pos fun j _ => wpos (word j))]
        exact weighted_word_le jets size1 power0 paid big ordered pos (hi.trans le) word
      · have base : ((n + k : ℕ) : ℝ) ^ i ≤ Nk ^ D := by
          calc ((n + k : ℕ) : ℝ) ^ i ≤ Nk ^ i :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (by dsimp only [Nk]; push_cast; linarith) i
            _ ≤ Nk ^ D := pow_le_pow_right₀ Nk1 (hi.trans le)
        exact (mul_le_mul_of_nonneg_right base B0).trans (le_max_right _ _)
  -- the derivatives of the rescaled curve
  have hB : ∀ i, 1 ≤ i → i ≤ a → ‖iteratedFDeriv ℝ i Φ 0‖ ≤ 1 ^ i := by
    intro i one hi
    rw [one_pow, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have left : iteratedDeriv i Φ 0 = Λ.symm (iteratedDeriv i f 0) := by
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
      change (iteratedFDeriv ℝ i (Λ.symm ∘ f) 0) _ = _
      rw [Λ.symm.iteratedFDeriv_comp_left]
      rfl
    have shifted : iteratedDeriv i f 0 = iteratedDeriv i γ t := by
      have h := congrFun (iteratedDeriv_comp_const_add i γ t) 0
      simp only [add_zero] at h
      exact h
    rw [left, shifted]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun s => ?_
    rw [diagonalEquiv_symm_apply, iteratedDeriv_coordinate (hγ.of_le (by exact_mod_cast hi.trans le)) s,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (wpos s)]
    refine (inv_mul_le_one₀ (wpos s)).mpr ?_
    have key : ∀ r, s = r → |iteratedDeriv i (fun v => γ v r) t| ≤ w r := by
      intro r
      refine Fin.addCases (motive := fun r => s = r → |iteratedDeriv i (fun v => γ v r) t| ≤ w r)
        (fun j _ => ?_) (fun l _ => ?_) r
      · change _ ≤ curveScale n k size power z (Fin.castAdd k j)
        simp only [curveScale, Fin.addCases_left]
        exact ordJets i one (hi.trans le) j
      · change _ ≤ curveScale n k size power z (Fin.natAdd n l)
        simp only [curveScale, Fin.addCases_right]
        exact freeJets i one (hi.trans le) l
    exact key s rfl
  have bound := norm_iteratedFDeriv_comp_le_curve (hG.of_le (by exact_mod_cast le))
    (hΦ.of_le (by exact_mod_cast le)) hC hB
  rw [one_pow, mul_one, compose, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at bound
  have same : iteratedDeriv a (fun s => g (γ (t + s))) 0 = iteratedDeriv a (g ∘ γ) t := by
    have h := congrFun (iteratedDeriv_comp_const_add a (g ∘ γ) t) 0
    simp only [add_zero, Function.comp_apply] at h
    exact h
  rw [same] at bound
  exact bound

#print axioms curve_logJets_le

end Hilbert16.CleanRoom
