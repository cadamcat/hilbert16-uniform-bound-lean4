import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.Affine
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Level
import Hilbert16.SetCells.Reduced.Partitions
import Hilbert16.SetCells.Reduced.RSets
import Hilbert16.SetCells.Reduced.TwoCenters
import Hilbert16.SetCells.Reduced.Writing
import Hilbert16.SetCells.Reduced.WritingOps
/-!
# Powers of the distance to a center as a new last coordinate

On one side of the graph of a reduced center `θ₀`, the substitution
`u = (|y − θ₀| / a) ^ s` with a positive reduced `a` and a nonzero rational `s`
is a fiberwise monotone bijection onto `u > 0`. Sign-defined sets and
functions reduced on a set are preserved: cylinder boundaries transform by
the inverse power, and the distance of `u` to a reduced center factors, on
finitely many regions, as a monomial in the distance of `y` to a new center
times an analytic unit of new bounded monomial arguments (property 7 of
Lion–Rolin).
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

variable {n : ℕ}

/-- The fiberwise power map `(x, y) ↦ (x, (|y − θ₀ x| / a x) ^ s)`. -/
noncomputable def powMap (θ₀ a : Space n → ℝ) (s : ℚ) (z : Space (n + 1)) : Space (n + 1) :=
  Fin.snoc (Fin.init z) ((dist₁ θ₀ z / a (Fin.init z)) ^ (s : ℝ))

@[simp] theorem powMap_init (θ₀ a : Space n → ℝ) (s : ℚ) (z : Space (n + 1)) :
    Fin.init (powMap θ₀ a s z) = Fin.init z := by
  simp [powMap]

@[simp] theorem powMap_last (θ₀ a : Space n → ℝ) (s : ℚ) (z : Space (n + 1)) :
    powMap θ₀ a s z (Fin.last n) = (dist₁ θ₀ z / a (Fin.init z)) ^ (s : ℝ) := by
  simp [powMap]

theorem powMap_last_pos {θ₀ a : Space n → ℝ} (hapos : ∀ x, 0 < a x) (s : ℚ) {side : Bool}
    {z : Space (n + 1)} (hz : z ∈ sideSet θ₀ side) : 0 < powMap θ₀ a s z (Fin.last n) := by
  rw [powMap_last]
  refine Real.rpow_pos_of_pos (div_pos ?_ (hapos _)) _
  have : z (Fin.last n) ≠ θ₀ (Fin.init z) := by
    cases side
    · simp only [sideSet] at hz; exact hz.ne
    · simp only [sideSet] at hz; exact hz.ne'
  exact abs_pos.mpr (sub_ne_zero.mpr this)

/-! ### Trichotomies -/

theorem trich_eq_zero_iff {a b : ℝ} : trich a b = 0 ↔ a < b := by
  unfold trich
  split_ifs with h1 h2
  · simp only [true_iff]; exact h1
  · simp only [Fin.reduceEq, false_iff]; exact h1
  · simp only [Fin.reduceEq, false_iff]; exact h1

theorem trich_eq_one_iff {a b : ℝ} : trich a b = 1 ↔ a = b := by
  unfold trich
  split_ifs with h1 h2
  · simp only [Fin.reduceEq, false_iff]; exact h1.ne
  · simp only [true_iff]; exact h2
  · simp only [Fin.reduceEq, false_iff]; exact h2

theorem trich_eq_two_iff {a b : ℝ} : trich a b = 2 ↔ b < a := by
  unfold trich
  split_ifs with h1 h2
  · simp only [Fin.reduceEq, false_iff, not_lt]; exact h1.le
  · simp only [Fin.reduceEq, false_iff, not_lt]; exact h2.le
  · simp only [true_iff]; exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)

theorem trich_eq_of_iff {a b a' b' : ℝ} (h₁ : a < b ↔ a' < b') (h₂ : b < a ↔ b' < a') :
    trich a b = trich a' b' := by
  rcases lt_trichotomy a b with h | h | h
  · rw [trich_eq_zero_iff.mpr h, trich_eq_zero_iff.mpr (h₁.mp h)]
  · have k : ¬ a' < b' := fun k => (h₁.mpr k).ne h
    have k' : ¬ b' < a' := fun k' => (h₂.mpr k').ne' h
    rw [trich_eq_one_iff.mpr h, trich_eq_one_iff.mpr (le_antisymm (not_lt.mp k') (not_lt.mp k))]
  · rw [trich_eq_two_iff.mpr h, trich_eq_two_iff.mpr (h₂.mp h)]

theorem trich_eq_rev_of_iff {a b a' b' : ℝ} (h₁ : a < b ↔ b' < a') (h₂ : b < a ↔ a' < b') :
    trich a b = Fin.rev (trich a' b') := by
  rcases lt_trichotomy a b with h | h | h
  · rw [trich_eq_zero_iff.mpr h, trich_eq_two_iff.mpr (h₁.mp h)]; rfl
  · have k : ¬ a' < b' := fun k => (h₂.mpr k).ne' h
    have k' : ¬ b' < a' := fun k' => (h₁.mpr k').ne h
    rw [trich_eq_one_iff.mpr h, trich_eq_one_iff.mpr (le_antisymm (not_lt.mp k') (not_lt.mp k))]
    rfl
  · rw [trich_eq_two_iff.mpr h, trich_eq_zero_iff.mpr (h₂.mp h)]; rfl

/-- Comparing a power `(d / a) ^ s` with a positive `φ` is comparing `d` with
`a φ ^ (1 / s)`, in the same order for `s > 0` and in the reverse order for `s < 0`. -/
theorem trich_rpow {d a φ s : ℝ} (hd : 0 < d) (ha : 0 < a) (hφ : 0 < φ) (hs : s ≠ 0) :
    trich ((d / a) ^ s) φ =
      if 0 < s then trich d (a * φ ^ s⁻¹) else Fin.rev (trich d (a * φ ^ s⁻¹)) := by
  have hψ : 0 < φ ^ s⁻¹ := Real.rpow_pos_of_pos hφ _
  have hφeq : φ = (φ ^ s⁻¹) ^ s := (Real.rpow_inv_rpow hφ.le hs).symm
  have hda : 0 < d / a := div_pos hd ha
  have e1 : d / a < φ ^ s⁻¹ ↔ d < a * φ ^ s⁻¹ := by rw [div_lt_iff₀ ha, mul_comm]
  have e2 : φ ^ s⁻¹ < d / a ↔ a * φ ^ s⁻¹ < d := by rw [lt_div_iff₀ ha, mul_comm]
  split_ifs with h
  · refine trich_eq_of_iff ?_ ?_
    · conv_lhs => rw [hφeq]
      rw [Real.rpow_lt_rpow_iff hda.le hψ.le h, e1]
    · conv_lhs => rw [hφeq]
      rw [Real.rpow_lt_rpow_iff hψ.le hda.le h, e2]
  · have h' : s < 0 := lt_of_le_of_ne (not_lt.mp h) hs
    refine trich_eq_rev_of_iff ?_ ?_
    · conv_lhs => rw [hφeq]
      rw [Real.rpow_lt_rpow_iff_of_neg hda hψ h', e2]
    · conv_lhs => rw [hφeq]
      rw [Real.rpow_lt_rpow_iff_of_neg hψ hda h', e1]

theorem dist_of_side {θ : Space n → ℝ} {s : Bool} {z : Space (n + 1)} (h : z ∈ sideSet θ s) :
    dist₁ θ z = bsign s * (z (Fin.last n) - θ (Fin.init z)) := by
  rw [(side_sign h).1, ← mul_assoc, bsign_sq, one_mul]

theorem dist_pos_of_side {θ : Space n → ℝ} {s : Bool} {z : Space (n + 1)} (h : z ∈ sideSet θ s) :
    0 < dist₁ θ z :=
  abs_pos.mpr (sub_ne_zero.mpr (side_sign h).2)

section

variable (hB : ReducedAlgebra (R n))
include hB

theorem rset_sideSet {θ : Space n → ℝ} (hθ : R n θ) (s : Bool) : RSet (R (n + 1)) (sideSet θ s) := by
  cases s
  · simpa [sideSet] using rset_succ_last_lt hB hθ
  · simpa [sideSet] using rset_succ_lt_last hB hθ

theorem rset_side_dist_lt {θ g : Space n → ℝ} (hθ : R n θ) (hg : R n g) (s : Bool) :
    RSet (R (n + 1)) (sideSet θ s ∩ {z | dist₁ θ z < g (Fin.init z)}) := by
  cases s
  · refine ((rset_sideSet hB hθ false).inter (rset_succ_lt_last hB (hB.sub hθ hg))).congr ?_
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [dist_of_side h1]; simp [bsign]; linarith
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [dist_of_side h1] at h2; simp [bsign] at h2; linarith
  · refine ((rset_sideSet hB hθ true).inter (rset_succ_last_lt hB (hB.add _ _ hθ hg))).congr ?_
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [dist_of_side h1]; simp [bsign]; linarith
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [dist_of_side h1] at h2; simp [bsign] at h2; linarith

theorem rset_side_dist_eq {θ g : Space n → ℝ} (hθ : R n θ) (hg : R n g) (s : Bool) :
    RSet (R (n + 1)) (sideSet θ s ∩ {z | dist₁ θ z = g (Fin.init z)}) := by
  cases s
  · refine ((rset_sideSet hB hθ false).inter (rset_succ_last_eq hB (hB.sub hθ hg))).congr ?_
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [dist_of_side h1]; simp [bsign]; linarith
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [dist_of_side h1] at h2; simp [bsign] at h2; linarith
  · refine ((rset_sideSet hB hθ true).inter (rset_succ_last_eq hB (hB.add _ _ hθ hg))).congr ?_
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [dist_of_side h1]; simp [bsign]; linarith
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [dist_of_side h1] at h2; simp [bsign] at h2; linarith

theorem rset_side_dist_trich {θ g : Space n → ℝ} (hθ : R n θ) (hg : R n g) (s : Bool)
    (t : Fin 3) :
    RSet (R (n + 1)) (sideSet θ s ∩ {z | trich (dist₁ θ z) (g (Fin.init z)) = t}) := by
  have h0 := rset_side_dist_lt hB hθ hg s
  have h1 := rset_side_dist_eq hB hθ hg s
  fin_cases t
  · refine h0.congr ?_
    ext z; simp only [mem_inter_iff, mem_ofPred_eq, Fin.zero_eta, trich_eq_zero_iff]
  · refine h1.congr ?_
    ext z; simp only [mem_inter_iff, mem_ofPred_eq, Fin.mk_one, trich_eq_one_iff]
  · refine ((rset_sideSet hB hθ s).diff (h0.union h1)).congr ?_
    ext z
    simp only [mem_diff, mem_inter_iff, mem_union, mem_ofPred_eq, not_or, not_and]
    show _ ↔ _ ∧ trich _ _ = 2
    rw [trich_eq_two_iff]
    constructor
    · rintro ⟨hz, h0, h1⟩
      exact ⟨hz, lt_of_le_of_ne (not_lt.mp (h0 hz)) (Ne.symm (h1 hz))⟩
    · rintro ⟨hz, h⟩
      exact ⟨hz, fun _ => not_lt.mpr h.le, fun _ => h.ne'⟩

theorem rset_prop (p : Prop) : RSet (R (n + 1)) {_z : Space (n + 1) | p} := by
  by_cases hp : p
  · exact RSet.univ'.congr (by ext; simp [hp])
  · exact RSet.empty'.congr (by ext; simp [hp])

/-- On one side of the center, the trichotomy of the power coordinate against a
reduced function is sign-defined. -/
theorem rset_side_pow_trich {θ₀ a φ : Space n → ℝ} (hθ₀ : R n θ₀) (ha : R n a)
    (hapos : ∀ x, 0 < a x) {s : ℚ} (hs : s ≠ 0) (side : Bool) (hφ : R n φ) (t : Fin 3) :
    RSet (R (n + 1)) (sideSet θ₀ side ∩
      {z | trich ((dist₁ θ₀ z / a (Fin.init z)) ^ (s : ℝ)) (φ (Fin.init z)) = t}) := by
  classical
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  obtain ⟨φp, hφp, hφppos, hφpeq⟩ := hB.exists_pos_modify hφ
  have hg : R n (fun x => a x * φp x ^ (((s⁻¹ : ℚ)) : ℝ)) :=
    hB.mul _ _ ha (hB.rpow _ hφp hφppos _)
  let t' : Fin 3 := if 0 < (s : ℝ) then t else Fin.rev t
  have hA := ((rset_sideSet hB hθ₀ side).inter (rset_succ_base hB (RSet.le hB hφ (hB.const 0)))).inter
    (rset_prop hB (t = 2))
  have hC := (rset_side_dist_trich hB hθ₀ hg side t').inter (rset_succ_base hB (RSet.pos hφ))
  refine (hA.union hC).congr ?_
  ext z
  simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro (⟨⟨hz, hφz⟩, rfl⟩ | ⟨⟨hz, htr⟩, hφz⟩)
    · refine ⟨hz, trich_eq_two_iff.mpr (lt_of_le_of_lt hφz ?_)⟩
      exact Real.rpow_pos_of_pos (div_pos (dist_pos_of_side hz) (hapos _)) _
    · refine ⟨hz, ?_⟩
      rw [trich_rpow (dist_pos_of_side hz) (hapos _) hφz hs']
      have hpe := hφpeq _ hφz
      simp only [Rat.cast_inv] at htr
      rw [hpe] at htr
      split_ifs with h
      · simpa [t', h] using htr
      · simp only [t', h, ite_false] at htr
        rw [htr, Fin.rev_rev]
  · rintro ⟨hz, htr⟩
    rcases le_or_gt (φ (Fin.init z)) 0 with hφz | hφz
    · refine Or.inl ⟨⟨hz, hφz⟩, ?_⟩
      rw [← htr]
      exact trich_eq_two_iff.mpr (lt_of_le_of_lt hφz
        (Real.rpow_pos_of_pos (div_pos (dist_pos_of_side hz) (hapos _)) _))
    · refine Or.inr ⟨⟨hz, ?_⟩, hφz⟩
      rw [trich_rpow (dist_pos_of_side hz) (hapos _) hφz hs'] at htr
      have hpe := hφpeq _ hφz
      simp only [Rat.cast_inv]
      rw [hpe]
      split_ifs at htr with h
      · simpa [t', h] using htr
      · simp only [t', h, ite_false]
        rw [← htr, Fin.rev_rev]

/-- Preimages of sign-defined sets under a power map, on one side of the
center, are sign-defined.
Source: refs/lion-rolin-1997-aif-1583.txt:355–368 (propriété 7). -/
theorem rset_powMap_preimage {θ₀ a : Space n → ℝ} (hθ₀ : R n θ₀) (ha : R n a)
    (hapos : ∀ x, 0 < a x) {s : ℚ} (hs : s ≠ 0) (side : Bool)
    {T : Set (Space (n + 1))} (hT : RSet (R (n + 1)) T) :
    RSet (R (n + 1)) (sideSet θ₀ side ∩ powMap θ₀ a s ⁻¹' T) := by
  classical
  obtain ⟨m, D, hD, rfl⟩ := exists_rcyl_union hB hT
  have hpiece (j : Fin m) : RSet (R (n + 1)) (sideSet θ₀ side ∩ powMap θ₀ a s ⁻¹' D j) := by
    obtain ⟨B, φ, ψ, R', hBs, hφ, hψ, hDj⟩ := rcyl_repr hB (hD j)
    have hU : ∀ t₁ t₂ : Fin 3, RSet (R (n + 1)) (((sideSet θ₀ side ∩
        {z | trich ((dist₁ θ₀ z / a (Fin.init z)) ^ (s : ℝ)) (φ (Fin.init z)) = t₁}) ∩
        (sideSet θ₀ side ∩
        {z | trich ((dist₁ θ₀ z / a (Fin.init z)) ^ (s : ℝ)) (ψ (Fin.init z)) = t₂})) ∩
        ({z : Space (n + 1) | Fin.init z ∈ B} ∩ {_z | R' t₁ t₂})) := fun t₁ t₂ =>
      ((rset_side_pow_trich hB hθ₀ ha hapos hs side hφ t₁).inter
        (rset_side_pow_trich hB hθ₀ ha hapos hs side hψ t₂)).inter
        ((rset_succ_base hB hBs).inter (rset_prop hB _))
    refine (RSet.iUnion fun t₁ => RSet.iUnion fun t₂ => hU t₁ t₂).congr ?_
    rw [hDj]
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_preimage, powMap_init, powMap_last]
    constructor
    · rintro ⟨t₁, t₂, ⟨⟨hz, h1⟩, -, h2⟩, hB', hR⟩
      exact ⟨hz, hB', by rw [h1, h2]; exact hR⟩
    · rintro ⟨hz, hB', hR⟩
      exact ⟨_, _, ⟨⟨hz, rfl⟩, hz, rfl⟩, hB', hR⟩
  refine (RSet.iUnion hpiece).congr ?_
  ext z
  simp only [mem_iUnion, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨j, h1, h2⟩; exact ⟨h1, j, h2⟩
  · rintro ⟨h1, j, h2⟩; exact ⟨j, h1, h2⟩

/-- Images of sign-defined sets on one side of the center under a power map are
sign-defined: they are preimages under the inverse map
`u ↦ θ₀ ± a u ^ (1 / s)` on `u > 0`.
Source: refs/lion-rolin-1997-aif-1583.txt:355–368 (propriété 7). -/
theorem rset_powMap_image {θ₀ a : Space n → ℝ} (hθ₀ : R n θ₀) (ha : R n a)
    (hapos : ∀ x, 0 < a x) {s : ℚ} (hs : s ≠ 0) {side : Bool}
    {S : Set (Space (n + 1))} (hS : RSet (R (n + 1)) S) (hside : S ⊆ sideSet θ₀ side) :
    RSet (R (n + 1)) (powMap θ₀ a s '' S) := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have ht : R n (fun x => bsign side * a x) := hB.mul _ _ (hB.const _) ha
  have ht0 : ∀ x, bsign side * a x ≠ 0 := fun x =>
    mul_ne_zero (by cases side <;> simp [bsign]) (hapos x).ne'
  have h := rset_powMap_preimage hB (hB.const 0) (hB.const 1) (fun _ => one_pos)
    (inv_ne_zero hs) true (rset_affMap_preimage hB hθ₀ ht ht0 hS)
  refine h.congr ?_
  ext w
  simp only [mem_inter_iff, mem_preimage, mem_image]
  constructor
  · rintro ⟨hw, hwS⟩
    have hu : 0 < w (Fin.last n) := by simpa [sideSet] using hw
    refine ⟨_, hwS, ?_⟩
    have hz := hside hwS
    have hlast : (affMap θ₀ (fun x => bsign side * a x)
        (powMap (fun _ => 0) (fun _ => 1) s⁻¹ w)) (Fin.last n) - θ₀ (Fin.init w) =
        bsign side * a (Fin.init w) * w (Fin.last n) ^ ((s⁻¹ : ℚ) : ℝ) := by
      simp [dist₁, abs_of_pos hu]
    have hd : dist₁ θ₀ (affMap θ₀ (fun x => bsign side * a x)
        (powMap (fun _ => 0) (fun _ => 1) s⁻¹ w)) =
        a (Fin.init w) * w (Fin.last n) ^ ((s⁻¹ : ℚ) : ℝ) := by
      unfold dist₁
      rw [affMap_init, powMap_init, hlast, abs_mul, abs_mul, bsign_abs, one_mul,
        abs_of_pos (hapos _), abs_of_pos (Real.rpow_pos_of_pos hu _)]
    refine funext fun j => ?_
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [powMap_last, hd, affMap_init, powMap_init, mul_div_cancel_left₀ _ (hapos _).ne',
        Rat.cast_inv, Real.rpow_inv_rpow hu.le hs']
    · simp [powMap, affMap, Fin.init]
  · rintro ⟨z, hzS, rfl⟩
    have hz := hside hzS
    refine ⟨?_, ?_⟩
    · simp only [sideSet, ite_true, mem_ofPred_eq]
      exact powMap_last_pos hapos s hz
    · convert hzS using 1
      have hd := dist_pos_of_side hz
      refine funext fun j => ?_
      refine Fin.lastCases ?_ (fun i => ?_) j
      · have hp := powMap_last_pos hapos s hz
        have hdz : dist₁ (fun _ => (0 : ℝ)) (powMap θ₀ a s z) =
            (dist₁ θ₀ z / a (Fin.init z)) ^ (s : ℝ) := by
          have e : dist₁ (fun _ => (0 : ℝ)) (powMap θ₀ a s z) =
              |powMap θ₀ a s z (Fin.last n)| := by simp [dist₁]
          rw [e, abs_of_pos hp, powMap_last]
        simp only [affMap_last, powMap_init]
        rw [powMap_last, hdz, div_one, Rat.cast_inv, Real.rpow_rpow_inv (div_pos hd (hapos _)).le hs',
          mul_assoc, mul_div_cancel₀ _ (hapos _).ne']
        have := (side_sign hz).1
        linarith
      · simp [powMap, affMap, Fin.init]

end

end Hilbert16.SetCells.Reduced
