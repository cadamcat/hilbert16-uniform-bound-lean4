import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Level
import Hilbert16.SetCells.Reduced.Pullback
import Hilbert16.SetCells.Reduced.RSets
import Hilbert16.SetCells.Reduced.Recenter
import Hilbert16.SetCells.Reduced.Writing
import Hilbert16.SetCells.Reduced.WritingOps
/-!
# Two centers

For two reduced centers `θ₁, θ₂` with `δ = |θ₁ − θ₂|`, the next space is
covered by finitely many sets defined by signs of reduced functions on each
of which one of the following holds:

* the last coordinate equals `θ₁` or `θ₂` (a graph);
* `θ₁ = θ₂` and the last coordinate differs from `θ₁`;
* `|y − θ₁| ≤ δ/2`, `y ≠ θ₁`: `|y − θ₂| = δ (1 ± |y − θ₁|/δ)`, center `θ₁`;
* `|y − θ₁| > δ/2`, `|y − θ₂| ≥ δ/2`: `|y − θ₂| = |y − θ₁| (±1 ± δ/|y − θ₁|)`
  with the unit at least `1/3`, center `θ₁`;
* `|y − θ₂| < δ/2`, `y ≠ θ₂`: symmetric, center `θ₂`.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

variable {n : ℕ}

/-- The real sign attached to a boolean. -/
def bsign (s : Bool) : ℝ := if s then 1 else -1

theorem bsign_sq (s : Bool) : bsign s * bsign s = 1 := by cases s <;> simp [bsign]

theorem bsign_abs (s : Bool) : |bsign s| = 1 := by cases s <;> simp [bsign]

/-- `t = bsign s * |t|` when `t` has the sign `s`. -/
theorem eq_bsign_mul_abs {t : ℝ} {s : Bool} (h : if s then 0 < t else t < 0) :
    t = bsign s * |t| := by
  cases s
  · simp only [Bool.false_eq_true, ite_false] at h
    simp [bsign, abs_of_neg h]
  · simp only [ite_true] at h
    simp [bsign, abs_of_pos h]

/-- Near the first center. -/
theorem abs_near {ε₀ ε₁ a b : ℝ} (h₀ : |ε₀| = 1) (h₁ : |ε₁| = 1) (h₀₀ : ε₀ * ε₀ = 1)
    (hb : 0 < b) (ha : 0 ≤ a) (hab : a ≤ b / 2) :
    |ε₁ * a + ε₀ * b| = b * (1 + ε₀ * ε₁ * (b⁻¹ * a)) := by
  have hε : |ε₀ * ε₁| = 1 := by rw [abs_mul, h₀, h₁, one_mul]
  have key : ε₁ * a + ε₀ * b = ε₀ * (b + ε₀ * ε₁ * a) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, h₀₀, one_mul]; ring
  have hpos : 0 < b + ε₀ * ε₁ * a := by
    have : -(ε₀ * ε₁ * a) ≤ a := by
      calc -(ε₀ * ε₁ * a) ≤ |ε₀ * ε₁ * a| := neg_le_abs _
        _ = a := by rw [abs_mul, hε, one_mul, abs_of_nonneg ha]
    linarith
  rw [key, abs_mul, h₀, one_mul, abs_of_pos hpos]
  field_simp

/-- Away from both centers. -/
theorem abs_far {ε₀ ε₁ ε₃ a b t : ℝ} (h₁₁ : ε₁ * ε₁ = 1) (h₃ : t = ε₃ * |t|)
    (h₃₃ : ε₃ * ε₃ = 1) (ha : 0 < a) (ht : t = ε₁ * a + ε₀ * b) :
    |t| = 1 * a ^ (1 : ℝ) * (ε₁ * ε₃ + ε₃ * ε₀ * (b * a ^ (-1 : ℝ))) := by
  rw [Real.rpow_one, Real.rpow_neg_one, one_mul]
  have : |t| = ε₃ * t := by
    calc |t| = ε₃ * ε₃ * |t| := by rw [h₃₃, one_mul]
      _ = ε₃ * t := by rw [mul_assoc, ← h₃]
  rw [this, ht]
  field_simp

section Regions

variable (θ₁ θ₂ : Space n → ℝ)

/-- The sign of `y − θ` on a point. -/
def sideSet (θ : Space n → ℝ) (s : Bool) : Set (Space (n + 1)) :=
  if s then {z | θ (Fin.init z) < z (Fin.last n)} else {z | z (Fin.last n) < θ (Fin.init z)}

/-- The sign of `θ₁ − θ₂` at the base point. -/
def baseSide (s : Bool) : Set (Space (n + 1)) :=
  if s then {z | θ₂ (Fin.init z) < θ₁ (Fin.init z)} else {z | θ₁ (Fin.init z) < θ₂ (Fin.init z)}

/-- `|y − θ| ≤ δ/2` for `δ = |θ₁ − θ₂|`. -/
def nearSet (θ : Space n → ℝ) : Set (Space (n + 1)) :=
  {z | |z (Fin.last n) - θ (Fin.init z)| ≤ |θ₁ (Fin.init z) - θ₂ (Fin.init z)| / 2}

end Regions

/-- The kinds of regions for two centers. -/
abbrev RegionKind := Unit ⊕ Unit ⊕ Unit ⊕ (Bool × Bool) ⊕ (Bool × Bool × Bool) ⊕ (Bool × Bool)

section Regions2

variable (θ₁ θ₂ : Space n → ℝ)

/-- The regions for two centers. -/
def region : RegionKind → Set (Space (n + 1))
  | Sum.inl _ => {z | z (Fin.last n) = θ₁ (Fin.init z)}
  | Sum.inr (Sum.inl _) => {z | z (Fin.last n) = θ₂ (Fin.init z)}
  | Sum.inr (Sum.inr (Sum.inl _)) =>
      {z | θ₁ (Fin.init z) = θ₂ (Fin.init z) ∧ z (Fin.last n) ≠ θ₁ (Fin.init z)}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (s₀, s₁)))) =>
      baseSide θ₁ θ₂ s₀ ∩ sideSet θ₁ s₁ ∩ nearSet θ₁ θ₂ θ₁
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s₀, s₁, s₃))))) =>
      baseSide θ₁ θ₂ s₀ ∩ sideSet θ₁ s₁ ∩ sideSet θ₂ s₃ ∩ (nearSet θ₁ θ₂ θ₁)ᶜ ∩
        {z | |θ₁ (Fin.init z) - θ₂ (Fin.init z)| / 2 ≤ |z (Fin.last n) - θ₂ (Fin.init z)|}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s₀, s₃))))) =>
      baseSide θ₁ θ₂ s₀ ∩ sideSet θ₂ s₃ ∩
        {z | |z (Fin.last n) - θ₂ (Fin.init z)| < |θ₁ (Fin.init z) - θ₂ (Fin.init z)| / 2}

theorem side_mem (θ : Space n → ℝ) {z : Space (n + 1)} (h : z (Fin.last n) ≠ θ (Fin.init z)) :
    ∃ s, z ∈ sideSet θ s := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨false, by simpa [sideSet] using h⟩
  · exact ⟨true, by simpa [sideSet] using h⟩

theorem base_mem {z : Space (n + 1)} (h : θ₁ (Fin.init z) ≠ θ₂ (Fin.init z)) :
    ∃ s, z ∈ baseSide θ₁ θ₂ s := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨false, by simpa [baseSide] using h⟩
  · exact ⟨true, by simpa [baseSide] using h⟩

/-- The regions cover the space. -/
theorem exists_region (z : Space (n + 1)) : ∃ κ, z ∈ region θ₁ θ₂ κ := by
  by_cases h1 : z (Fin.last n) = θ₁ (Fin.init z)
  · exact ⟨Sum.inl (), h1⟩
  by_cases h2 : z (Fin.last n) = θ₂ (Fin.init z)
  · exact ⟨Sum.inr (Sum.inl ()), h2⟩
  by_cases h12 : θ₁ (Fin.init z) = θ₂ (Fin.init z)
  · exact ⟨Sum.inr (Sum.inr (Sum.inl ())), h12, h1⟩
  obtain ⟨s₀, hs₀⟩ := base_mem θ₁ θ₂ h12
  obtain ⟨s₁, hs₁⟩ := side_mem θ₁ h1
  obtain ⟨s₃, hs₃⟩ := side_mem θ₂ h2
  by_cases hn : z ∈ nearSet θ₁ θ₂ θ₁
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl (s₀, s₁)))), ⟨hs₀, hs₁⟩, hn⟩
  by_cases hn2 : |z (Fin.last n) - θ₂ (Fin.init z)| < |θ₁ (Fin.init z) - θ₂ (Fin.init z)| / 2
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s₀, s₃))))), ⟨hs₀, hs₃⟩, hn2⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s₀, s₁, s₃))))),
      ⟨⟨⟨hs₀, hs₁⟩, hs₃⟩, hn⟩, not_lt.mp hn2⟩

end Regions2

section Sets

variable (hB : ReducedAlgebra (R n))
include hB

theorem rset_succ_base {B : Set (Space n)} (hBs : RSet (R n) B) :
    RSet (R (n + 1)) {z : Space (n + 1) | Fin.init z ∈ B} := by
  obtain ⟨k, g, hg, Q, rfl⟩ := hBs
  exact ⟨k, fun i z => g i (Fin.init z), fun i => R_succ_lift hB (hg i), Q, rfl⟩

theorem rset_succ_lt_last {φ : Space n → ℝ} (hφ : R n φ) :
    RSet (R (n + 1)) {z : Space (n + 1) | φ (Fin.init z) < z (Fin.last n)} :=
  (RSet.pos (R_succ_last_sub hB hφ)).congr (by ext; simp [sub_pos])

theorem rset_succ_last_lt {φ : Space n → ℝ} (hφ : R n φ) :
    RSet (R (n + 1)) {z : Space (n + 1) | z (Fin.last n) < φ (Fin.init z)} :=
  (RSet.neg (R_succ_last_sub hB hφ)).congr (by ext; simp [sub_neg])

theorem rset_succ_last_eq {φ : Space n → ℝ} (hφ : R n φ) :
    RSet (R (n + 1)) {z : Space (n + 1) | z (Fin.last n) = φ (Fin.init z)} :=
  (RSet.zero (R_succ_last_sub hB hφ)).congr (by ext; simp [sub_eq_zero])

theorem rset_succ_abs_le {θ φ : Space n → ℝ} (hθ : R n θ) (hφ : R n φ) :
    RSet (R (n + 1)) {z : Space (n + 1) | |z (Fin.last n) - θ (Fin.init z)| ≤ φ (Fin.init z)} := by
  have h1 := (rset_succ_lt_last hB (hB.add _ _ hθ hφ)).compl
  have h2 := (rset_succ_last_lt hB (hB.sub hθ hφ)).compl
  refine (h1.inter h2).congr ?_
  ext z
  simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_lt, abs_le]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

theorem rset_succ_abs_lt {θ φ : Space n → ℝ} (hθ : R n θ) (hφ : R n φ) :
    RSet (R (n + 1)) {z : Space (n + 1) | |z (Fin.last n) - θ (Fin.init z)| < φ (Fin.init z)} := by
  have h1 := rset_succ_last_lt hB (hB.add _ _ hθ hφ)
  have h2 := rset_succ_lt_last hB (hB.sub hθ hφ)
  refine (h1.inter h2).congr ?_
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

theorem rset_region {θ₁ θ₂ : Space n → ℝ} (h₁ : R n θ₁) (h₂ : R n θ₂) (κ : RegionKind) :
    RSet (R (n + 1)) (region θ₁ θ₂ κ) := by
  have hδ : R n (fun x => |θ₁ x - θ₂ x| / 2) := by
    have := hB.mul _ _ (hB.abs (hB.sub h₁ h₂)) (hB.const (1 / 2))
    exact hB.congr this (fun x => by ring)
  have hside (θ : Space n → ℝ) (hθ : R n θ) (s : Bool) : RSet (R (n + 1)) (sideSet θ s) := by
    cases s
    · simpa [sideSet] using rset_succ_last_lt hB hθ
    · simpa [sideSet] using rset_succ_lt_last hB hθ
  have hbase (s : Bool) : RSet (R (n + 1)) (baseSide θ₁ θ₂ s) := by
    cases s
    · simpa [baseSide] using rset_succ_base hB (RSet.lt hB h₁ h₂)
    · simpa [baseSide] using rset_succ_base hB (RSet.lt hB h₂ h₁)
  have hnear (θ : Space n → ℝ) (hθ : R n θ) : RSet (R (n + 1)) (nearSet θ₁ θ₂ θ) :=
    rset_succ_abs_le hB hθ hδ
  rcases κ with _ | _ | _ | ⟨s₀, s₁⟩ | ⟨s₀, s₁, s₃⟩ | ⟨s₀, s₃⟩
  · exact rset_succ_last_eq hB h₁
  · exact rset_succ_last_eq hB h₂
  · exact (rset_succ_base hB (RSet.eq hB h₁ h₂)).inter (rset_succ_last_eq hB h₁).compl
  · exact ((hbase s₀).inter (hside θ₁ h₁ s₁)).inter (hnear θ₁ h₁)
  · refine ((((hbase s₀).inter (hside θ₁ h₁ s₁)).inter (hside θ₂ h₂ s₃)).inter
      (hnear θ₁ h₁).compl).inter ?_
    refine (rset_succ_abs_lt hB h₂ hδ).compl.congr ?_
    ext z
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
  · exact ((hbase s₀).inter (hside θ₂ h₂ s₃)).inter (rset_succ_abs_lt hB h₂ hδ)

end Sets

section Factors

theorem base_sign {θ₁ θ₂ : Space n → ℝ} {s : Bool} {z : Space (n + 1)}
    (h : z ∈ baseSide θ₁ θ₂ s) :
    θ₁ (Fin.init z) - θ₂ (Fin.init z) = bsign s * |θ₁ (Fin.init z) - θ₂ (Fin.init z)| ∧
      0 < |θ₁ (Fin.init z) - θ₂ (Fin.init z)| := by
  cases s
  · have h' : θ₁ (Fin.init z) - θ₂ (Fin.init z) < 0 := by
      simp only [baseSide, Bool.false_eq_true, ite_false, mem_ofPred_eq] at h; linarith
    exact ⟨eq_bsign_mul_abs (s := false) (by simpa using h'), abs_pos.mpr h'.ne⟩
  · have h' : 0 < θ₁ (Fin.init z) - θ₂ (Fin.init z) := by
      simp only [baseSide, ite_true, mem_ofPred_eq] at h; linarith
    exact ⟨eq_bsign_mul_abs (s := true) (by simpa using h'), abs_pos.mpr h'.ne'⟩

theorem side_sign {θ : Space n → ℝ} {s : Bool} {z : Space (n + 1)} (h : z ∈ sideSet θ s) :
    z (Fin.last n) - θ (Fin.init z) = bsign s * dist₁ θ z ∧ z (Fin.last n) ≠ θ (Fin.init z) := by
  cases s
  · have h' : z (Fin.last n) - θ (Fin.init z) < 0 := by
      simp only [sideSet, Bool.false_eq_true, ite_false, mem_ofPred_eq] at h; linarith
    exact ⟨eq_bsign_mul_abs (s := false) (by simpa using h'), by linarith⟩
  · have h' : 0 < z (Fin.last n) - θ (Fin.init z) := by
      simp only [sideSet, ite_true, mem_ofPred_eq] at h; linarith
    exact ⟨eq_bsign_mul_abs (s := true) (by simpa using h'), by linarith⟩

variable (hB : ReducedAlgebra (R n))
include hB


/-- Near the first center the second distance factors through the first center. -/
theorem factor_near {θ₁ θ₂ : Space n → ℝ} (h₁ : R n θ₁) (h₂ : R n θ₂) (s₀ s₁ : Bool) :
    ∃ F : DistFactor (R n) (baseSide θ₁ θ₂ s₀ ∩ sideSet θ₁ s₁ ∩ nearSet θ₁ θ₂ θ₁)
      (fun z => dist₁ θ₂ z) θ₁, 0 ≤ F.s := by
  obtain ⟨δp, hδp, hδpos, hδeq⟩ := hB.exists_pos_modify (hB.abs (hB.sub h₁ h₂))
  have key (z : Space (n + 1)) (hz : z ∈ baseSide θ₁ θ₂ s₀ ∩ sideSet θ₁ s₁ ∩ nearSet θ₁ θ₂ θ₁) :
      δp (Fin.init z) = |θ₁ (Fin.init z) - θ₂ (Fin.init z)| ∧
      dist₁ θ₁ z ≤ δp (Fin.init z) / 2 ∧
      dist₁ θ₂ z = δp (Fin.init z) * (1 + bsign s₀ * bsign s₁ * ((δp (Fin.init z))⁻¹ *
        dist₁ θ₁ z)) := by
    obtain ⟨⟨hb, hs⟩, hn⟩ := hz
    obtain ⟨hb1, hbpos⟩ := base_sign hb
    obtain ⟨hs1, _⟩ := side_sign hs
    have hδ := hδeq _ hbpos
    refine ⟨hδ, by rw [hδ]; exact hn, ?_⟩
    rw [hδ]
    have : z (Fin.last n) - θ₂ (Fin.init z) =
        bsign s₁ * dist₁ θ₁ z + bsign s₀ * |θ₁ (Fin.init z) - θ₂ (Fin.init z)| := by
      rw [← hs1, ← hb1]; ring
    show |z (Fin.last n) - θ₂ (Fin.init z)| = _
    rw [this]
    exact abs_near (bsign_abs s₀) (bsign_abs s₁) (bsign_sq s₀) hbpos (dist₁_nonneg _ _) hn
  refine ⟨DistFactor.affine δp hδp hδpos 0 (fun x => (δp x)⁻¹) (hB.inv _ hδp (fun x => (hδpos x).ne'))
    1 1 (bsign s₀ * bsign s₁) (1 / 2) (1 / 2) (by norm_num) (fun z hz => ?_) (fun z hz => ?_)
    (fun z hz => ?_), le_rfl⟩
  · obtain ⟨_, hle, _⟩ := key z hz
    have hp := hδpos (Fin.init z)
    rw [Rat.cast_one, Real.rpow_one, abs_mul, abs_inv, abs_of_pos hp, abs_of_nonneg (dist₁_nonneg _ _)]
    rw [inv_mul_le_iff₀ hp]
    linarith
  · obtain ⟨_, hle, _⟩ := key z hz
    have hp := hδpos (Fin.init z)
    rw [Rat.cast_one, Real.rpow_one]
    have h1 : (δp (Fin.init z))⁻¹ * dist₁ θ₁ z ≤ 1 / 2 := by
      rw [inv_mul_le_iff₀ hp]; linarith
    have h0 : 0 ≤ (δp (Fin.init z))⁻¹ * dist₁ θ₁ z :=
      mul_nonneg (inv_nonneg.mpr hp.le) (dist₁_nonneg _ _)
    have hε : |bsign s₀ * bsign s₁| = 1 := by rw [abs_mul, bsign_abs, bsign_abs, one_mul]
    have := neg_abs_le (bsign s₀ * bsign s₁ * ((δp (Fin.init z))⁻¹ * dist₁ θ₁ z))
    rw [abs_mul, hε, one_mul, abs_of_nonneg h0] at this
    linarith
  · obtain ⟨_, _, heq⟩ := key z hz
    rw [heq, Rat.cast_zero, Real.rpow_zero, mul_one, Rat.cast_one, Real.rpow_one]

/-- Away from both centers the second distance factors through the first center. -/
theorem factor_far {θ₁ θ₂ : Space n → ℝ} (h₁ : R n θ₁) (h₂ : R n θ₂) (s₀ s₁ s₃ : Bool) :
    ∃ F : DistFactor (R n) (baseSide θ₁ θ₂ s₀ ∩ sideSet θ₁ s₁ ∩ sideSet θ₂ s₃ ∩
        (nearSet θ₁ θ₂ θ₁)ᶜ ∩
        {z | |θ₁ (Fin.init z) - θ₂ (Fin.init z)| / 2 ≤ |z (Fin.last n) - θ₂ (Fin.init z)|})
      (fun z => dist₁ θ₂ z) θ₁, 0 ≤ F.s := by
  obtain ⟨δp, hδp, hδpos, hδeq⟩ := hB.exists_pos_modify (hB.abs (hB.sub h₁ h₂))
  have key (z : Space (n + 1)) (hz : z ∈ baseSide θ₁ θ₂ s₀ ∩ sideSet θ₁ s₁ ∩ sideSet θ₂ s₃ ∩
        (nearSet θ₁ θ₂ θ₁)ᶜ ∩
        {z | |θ₁ (Fin.init z) - θ₂ (Fin.init z)| / 2 ≤ |z (Fin.last n) - θ₂ (Fin.init z)|}) :
      δp (Fin.init z) / 2 < dist₁ θ₁ z ∧ δp (Fin.init z) ≤ 2 * dist₁ θ₂ z ∧
      dist₁ θ₁ z ≤ dist₁ θ₂ z + δp (Fin.init z) ∧
      dist₁ θ₂ z = 1 * dist₁ θ₁ z ^ (1 : ℝ) * (bsign s₁ * bsign s₃ + bsign s₃ * bsign s₀ *
        (δp (Fin.init z) * dist₁ θ₁ z ^ (-1 : ℝ))) := by
    obtain ⟨⟨⟨⟨hb, hs⟩, hs3⟩, hn⟩, hfar⟩ := hz
    obtain ⟨hb1, hbpos⟩ := base_sign hb
    obtain ⟨hs1, hne1⟩ := side_sign hs
    obtain ⟨hs3', _⟩ := side_sign hs3
    have hδ := hδeq _ hbpos
    have hn' : |θ₁ (Fin.init z) - θ₂ (Fin.init z)| / 2 < dist₁ θ₁ z := by
      simp only [nearSet, mem_compl_iff, mem_ofPred_eq, not_le] at hn; exact hn
    have hapos : 0 < dist₁ θ₁ z := abs_pos.mpr (sub_ne_zero.mpr hne1)
    have hfar' : |θ₁ (Fin.init z) - θ₂ (Fin.init z)| / 2 ≤ dist₁ θ₂ z := hfar
    refine ⟨by rw [hδ]; exact hn', by rw [hδ]; linarith, ?_, ?_⟩
    · rw [hδ]
      unfold dist₁
      calc |z (Fin.last n) - θ₁ (Fin.init z)|
          = |(z (Fin.last n) - θ₂ (Fin.init z)) + (θ₂ (Fin.init z) - θ₁ (Fin.init z))| := by ring_nf
        _ ≤ |z (Fin.last n) - θ₂ (Fin.init z)| + |θ₂ (Fin.init z) - θ₁ (Fin.init z)| :=
          abs_add_le _ _
        _ = |z (Fin.last n) - θ₂ (Fin.init z)| + |θ₁ (Fin.init z) - θ₂ (Fin.init z)| := by
          rw [abs_sub_comm (θ₂ _)]
    · rw [hδ]
      have ht : z (Fin.last n) - θ₂ (Fin.init z) =
          bsign s₁ * dist₁ θ₁ z + bsign s₀ * |θ₁ (Fin.init z) - θ₂ (Fin.init z)| := by
        rw [← hs1, ← hb1]; ring
      exact abs_far (bsign_sq s₁) hs3' (bsign_sq s₃) hapos ht
  refine ⟨DistFactor.affine (fun _ => 1) (hB.const 1) (fun _ => one_pos) 1 δp hδp (-1)
    (bsign s₁ * bsign s₃) (bsign s₃ * bsign s₀) (1 / 3) 2 (by norm_num) (fun z hz => ?_)
    (fun z hz => ?_) (fun z hz => ?_), zero_le_one⟩
  · obtain ⟨h1, _, _, _⟩ := key z hz
    have hp := hδpos (Fin.init z)
    have hapos : 0 < dist₁ θ₁ z := by linarith
    rw [Rat.cast_neg, Rat.cast_one, Real.rpow_neg_one, abs_mul, abs_of_pos hp,
      abs_inv, abs_of_pos hapos, ← div_eq_mul_inv, div_le_iff₀ hapos]
    linarith
  · obtain ⟨h1, h2, h3, heq⟩ := key z hz
    have hp := hδpos (Fin.init z)
    have hapos : 0 < dist₁ θ₁ z := by linarith
    rw [Real.rpow_one, one_mul] at heq
    rw [Rat.cast_neg, Rat.cast_one]
    have hunit : bsign s₁ * bsign s₃ + bsign s₃ * bsign s₀ *
        (δp (Fin.init z) * dist₁ θ₁ z ^ (-1 : ℝ)) = dist₁ θ₂ z / dist₁ θ₁ z := by
      rw [heq]; field_simp
    rw [hunit, le_div_iff₀ hapos]
    linarith
  · obtain ⟨_, _, _, heq⟩ := key z hz
    rw [heq, Rat.cast_one, Rat.cast_neg, Rat.cast_one]

/-- Near the second center the first distance factors through the second center. -/
theorem factor_near₂ {θ₁ θ₂ : Space n → ℝ} (h₁ : R n θ₁) (h₂ : R n θ₂) (s₀ s₃ : Bool) :
    ∃ F : DistFactor (R n) (baseSide θ₁ θ₂ s₀ ∩ sideSet θ₂ s₃ ∩
        {z | |z (Fin.last n) - θ₂ (Fin.init z)| < |θ₁ (Fin.init z) - θ₂ (Fin.init z)| / 2})
      (fun z => dist₁ θ₁ z) θ₂, 0 ≤ F.s := by
  obtain ⟨δp, hδp, hδpos, hδeq⟩ := hB.exists_pos_modify (hB.abs (hB.sub h₁ h₂))
  have key (z : Space (n + 1)) (hz : z ∈ baseSide θ₁ θ₂ s₀ ∩ sideSet θ₂ s₃ ∩
        {z | |z (Fin.last n) - θ₂ (Fin.init z)| < |θ₁ (Fin.init z) - θ₂ (Fin.init z)| / 2}) :
      dist₁ θ₂ z ≤ δp (Fin.init z) / 2 ∧
      dist₁ θ₁ z = δp (Fin.init z) * (1 + (-bsign s₀) * bsign s₃ * ((δp (Fin.init z))⁻¹ *
        dist₁ θ₂ z)) := by
    obtain ⟨⟨hb, hs⟩, hn⟩ := hz
    obtain ⟨hb1, hbpos⟩ := base_sign hb
    obtain ⟨hs3, _⟩ := side_sign hs
    have hδ := hδeq _ hbpos
    simp only [mem_ofPred_eq] at hn
    refine ⟨by rw [hδ]; unfold dist₁; linarith, ?_⟩
    rw [hδ]
    have : z (Fin.last n) - θ₁ (Fin.init z) =
        bsign s₃ * dist₁ θ₂ z + (-bsign s₀) * |θ₁ (Fin.init z) - θ₂ (Fin.init z)| := by
      rw [← hs3, neg_mul, ← hb1]; ring
    show |z (Fin.last n) - θ₁ (Fin.init z)| = _
    rw [this]
    have h0 : |-bsign s₀| = 1 := by rw [abs_neg, bsign_abs]
    have h00 : -bsign s₀ * -bsign s₀ = 1 := by rw [neg_mul_neg, bsign_sq]
    exact abs_near h0 (bsign_abs s₃) h00 hbpos (dist₁_nonneg _ _) (by unfold dist₁; linarith)
  refine ⟨DistFactor.affine δp hδp hδpos 0 (fun x => (δp x)⁻¹) (hB.inv _ hδp (fun x => (hδpos x).ne'))
    1 1 (-bsign s₀ * bsign s₃) (1 / 2) (1 / 2) (by norm_num) (fun z hz => ?_) (fun z hz => ?_)
    (fun z hz => ?_), le_rfl⟩
  · obtain ⟨hle, _⟩ := key z hz
    have hp := hδpos (Fin.init z)
    rw [Rat.cast_one, Real.rpow_one, abs_mul, abs_inv, abs_of_pos hp, abs_of_nonneg (dist₁_nonneg _ _)]
    rw [inv_mul_le_iff₀ hp]
    linarith
  · obtain ⟨hle, _⟩ := key z hz
    have hp := hδpos (Fin.init z)
    rw [Rat.cast_one, Real.rpow_one]
    have h1 : (δp (Fin.init z))⁻¹ * dist₁ θ₂ z ≤ 1 / 2 := by
      rw [inv_mul_le_iff₀ hp]; linarith
    have h0 : 0 ≤ (δp (Fin.init z))⁻¹ * dist₁ θ₂ z :=
      mul_nonneg (inv_nonneg.mpr hp.le) (dist₁_nonneg _ _)
    have hε : |-bsign s₀ * bsign s₃| = 1 := by rw [abs_mul, abs_neg, bsign_abs, bsign_abs, one_mul]
    have := neg_abs_le (-bsign s₀ * bsign s₃ * ((δp (Fin.init z))⁻¹ * dist₁ θ₂ z))
    rw [abs_mul, hε, one_mul, abs_of_nonneg h0] at this
    linarith
  · obtain ⟨_, heq⟩ := key z hz
    rw [heq, Rat.cast_zero, Real.rpow_zero, mul_one, Rat.cast_one, Real.rpow_one]

end Factors

end Hilbert16.SetCells.Reduced
