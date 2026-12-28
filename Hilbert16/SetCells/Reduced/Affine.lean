import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Pullback
import Hilbert16.SetCells.Reduced.RSets
import Hilbert16.SetCells.Reduced.ReducedOn
import Hilbert16.SetCells.Reduced.TwoCenters
import Hilbert16.SetCells.Reduced.Writing
import Hilbert16.SetCells.Reduced.WritingOps
/-!
# Fiberwise affine changes of the last coordinate

Reduced functions, sign-defined sets and functions reduced on a set are
preserved by the substitution `y ↦ s(x) + t(x) y` with reduced `s, t` and
`t` nowhere zero: cylinder boundaries and centers transform affinely and the
distance to a center is multiplied by `|t|`.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

variable {n : ℕ}

/-- The fiberwise affine map `(x, y) ↦ (x, s x + t x * y)`. -/
noncomputable def affMap (s t : Space n → ℝ) (z : Space (n + 1)) : Space (n + 1) :=
  Fin.snoc (Fin.init z) (s (Fin.init z) + t (Fin.init z) * z (Fin.last n))

@[simp] theorem affMap_init (s t : Space n → ℝ) (z : Space (n + 1)) :
    Fin.init (affMap s t z) = Fin.init z := by
  simp [affMap]

@[simp] theorem affMap_last (s t : Space n → ℝ) (z : Space (n + 1)) :
    affMap s t z (Fin.last n) = s (Fin.init z) + t (Fin.init z) * z (Fin.last n) := by
  simp [affMap]

/-- A distance equal to a positive multiple of the distance to a new center. -/
def DistFactor.ofScale {P : (Space n → ℝ) → Prop} {D : Set (Space (n + 1))}
    {d : Space (n + 1) → ℝ} {θ' : Space n → ℝ} (lam : Space n → ℝ) (hlam : P lam)
    (hlampos : ∀ x, 0 < lam x) (h : ∀ z ∈ D, d z = lam (Fin.init z) * dist₁ θ' z) :
    DistFactor P D d θ' where
  lam := lam
  s := 1
  M := 0
  c := Fin.elim0
  q := Fin.elim0
  E := fun _ => 1
  O := univ
  hlam := hlam
  hlampos := hlampos
  hc := fun j => Fin.elim0 j
  hO := isOpen_univ
  hE := fun _ _ => analyticAt_const
  hEpos := fun _ _ => one_pos
  hbdd := (Set.toFinite _).isBounded
  hclosure := subset_univ _
  heq := fun z hz => by simp [h z hz]

section

variable (hB : ReducedAlgebra (R n))
include hB

theorem rset_aff_lt {s t φ : Space n → ℝ} (hs : R n s) (ht : R n t) (ht0 : ∀ x, t x ≠ 0)
    (hφ : R n φ) :
    RSet (R (n + 1)) {z : Space (n + 1) |
      φ (Fin.init z) < s (Fin.init z) + t (Fin.init z) * z (Fin.last n)} := by
  have hq : R n (fun x => (φ x - s x) * (t x)⁻¹) := hB.mul _ _ (hB.sub hφ hs) (hB.inv _ ht ht0)
  have h1 := (rset_succ_base hB (RSet.pos ht)).inter (rset_succ_lt_last hB hq)
  have h2 := (rset_succ_base hB (RSet.neg ht)).inter (rset_succ_last_lt hB hq)
  refine (h1.union h2).congr ?_
  ext z
  simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
  set x := Fin.init z
  set y := z (Fin.last n)
  rcases lt_or_gt_of_ne (ht0 x) with h | h
  · have hn : ¬ 0 < t x := not_lt.mpr h.le
    have key : y < (φ x - s x) * (t x)⁻¹ ↔ φ x < s x + t x * y := by
      rw [← div_eq_mul_inv, lt_div_iff_of_neg h]
      constructor <;> intro h' <;> linarith
    rw [key]
    constructor
    · rintro (⟨h', _⟩ | ⟨_, h'⟩)
      · exact absurd h' hn
      · exact h'
    · intro h'; right; exact ⟨h, h'⟩
  · have hn : ¬ t x < 0 := not_lt.mpr h.le
    have key : (φ x - s x) * (t x)⁻¹ < y ↔ φ x < s x + t x * y := by
      rw [← div_eq_mul_inv, div_lt_iff₀ h]
      constructor <;> intro h' <;> linarith
    rw [key]
    constructor
    · rintro (⟨_, h'⟩ | ⟨h', _⟩)
      · exact h'
      · exact absurd h' hn
    · intro h'; left; exact ⟨h, h'⟩

theorem rset_aff_gt {s t φ : Space n → ℝ} (hs : R n s) (ht : R n t) (ht0 : ∀ x, t x ≠ 0)
    (hφ : R n φ) :
    RSet (R (n + 1)) {z : Space (n + 1) |
      s (Fin.init z) + t (Fin.init z) * z (Fin.last n) < φ (Fin.init z)} := by
  have hs' : R n (fun x => -s x) := hB.neg hs
  have ht' : R n (fun x => -t x) := hB.neg ht
  have hφ' : R n (fun x => -φ x) := hB.neg hφ
  refine (rset_aff_lt hB hs' ht' (fun x => neg_ne_zero.mpr (ht0 x)) hφ').congr ?_
  ext z
  simp only [mem_ofPred_eq]
  constructor <;> intro h <;> linarith

theorem rset_aff_eq {s t φ : Space n → ℝ} (hs : R n s) (ht : R n t) (ht0 : ∀ x, t x ≠ 0)
    (hφ : R n φ) :
    RSet (R (n + 1)) {z : Space (n + 1) |
      s (Fin.init z) + t (Fin.init z) * z (Fin.last n) = φ (Fin.init z)} := by
  refine ((rset_aff_lt hB hs ht ht0 hφ).compl.inter (rset_aff_gt hB hs ht ht0 hφ).compl).congr ?_
  ext z
  simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_lt]
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm h1 h2
  · intro h; exact ⟨h.le, h.ge⟩

/-- Preimages of cylinders under a fiberwise affine map are sign-defined. -/
theorem rset_affMap_preimage_rcyl {s t : Space n → ℝ} (hs : R n s) (ht : R n t)
    (ht0 : ∀ x, t x ≠ 0) {D : Set (Space (n + 1))} (hD : RCyl (R n) D) :
    RSet (R (n + 1)) (affMap s t ⁻¹' D) := by
  obtain ⟨B, hBs, h⟩ := hD
  have hBl := rset_succ_base hB hBs
  rcases h with rfl | ⟨φ, hφ, rfl⟩ | ⟨φ, hφ, rfl⟩ | ⟨ψ, hψ, rfl⟩ | ⟨φ, ψ, hφ, hψ, _, rfl⟩
  · exact hBl.congr (by ext z; simp)
  · refine (hBl.inter (rset_aff_eq hB hs ht ht0 hφ)).congr ?_
    ext z; simp
  · refine (hBl.inter (rset_aff_lt hB hs ht ht0 hφ)).congr ?_
    ext z; simp
  · refine (hBl.inter (rset_aff_gt hB hs ht ht0 hψ)).congr ?_
    ext z; simp
  · refine ((hBl.inter (rset_aff_lt hB hs ht ht0 hφ)).inter
      (rset_aff_gt hB hs ht ht0 hψ)).congr ?_
    ext z; simp [and_assoc]

/-- The pullback of a writing along a fiberwise affine map. -/
noncomputable def Writing.affPullback {s t : Space n → ℝ} (hs : R n s) (ht : R n t)
    (ht0 : ∀ x, t x ≠ 0) {D : Set (Space (n + 1))} {g : Space (n + 1) → ℝ}
    (W : Writing (R n) D g) : Writing (R n) (affMap s t ⁻¹' D) (fun z => g (affMap s t z)) := by
  have hθ' : R n (fun x => (W.θ x - s x) * (t x)⁻¹) :=
    hB.mul _ _ (hB.sub W.hθ hs) (hB.inv _ ht ht0)
  refine W.pullback hB (affMap s t) (affMap_init s t) (fun z hz => hz) hθ'
    (DistFactor.ofScale (fun x => |t x|) (hB.abs ht) (fun x => abs_pos.mpr (ht0 x))
      (fun z _ => ?_)) ?_
  · simp only [dist₁, affMap_init, affMap_last]
    rw [← abs_mul]
    congr 1
    field_simp [ht0 (Fin.init z)]
    ring
  · rcases W.hcenter with h | ⟨hr, hq⟩
    · left
      intro z hz hzeq
      apply h _ hz
      simp only [affMap_init, affMap_last]
      rw [hzeq]
      field_simp [ht0 (Fin.init z)]
      ring
    · right
      exact ⟨by simp [hr], fun j => Fin.elim0 j, fun j => by simp [hq j]⟩

/-- Reduced functions are preserved by fiberwise affine maps. -/
theorem R_succ_comp_affMap {s t : Space n → ℝ} (hs : R n s) (ht : R n t) (ht0 : ∀ x, t x ≠ 0)
    {g : Space (n + 1) → ℝ} (hg : R (n + 1) g) : R (n + 1) (fun z => g (affMap s t z)) := by
  obtain ⟨k, D, hD, hcov, hW⟩ := hg
  refine R_succ_of_reducedOn hB ⟨k, fun j => affMap s t ⁻¹' D j,
    fun j => rset_affMap_preimage_rcyl hB hs ht ht0 (hD j), fun z _ => hcov (affMap s t z),
    fun j => ⟨(hW j).some.affPullback hB hs ht ht0⟩⟩

/-- Preimages of sign-defined sets under fiberwise affine maps are sign-defined. -/
theorem rset_affMap_preimage {s t : Space n → ℝ} (hs : R n s) (ht : R n t)
    (ht0 : ∀ x, t x ≠ 0) {T : Set (Space (n + 1))} (hT : RSet (R (n + 1)) T) :
    RSet (R (n + 1)) (affMap s t ⁻¹' T) := by
  obtain ⟨k, g, hg, Q, rfl⟩ := hT
  exact ⟨k, fun i z => g i (affMap s t z), fun i => R_succ_comp_affMap hB hs ht ht0 (hg i),
    Q, rfl⟩

/-- Functions reduced on a set stay reduced on its preimage under a fiberwise affine map. -/
theorem ReducedOn.comp_affMap {s t : Space n → ℝ} (hs : R n s) (ht : R n t)
    (ht0 : ∀ x, t x ≠ 0) {T : Set (Space (n + 1))} {h : Space (n + 1) → ℝ}
    (hh : ReducedOn T h) : ReducedOn (affMap s t ⁻¹' T) (fun z => h (affMap s t z)) := by
  obtain ⟨k, E, hE, hcov, hW⟩ := hh
  exact ⟨k, fun l => affMap s t ⁻¹' E l, fun l => rset_affMap_preimage hB hs ht ht0 (hE l),
    fun z hz => hcov _ hz, fun l => ⟨(hW l).some.affPullback hB hs ht ht0⟩⟩

end

end Hilbert16.SetCells.Reduced
