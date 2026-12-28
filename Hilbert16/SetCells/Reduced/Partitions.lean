import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Fin.Basic
import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.RSets
import Hilbert16.SetCells.Reduced.Writing
/-!
# Deciding covers by cylinders

Finitely many functions of a class closed under subtraction, and finitely
many sign-defined sets of the base, admit one finite cover of the next
space by cylinders such that on each cylinder the last coordinate is
everywhere below, everywhere equal to, or everywhere above each function,
and the base point lies in each given set throughout or nowhere.

Over the set of base points where the signs of all pairwise differences
and the memberships are fixed, the pieces are the graphs of the
functions, the bands between two values with no value in between, the
region below the smallest value, the region above the largest value, and
the full cylinder when there are no functions.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

/-- The kinds of pieces over one base piece. -/
abbrev PieceKind (K : ℕ) := Fin K ⊕ (Fin K × Fin K) ⊕ Fin K ⊕ Fin K ⊕ Unit

section Pieces

variable {n K N : ℕ} (Φ : Fin K → Space n → ℝ) (B : Fin N → Set (Space n))

/-- Base points with fixed signs of differences and fixed memberships. -/
def basePiece (τ : Fin K → Fin K → SignType) (β : Fin N → Bool) : Set (Space n) :=
  {x | (∀ a b, SignType.sign (Φ a x - Φ b x) = τ a b) ∧ ∀ i, (x ∈ B i ↔ β i = true)}

/-- No value strictly between two values. -/
def gapBase (a b : Fin K) : Set (Space n) :=
  {x | Φ a x < Φ b x ∧ ∀ c, ¬ (Φ a x < Φ c x ∧ Φ c x < Φ b x)}

/-- The smallest value. -/
def minBase (a : Fin K) : Set (Space n) := {x | ∀ c, Φ a x ≤ Φ c x}

/-- The largest value. -/
def maxBase (a : Fin K) : Set (Space n) := {x | ∀ c, Φ c x ≤ Φ a x}

/-- One piece of the deciding cover. -/
def piece (τ : Fin K → Fin K → SignType) (β : Fin N → Bool) :
    PieceKind K → Set (Space (n + 1))
  | Sum.inl a => {z | Fin.init z ∈ basePiece Φ B τ β ∧ z (Fin.last n) = Φ a (Fin.init z)}
  | Sum.inr (Sum.inl (a, b)) => {z | Fin.init z ∈ basePiece Φ B τ β ∩ gapBase Φ a b ∧
      Φ a (Fin.init z) < z (Fin.last n) ∧ z (Fin.last n) < Φ b (Fin.init z)}
  | Sum.inr (Sum.inr (Sum.inl a)) => {z | Fin.init z ∈ basePiece Φ B τ β ∩ minBase Φ a ∧
      z (Fin.last n) < Φ a (Fin.init z)}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl a))) => {z | Fin.init z ∈ basePiece Φ B τ β ∩ maxBase Φ a ∧
      Φ a (Fin.init z) < z (Fin.last n)}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) =>
      {z | Fin.init z ∈ basePiece Φ B τ β ∩ {_x | K = 0}}

end Pieces

variable {n : ℕ} {P : (Space n → ℝ) → Prop}

theorem rset_basePiece (hP : ReducedAlgebra P) {K N : ℕ} {Φ : Fin K → Space n → ℝ}
    (hΦ : ∀ a, P (Φ a)) {B : Fin N → Set (Space n)} (hB : ∀ i, RSet P (B i))
    (τ : Fin K → Fin K → SignType) (β : Fin N → Bool) : RSet P (basePiece Φ B τ β) := by
  have h1 : RSet P (⋂ a, ⋂ b, {x | SignType.sign (Φ a x - Φ b x) = τ a b}) :=
    RSet.iInter fun a => RSet.iInter fun b => RSet.sign_eq (hP.sub (hΦ a) (hΦ b)) _
  have h2 : RSet P (⋂ i, if β i = true then B i else (B i)ᶜ) :=
    RSet.iInter fun i => by
      by_cases hb : β i = true
      · simpa [hb] using hB i
      · simpa [hb] using (hB i).compl
  refine (h1.inter h2).congr ?_
  ext x
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, basePiece]
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  by_cases hb : β i = true
  · simp [hb]
  · simp [hb]

theorem rset_gapBase (hP : ReducedAlgebra P) {K : ℕ} {Φ : Fin K → Space n → ℝ}
    (hΦ : ∀ a, P (Φ a)) (a b : Fin K) : RSet P (gapBase Φ a b) := by
  have h := (RSet.lt hP (hΦ a) (hΦ b)).inter
    (RSet.iInter fun c => ((RSet.lt hP (hΦ a) (hΦ c)).inter (RSet.lt hP (hΦ c) (hΦ b))).compl)
  refine h.congr ?_
  ext x
  simp [gapBase]

theorem rset_minBase (hP : ReducedAlgebra P) {K : ℕ} {Φ : Fin K → Space n → ℝ}
    (hΦ : ∀ a, P (Φ a)) (a : Fin K) : RSet P (minBase Φ a) := by
  refine (RSet.iInter fun c => RSet.le hP (hΦ a) (hΦ c)).congr ?_
  ext x
  simp [minBase]

theorem rset_maxBase (hP : ReducedAlgebra P) {K : ℕ} {Φ : Fin K → Space n → ℝ}
    (hΦ : ∀ a, P (Φ a)) (a : Fin K) : RSet P (maxBase Φ a) := by
  refine (RSet.iInter fun c => RSet.le hP (hΦ c) (hΦ a)).congr ?_
  ext x
  simp [maxBase]

theorem rcyl_piece (hP : ReducedAlgebra P) {K N : ℕ} {Φ : Fin K → Space n → ℝ}
    (hΦ : ∀ a, P (Φ a)) {B : Fin N → Set (Space n)} (hB : ∀ i, RSet P (B i))
    (τ : Fin K → Fin K → SignType) (β : Fin N → Bool) (κ : PieceKind K) :
    RCyl P (piece Φ B τ β κ) := by
  have hbp := rset_basePiece hP hΦ hB τ β
  rcases κ with a | ⟨a, b⟩ | a | a | u
  · exact ⟨_, hbp, Or.inr (Or.inl ⟨Φ a, hΦ a, rfl⟩)⟩
  · refine ⟨_, hbp.inter (rset_gapBase hP hΦ a b),
      Or.inr (Or.inr (Or.inr (Or.inr ⟨Φ a, Φ b, hΦ a, hΦ b, fun x hx => hx.2.1, rfl⟩)))⟩
  · exact ⟨_, hbp.inter (rset_minBase hP hΦ a), Or.inr (Or.inr (Or.inr (Or.inl ⟨Φ a, hΦ a, rfl⟩)))⟩
  · exact ⟨_, hbp.inter (rset_maxBase hP hΦ a), Or.inr (Or.inr (Or.inl ⟨Φ a, hΦ a, rfl⟩))⟩
  · refine ⟨_, hbp.inter ?_, Or.inl rfl⟩
    by_cases hK : K = 0
    · simpa [hK] using (RSet.univ' (P := P))
    · simpa [hK] using (RSet.empty' (P := P))

/-- Every point lies in a piece. -/
theorem exists_piece {K N : ℕ} (Φ : Fin K → Space n → ℝ) (B : Fin N → Set (Space n))
    (z : Space (n + 1)) : ∃ τ β κ, z ∈ piece Φ B τ β κ := by
  classical
  set x := Fin.init z
  set y := z (Fin.last n)
  let τ : Fin K → Fin K → SignType := fun a b => SignType.sign (Φ a x - Φ b x)
  let β : Fin N → Bool := fun i => decide (x ∈ B i)
  have hbase : x ∈ basePiece Φ B τ β := ⟨fun a b => rfl, fun i => by simp [β]⟩
  refine ⟨τ, β, ?_⟩
  by_cases heq : ∃ a, y = Φ a x
  · obtain ⟨a, ha⟩ := heq
    exact ⟨Sum.inl a, hbase, ha⟩
  have hne : ∀ a, y ≠ Φ a x := fun a h => heq ⟨a, h⟩
  let below := Finset.univ.filter (fun a : Fin K => Φ a x < y)
  let above := Finset.univ.filter (fun a : Fin K => y < Φ a x)
  by_cases hK : K = 0
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), hbase, hK⟩
  by_cases hb : below.Nonempty
  · obtain ⟨a, ha, hamax⟩ := below.exists_max_image (fun c => Φ c x) hb
    have hay : Φ a x < y := (Finset.mem_filter.mp ha).2
    by_cases hab : above.Nonempty
    · obtain ⟨b, hb', hbmin⟩ := above.exists_min_image (fun c => Φ c x) hab
      have hyb : y < Φ b x := (Finset.mem_filter.mp hb').2
      refine ⟨Sum.inr (Sum.inl (a, b)), ⟨hbase, lt_trans hay hyb, fun c ⟨hac, hcb⟩ => ?_⟩, hay, hyb⟩
      rcases lt_or_gt_of_ne (hne c).symm with hcy | hcy
      · exact absurd (hamax c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy⟩)) (not_le.mpr hac)
      · exact absurd (hbmin c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy⟩)) (not_le.mpr hcb)
    · refine ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl a))), ⟨hbase, fun c => ?_⟩, hay⟩
      rcases lt_or_gt_of_ne (hne c).symm with hcy | hcy
      · exact hamax c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy⟩)
      · exact absurd ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy⟩⟩ hab
  · have hall : ∀ c, y < Φ c x := by
      intro c
      rcases lt_or_gt_of_ne (hne c).symm with hcy | hcy
      · exact absurd ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy⟩⟩ hb
      · exact hcy
    have hne' : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨a, _, hamin⟩ := Finset.univ.exists_min_image (fun c => Φ c x) hne'
    exact ⟨Sum.inr (Sum.inr (Sum.inl a)), ⟨hbase, fun c => hamin c (Finset.mem_univ _)⟩, hall a⟩

/-- On each piece the last coordinate compares uniformly with each function. -/
theorem piece_decides {K N : ℕ} (Φ : Fin K → Space n → ℝ) (B : Fin N → Set (Space n))
    (τ : Fin K → Fin K → SignType) (β : Fin N → Bool) (κ : PieceKind K) (c : Fin K) :
    (∀ z ∈ piece Φ B τ β κ, z (Fin.last n) < Φ c (Fin.init z)) ∨
      (∀ z ∈ piece Φ B τ β κ, z (Fin.last n) = Φ c (Fin.init z)) ∨
      (∀ z ∈ piece Φ B τ β κ, Φ c (Fin.init z) < z (Fin.last n)) := by
  have hsgn (x : Space n) (hx : x ∈ basePiece Φ B τ β) (a b : Fin K) :
      SignType.sign (Φ a x - Φ b x) = τ a b := hx.1 a b
  rcases κ with a | ⟨a, b⟩ | a | a | u
  · -- graph of `Φ a`: compare `Φ a` and `Φ c`
    rcases h : τ a c with _ | _ | _
    · right; left
      intro z hz
      have := hsgn _ hz.1 a c
      rw [h] at this; replace this := sub_eq_zero.mp (sign_eq_zero_iff.mp this)
      rw [hz.2, this]
    · left
      intro z hz
      have := hsgn _ hz.1 a c
      rw [h] at this; replace this := sub_neg.mp (sign_eq_neg_one_iff.mp this)
      rw [hz.2]; exact this
    · right; right
      intro z hz
      have := hsgn _ hz.1 a c
      rw [h] at this; replace this := sub_pos.mp (sign_eq_one_iff.mp this)
      rw [hz.2]; exact this
  · -- band between `Φ a` and `Φ b`
    rcases h1 : τ c a with _ | _ | _
    · right; right
      intro z hz
      have := hsgn _ hz.1.1 c a
      rw [h1] at this; replace this := sub_eq_zero.mp (sign_eq_zero_iff.mp this)
      rw [this]; exact hz.2.1
    · right; right
      intro z hz
      have := hsgn _ hz.1.1 c a
      rw [h1] at this; replace this := sub_neg.mp (sign_eq_neg_one_iff.mp this)
      exact lt_trans this hz.2.1
    · rcases h2 : τ c b with _ | _ | _
      · left
        intro z hz
        have := hsgn _ hz.1.1 c b
        rw [h2] at this; replace this := sub_eq_zero.mp (sign_eq_zero_iff.mp this)
        rw [this]; exact hz.2.2
      · left
        intro z hz
        have hca := hsgn _ hz.1.1 c a
        have hcb := hsgn _ hz.1.1 c b
        rw [h1] at hca; replace hca := sub_pos.mp (sign_eq_one_iff.mp hca)
        rw [h2] at hcb; replace hcb := sub_neg.mp (sign_eq_neg_one_iff.mp hcb)
        exact absurd ⟨hca, hcb⟩ (hz.1.2.2 c)
      · left
        intro z hz
        have := hsgn _ hz.1.1 c b
        rw [h2] at this; replace this := sub_pos.mp (sign_eq_one_iff.mp this)
        exact lt_trans hz.2.2 this
  · left
    intro z hz
    exact lt_of_lt_of_le hz.2 (hz.1.2 c)
  · right; right
    intro z hz
    exact lt_of_le_of_lt (hz.1.2 c) hz.2
  · left
    intro z hz
    have hK : K = 0 := hz.2
    have := c.isLt
    omega

theorem piece_init {K N : ℕ} {Φ : Fin K → Space n → ℝ} {B : Fin N → Set (Space n)}
    {τ : Fin K → Fin K → SignType} {β : Fin N → Bool} {κ : PieceKind K} {z : Space (n + 1)}
    (hz : z ∈ piece Φ B τ β κ) : Fin.init z ∈ basePiece Φ B τ β := by
  rcases κ with a | ⟨a, b⟩ | a | a | u
  · exact hz.1
  · exact hz.1.1
  · exact hz.1.1
  · exact hz.1.1
  · exact hz.1

/-- A finite cover by cylinders deciding finitely many functions and base sets. -/
theorem exists_deciding_cover (hP : ReducedAlgebra P) {K N : ℕ} (Φ : Fin K → Space n → ℝ)
    (hΦ : ∀ a, P (Φ a)) (B : Fin N → Set (Space n)) (hB : ∀ i, RSet P (B i)) :
    ∃ (m : ℕ) (D : Fin m → Set (Space (n + 1))), (∀ j, RCyl P (D j)) ∧
      (∀ z, ∃ j, z ∈ D j) ∧
      (∀ j c, (∀ z ∈ D j, z (Fin.last n) < Φ c (Fin.init z)) ∨
        (∀ z ∈ D j, z (Fin.last n) = Φ c (Fin.init z)) ∨
        (∀ z ∈ D j, Φ c (Fin.init z) < z (Fin.last n))) ∧
      (∀ j i, (∀ z ∈ D j, Fin.init z ∈ B i) ∨ (∀ z ∈ D j, Fin.init z ∉ B i)) := by
  classical
  let ι := (Fin K → Fin K → SignType) × (Fin N → Bool) × PieceKind K
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j => piece Φ B (e.symm j).1 (e.symm j).2.1 (e.symm j).2.2,
    fun j => rcyl_piece hP hΦ hB _ _ _, fun z => ?_, fun j c => piece_decides Φ B _ _ _ c,
    fun j i => ?_⟩
  · obtain ⟨τ, β, κ, hz⟩ := exists_piece Φ B z
    exact ⟨e (τ, β, κ), by simpa using hz⟩
  · by_cases hb : (e.symm j).2.1 i = true
    · left
      intro z hz
      exact ((piece_init hz).2 i).mpr hb
    · right
      intro z hz hzB
      exact hb (((piece_init hz).2 i).mp hzB)

/-- The trichotomy of two reals. -/
noncomputable def trich (a b : ℝ) : Fin 3 := if a < b then 0 else if a = b then 1 else 2

/-- A cylinder is described by its base and the trichotomies of the last
coordinate against two boundary functions. -/
theorem rcyl_repr (hP : ReducedAlgebra P) {C : Set (Space (n + 1))} (hC : RCyl P C) :
    ∃ (B : Set (Space n)) (φ ψ : Space n → ℝ) (R' : Fin 3 → Fin 3 → Prop),
      RSet P B ∧ P φ ∧ P ψ ∧
      C = {z : Space (n + 1) | Fin.init z ∈ B ∧ R' (trich (z (Fin.last n)) (φ (Fin.init z)))
        (trich (z (Fin.last n)) (ψ (Fin.init z)))} := by
  obtain ⟨B, hB, h⟩ := hC
  have h0 := hP.const 0
  rcases h with rfl | ⟨φ, hφ, rfl⟩ | ⟨φ, hφ, rfl⟩ | ⟨ψ, hψ, rfl⟩ | ⟨φ, ψ, hφ, hψ, _, rfl⟩
  · exact ⟨B, _, _, fun _ _ => True, hB, h0, h0, by ext; simp⟩
  · refine ⟨B, φ, _, fun t _ => t = 1, hB, hφ, h0, ?_⟩
    ext z
    simp only [mem_ofPred_eq, trich]
    constructor
    · rintro ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      simp [h]
    · rintro ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hlt] at h
      · simp [not_lt.mpr hgt.le, hne] at h
  · refine ⟨B, φ, _, fun t _ => t = 2, hB, hφ, h0, ?_⟩
    ext z
    simp only [mem_ofPred_eq, trich]
    constructor
    · rintro ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      simp [not_lt.mpr h.le, h.ne']
    · rintro ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      by_contra hle
      rcases (not_lt.mp hle).lt_or_eq with hlt | heq
      · simp [hlt] at h
      · simp [heq] at h
  · refine ⟨B, _, ψ, fun _ t => t = 0, hB, h0, hψ, ?_⟩
    ext z
    simp only [mem_ofPred_eq, trich]
    constructor
    · rintro ⟨hz, h⟩
      exact ⟨hz, by simp [h]⟩
    · rintro ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      by_contra hle
      rcases (not_lt.mp hle).lt_or_eq with hlt | heq
      · simp [not_lt.mpr hlt.le, hlt.ne'] at h
      · simp [heq] at h
  · refine ⟨B, φ, ψ, fun t t' => t = 2 ∧ t' = 0, hB, hφ, hψ, ?_⟩
    ext z
    simp only [mem_ofPred_eq, trich]
    constructor
    · rintro ⟨hz, h1, h2⟩
      exact ⟨hz, by simp [not_lt.mpr h1.le, h1.ne'], by simp [h2]⟩
    · rintro ⟨hz, h1, h2⟩
      refine ⟨hz, ?_, ?_⟩
      · by_contra hle
        rcases (not_lt.mp hle).lt_or_eq with hlt | heq
        · simp [hlt] at h1
        · simp [heq] at h1
      · by_contra hle
        rcases (not_lt.mp hle).lt_or_eq with hlt | heq
        · simp [not_lt.mpr hlt.le, hlt.ne'] at h2
        · simp [heq] at h2

/-- A three-way decision makes the trichotomy constant. -/
theorem trich_const_of_decides {D : Set (Space (n + 1))} {φ : Space n → ℝ}
    (h : (∀ z ∈ D, z (Fin.last n) < φ (Fin.init z)) ∨
      (∀ z ∈ D, z (Fin.last n) = φ (Fin.init z)) ∨
      (∀ z ∈ D, φ (Fin.init z) < z (Fin.last n))) :
    ∃ t, ∀ z ∈ D, trich (z (Fin.last n)) (φ (Fin.init z)) = t := by
  rcases h with h | h | h
  · exact ⟨0, fun z hz => by simp [trich, h z hz]⟩
  · exact ⟨1, fun z hz => by simp [trich, h z hz]⟩
  · exact ⟨2, fun z hz => by simp [trich, not_lt.mpr (h z hz).le, (h z hz).ne']⟩

/-- A finite cover by cylinders deciding finitely many given cylinders. -/
theorem exists_cover_deciding (hP : ReducedAlgebra P) {L : ℕ} (C : Fin L → Set (Space (n + 1)))
    (hC : ∀ l, RCyl P (C l)) :
    ∃ (m : ℕ) (D : Fin m → Set (Space (n + 1))), (∀ j, RCyl P (D j)) ∧
      (∀ z, ∃ j, z ∈ D j) ∧ ∀ j l, D j ⊆ C l ∨ Disjoint (D j) (C l) := by
  classical
  choose B φ ψ R' hB hφ hψ hCeq using fun l => rcyl_repr hP (hC l)
  let Φ : Fin (L + L) → Space n → ℝ := Fin.append φ ψ
  have hΦ : ∀ a, P (Φ a) := fun a => Fin.addCases
    (fun i => by simp only [Φ, Fin.append_left]; exact hφ i)
    (fun i => by simp only [Φ, Fin.append_right]; exact hψ i) a
  obtain ⟨m, D, hD, hcov, hdec, hbase⟩ := exists_deciding_cover hP Φ hΦ B hB
  refine ⟨m, D, hD, hcov, fun j l => ?_⟩
  obtain ⟨t₁, ht₁⟩ := trich_const_of_decides (hdec j (Fin.castAdd L l))
  obtain ⟨t₂, ht₂⟩ := trich_const_of_decides (hdec j (Fin.natAdd L l))
  simp only [Φ, Fin.append_left, Fin.append_right] at ht₁ ht₂
  by_cases hR : R' l t₁ t₂
  · rcases hbase j l with hin | hout
    · left
      intro z hz
      rw [hCeq l]
      exact ⟨hin z hz, by rw [ht₁ z hz, ht₂ z hz]; exact hR⟩
    · right
      refine disjoint_left.mpr fun z hz hzC => ?_
      rw [hCeq l] at hzC
      exact hout z hz hzC.1
  · right
    refine disjoint_left.mpr fun z hz hzC => ?_
    rw [hCeq l] at hzC
    exact hR (by rw [← ht₁ z hz, ← ht₂ z hz]; exact hzC.2)

/-- A common refinement of finitely many finite covers by cylinders. -/
theorem exists_common_refinement (hP : ReducedAlgebra P) {r : ℕ} (k : Fin r → ℕ)
    (C : ∀ s, Fin (k s) → Set (Space (n + 1))) (hC : ∀ s i, RCyl P (C s i))
    (hcov : ∀ s z, ∃ i, z ∈ C s i) :
    ∃ (m : ℕ) (D : Fin m → Set (Space (n + 1))), (∀ j, RCyl P (D j)) ∧
      (∀ z, ∃ j, z ∈ D j) ∧ ∀ j s, ∃ i, D j ⊆ C s i := by
  classical
  let ι := Σ s, Fin (k s)
  let e := Fintype.equivFin ι
  obtain ⟨m, D, hD, hDcov, hdec⟩ := exists_cover_deciding hP (fun l => C (e.symm l).1 (e.symm l).2)
    (fun l => hC _ _)
  refine ⟨m, D, hD, hDcov, fun j s => ?_⟩
  by_cases hne : (D j).Nonempty
  · obtain ⟨z, hz⟩ := hne
    obtain ⟨i, hi⟩ := hcov s z
    refine ⟨i, ?_⟩
    have hd := hdec j (e ⟨s, i⟩)
    generalize hq : e.symm (e ⟨s, i⟩) = q at hd
    rw [e.symm_apply_apply] at hq
    subst hq
    rcases hd with h | h
    · exact h
    · exact absurd hi (disjoint_left.mp h hz)
  · obtain ⟨i, _⟩ := hcov s 0
    exact ⟨i, fun z hz => absurd ⟨z, hz⟩ hne⟩

end Hilbert16.SetCells.Reduced
