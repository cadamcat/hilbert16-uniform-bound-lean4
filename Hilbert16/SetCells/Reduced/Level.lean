import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Partitions
import Hilbert16.SetCells.Reduced.RSets
import Hilbert16.SetCells.Reduced.Writing
/-!
# Reduced functions one dimension higher: first facts

Functions of the first coordinates and the last coordinate measured from a
reduced function are reduced one dimension higher. Finitely many reduced
functions have writings on the cylinders of one common cover. On a cylinder
with a writing the sign of the function is the sign of its coefficient, so a
set defined by signs of reduced functions is a finite union of cylinders.
Consequently its projection is defined by signs of reduced functions, and
reduced functions may be glued along such sets.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

variable {n : ℕ}

/-- The full space is a cylinder. -/
theorem rcyl_univ {P : (Space n → ℝ) → Prop} : RCyl P (univ : Set (Space (n + 1))) :=
  ⟨univ, RSet.univ', Or.inl (by ext; simp)⟩

/-- A cylinder intersected with a sign-defined set of the base is a cylinder. -/
theorem rcyl_inter_base {P : (Space n → ℝ) → Prop} {C : Set (Space (n + 1))} (hC : RCyl P C)
    {T : Set (Space n)} (hT : RSet P T) : RCyl P (C ∩ {z | Fin.init z ∈ T}) := by
  obtain ⟨B, hB, h⟩ := hC
  refine ⟨B ∩ T, hB.inter hT, ?_⟩
  rcases h with rfl | ⟨φ, hφ, rfl⟩ | ⟨φ, hφ, rfl⟩ | ⟨ψ, hψ, rfl⟩ | ⟨φ, ψ, hφ, hψ, hlt, rfl⟩
  · left; ext z; simp [and_comm]
  · right; left; exact ⟨φ, hφ, by ext z; simp only [mem_inter_iff, mem_ofPred_eq]; tauto⟩
  · right; right; left; exact ⟨φ, hφ, by ext z; simp only [mem_inter_iff, mem_ofPred_eq]; tauto⟩
  · right; right; right; left; exact ⟨ψ, hψ, by ext z; simp only [mem_inter_iff, mem_ofPred_eq]; tauto⟩
  · right; right; right; right
    exact ⟨φ, ψ, hφ, hψ, fun x hx => hlt x hx.1, by
      ext z; simp only [mem_inter_iff, mem_ofPred_eq]; tauto⟩

/-- The projection of a cylinder is its base. -/
theorem proj_rcyl {P : (Space n → ℝ) → Prop} {C : Set (Space (n + 1))} (hC : RCyl P C) :
    ∃ B, RSet P B ∧ {x : Space n | ∃ t, (Fin.snoc x t : Space (n + 1)) ∈ C} = B := by
  obtain ⟨B, hB, h⟩ := hC
  refine ⟨B, hB, ?_⟩
  ext x
  simp only [mem_ofPred_eq]
  rcases h with rfl | ⟨φ, _, rfl⟩ | ⟨φ, _, rfl⟩ | ⟨ψ, _, rfl⟩ | ⟨φ, ψ, _, _, hlt, rfl⟩
  · simp only [mem_ofPred_eq, Fin.init_snoc]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩
  · simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨φ x, h, rfl⟩⟩
  · simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨φ x + 1, h, by linarith⟩⟩
  · simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨ψ x - 1, h, by linarith⟩⟩
  · simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
    refine ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨(φ x + ψ x) / 2, h, ?_, ?_⟩⟩
    · linarith [hlt x h]
    · linarith [hlt x h]

/-- A function with writings on a finite cover by cylinders is reduced. -/
theorem R_succ_of_cover {k : ℕ} {C : Fin k → Set (Space (n + 1))}
    (hC : ∀ i, RCyl (R n) (C i)) (hcov : ∀ z, ∃ i, z ∈ C i) {f : Space (n + 1) → ℝ}
    (hW : ∀ i, Nonempty (Writing (R n) (C i) f)) : R (n + 1) f :=
  ⟨k, C, hC, hcov, hW⟩

section Algebra

variable (hB : ReducedAlgebra (R n))
include hB

/-- Functions of the first coordinates are reduced one dimension higher. -/
theorem R_succ_lift {g : Space n → ℝ} (hg : R n g) : R (n + 1) (fun z => g (Fin.init z)) :=
  R_succ_of_cover (C := fun _ : Fin 1 => univ) (fun _ => rcyl_univ) (fun _ => ⟨0, mem_univ _⟩)
    (fun _ => ⟨Writing.ofBase hB _ hg⟩)

theorem R_succ_const (a : ℝ) : R (n + 1) (fun _ => a) :=
  R_succ_lift hB (hB.const a)

/-- A signed multiple of the distance to a reduced center has a writing. -/
def Writing.ofDist {φ : Space n → ℝ} (hφ : R n φ) (s : ℝ) (C' : Set (Space (n + 1)))
    (hC' : ∀ z ∈ C', z (Fin.last n) - φ (Fin.init z) = s * |z (Fin.last n) - φ (Fin.init z)|)
    (hne : ∀ z ∈ C', z (Fin.last n) ≠ φ (Fin.init z)) :
    Writing (R n) C' (fun z => z (Fin.last n) - φ (Fin.init z)) where
  θ := φ
  A := fun _ => s
  r := 1
  M := 0
  c := Fin.elim0
  q := Fin.elim0
  V := fun _ => 1
  O := univ
  hθ := hφ
  hA := hB.const s
  hc := fun j => Fin.elim0 j
  hO := isOpen_univ
  hV := fun _ _ => analyticAt_const
  hVpos := fun _ _ => one_pos
  hbdd := (Set.toFinite _).isBounded
  hclosure := subset_univ _
  hcenter := Or.inl hne
  heq := fun z hz => by
    simp only [dist₁, Rat.cast_one, Real.rpow_one, mul_one]
    exact hC' z hz

/-- The last coordinate measured from a reduced function is reduced. -/
theorem R_succ_last_sub {φ : Space n → ℝ} (hφ : R n φ) :
    R (n + 1) (fun z => z (Fin.last n) - φ (Fin.init z)) := by
  let C : Fin 3 → Set (Space (n + 1)) := ![
    {z | Fin.init z ∈ univ ∧ φ (Fin.init z) < z (Fin.last n)},
    {z | Fin.init z ∈ univ ∧ z (Fin.last n) < φ (Fin.init z)},
    {z | Fin.init z ∈ univ ∧ z (Fin.last n) = φ (Fin.init z)}]
  refine R_succ_of_cover (C := C) (fun i => ?_) (fun z => ?_) (fun i => ?_)
  · fin_cases i
    · exact ⟨univ, RSet.univ', Or.inr (Or.inr (Or.inl ⟨φ, hφ, rfl⟩))⟩
    · exact ⟨univ, RSet.univ', Or.inr (Or.inr (Or.inr (Or.inl ⟨φ, hφ, rfl⟩)))⟩
    · exact ⟨univ, RSet.univ', Or.inr (Or.inl ⟨φ, hφ, rfl⟩)⟩
  · rcases lt_trichotomy (φ (Fin.init z)) (z (Fin.last n)) with h | h | h
    · exact ⟨0, mem_univ _, h⟩
    · exact ⟨2, mem_univ _, h.symm⟩
    · exact ⟨1, mem_univ _, h⟩
  · fin_cases i
    · exact ⟨Writing.ofDist hB hφ 1 _ (fun z hz => by
        simp only [one_mul]; exact (abs_of_pos (sub_pos.mpr hz.2)).symm)
        (fun z hz => (ne_of_lt hz.2).symm)⟩
    · exact ⟨Writing.ofDist hB hφ (-1) _ (fun z hz => by
        rw [abs_of_neg (sub_neg.mpr hz.2)]; ring) (fun z hz => ne_of_lt hz.2)⟩
    · exact ⟨(Writing.ofBase hB _ (hB.const 0)).congr (fun z hz => by
        simp only [mem_ofPred_eq] at hz; simp [hz.2])⟩

theorem R_succ_last : R (n + 1) (fun z => z (Fin.last n)) := by
  have := R_succ_last_sub hB (hB.const 0)
  simpa only [sub_zero] using this

/-- Finitely many reduced functions have writings on one common cover. -/
theorem exists_common_writings {m : ℕ} {f : Fin m → Space (n + 1) → ℝ}
    (hf : ∀ i, R (n + 1) (f i)) :
    ∃ (k : ℕ) (D : Fin k → Set (Space (n + 1))), (∀ j, RCyl (R n) (D j)) ∧
      (∀ z, ∃ j, z ∈ D j) ∧ ∀ j i, Nonempty (Writing (R n) (D j) (f i)) := by
  choose k C hC hcov hW using hf
  obtain ⟨m', D, hD, hDcov, hsub⟩ := exists_common_refinement hB k C hC hcov
  refine ⟨m', D, hD, hDcov, fun j i => ?_⟩
  obtain ⟨l, hl⟩ := hsub j i
  exact ⟨(hW i l).some.restrict hl⟩

end Algebra

/-- On a cylinder with a writing, the sign of the function is the sign of the coefficient. -/
theorem Writing.sign_eq {P : (Space n → ℝ) → Prop} {C : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (W : Writing P C f) {z : Space (n + 1)} (hz : z ∈ C) :
    SignType.sign (f z) = SignType.sign (W.A (Fin.init z)) := by
  have hV : 0 < W.V (monoArgs W.θ W.c W.q z) :=
    W.hVpos _ (W.hclosure (subset_closure (mem_image_of_mem _ hz)))
  have hd : 0 < dist₁ W.θ z ^ (W.r : ℝ) := by
    rcases W.hcenter with hne | ⟨hr, _⟩
    · exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hne z hz))) _
    · simp [hr]
  rw [W.heq z hz, sign_mul, sign_mul, sign_pos hd, sign_pos hV, mul_one, mul_one]

section Algebra2

variable (hB : ReducedAlgebra (R n))
include hB

/-- A set defined by signs of reduced functions is a finite union of cylinders. -/
theorem exists_rcyl_union {S : Set (Space (n + 1))} (hS : RSet (R (n + 1)) S) :
    ∃ (m : ℕ) (D : Fin m → Set (Space (n + 1))), (∀ j, RCyl (R n) (D j)) ∧ S = ⋃ j, D j := by
  classical
  obtain ⟨k, g, hg, Q, rfl⟩ := hS
  obtain ⟨l, D, hD, hcov, hW⟩ := exists_common_writings hB hg
  let W : ∀ j i, Writing (R n) (D j) (g i) := fun j i => (hW j i).some
  let piece : Fin l × (Fin k → SignType) → Set (Space (n + 1)) := fun p =>
    D p.1 ∩ {z | Fin.init z ∈ {x | ∀ i, SignType.sign ((W p.1 i).A x) = p.2 i}}
  have hpiece (p) : RCyl (R n) (piece p) := by
    refine rcyl_inter_base (hD p.1) ?_
    have := RSet.iInter (P := R n) (fun i => RSet.sign_eq ((W p.1 i).hA) (p.2 i))
    simpa only [iInter, mem_iInter] using this.congr (by ext; simp)
  let J := {p : Fin l × (Fin k → SignType) // Q p.2}
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J, fun j => piece (e.symm j).1, fun j => hpiece _, ?_⟩
  ext z
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · intro hz
    obtain ⟨j, hj⟩ := hcov z
    let τ : Fin k → SignType := fun i => SignType.sign ((W j i).A (Fin.init z))
    have hτ : (fun i => SignType.sign (g i z)) = τ := funext fun i => (W j i).sign_eq hj
    refine ⟨e ⟨(j, τ), by rw [← hτ]; exact hz⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨hj, fun i => rfl⟩
  · rintro ⟨j, hzD, hzs⟩
    have hQ := (e.symm j).2
    have hτ : (fun i => SignType.sign (g i z)) = (e.symm j).1.2 :=
      funext fun i => ((W _ i).sign_eq hzD).trans (hzs i)
    rw [hτ]
    exact hQ

/-- The projection of a set defined by signs of reduced functions is defined by
signs of reduced functions of one fewer variable. -/
theorem rset_proj {S : Set (Space (n + 1))} (hS : RSet (R (n + 1)) S) :
    RSet (R n) {x : Space n | ∃ t, (Fin.snoc x t : Space (n + 1)) ∈ S} := by
  obtain ⟨m, D, hD, rfl⟩ := exists_rcyl_union hB hS
  choose B hBset hBeq using fun j => proj_rcyl (hD j)
  refine (RSet.iUnion hBset).congr ?_
  ext x
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj⟩
    rw [← hBeq j] at hj
    obtain ⟨t, ht⟩ := hj
    exact ⟨t, j, ht⟩
  · rintro ⟨t, j, ht⟩
    exact ⟨j, by rw [← hBeq j]; exact ⟨t, ht⟩⟩

/-- Reduced functions glue along a cover by sets defined by signs of reduced functions. -/
theorem R_succ_glue {k : ℕ} {S : Fin k → Set (Space (n + 1))} {g : Fin k → Space (n + 1) → ℝ}
    (hS : ∀ i, RSet (R (n + 1)) (S i)) (hg : ∀ i, R (n + 1) (g i)) (hcov : ∀ z, ∃ i, z ∈ S i)
    {f : Space (n + 1) → ℝ} (hf : ∀ i, ∀ z ∈ S i, f z = g i z) : R (n + 1) f := by
  classical
  choose m D hD hSD using fun i => exists_rcyl_union hB (hS i)
  obtain ⟨l, E, hE, hEcov, hEW⟩ := exists_common_writings hB hg
  let ι := (Σ i, Fin (m i)) ⊕ Fin l
  let e := Fintype.equivFin ι
  let G : ι → Set (Space (n + 1)) := Sum.elim (fun p => D p.1 p.2) E
  obtain ⟨r, F, hF, hFcov, hdec⟩ := exists_cover_deciding hB (fun j => G (e.symm j))
    (fun j => by
      rcases e.symm j with p | b
      · exact hD p.1 p.2
      · exact hE b)
  have hdec' (t : Fin r) (a : ι) : F t ⊆ G a ∨ Disjoint (F t) (G a) := by
    have := hdec t (e a)
    simpa only [Equiv.symm_apply_apply] using this
  refine R_succ_of_cover hF hFcov (fun t => ?_)
  by_cases hne : (F t).Nonempty
  · obtain ⟨z, hz⟩ := hne
    obtain ⟨i, hi⟩ := hcov z
    rw [hSD i] at hi
    obtain ⟨j, hj⟩ := mem_iUnion.mp hi
    obtain ⟨b, hb⟩ := hEcov z
    have h1 : F t ⊆ D i j := by
      rcases hdec' t (Sum.inl ⟨i, j⟩) with h | h
      · exact h
      · exact absurd hj (disjoint_left.mp h hz)
    have h2 : F t ⊆ E b := by
      rcases hdec' t (Sum.inr b) with h | h
      · exact h
      · exact absurd hb (disjoint_left.mp h hz)
    have hFS : F t ⊆ S i := fun w hw => by
      rw [hSD i]
      exact mem_iUnion.mpr ⟨j, h1 hw⟩
    exact ⟨((hEW b i).some.restrict h2).congr (fun w hw => (hf i w (hFS hw)).symm)⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    obtain ⟨b, _⟩ := hEcov 0
    have hk : Nonempty (Fin k) := ⟨(hcov 0).choose⟩
    exact ⟨((hEW b hk.some).some.restrict (by rw [hne]; exact empty_subset _)).congr
      (fun w hw => by rw [hne] at hw; exact absurd hw (notMem_empty w))⟩

/-- Cylinders are defined by signs of reduced functions one dimension higher. -/
theorem rset_succ_of_rcyl {C : Set (Space (n + 1))} (hC : RCyl (R n) C) :
    RSet (R (n + 1)) C := by
  obtain ⟨B, hBs, h⟩ := hC
  have hBlift : RSet (R (n + 1)) {z : Space (n + 1) | Fin.init z ∈ B} := by
    obtain ⟨k, g, hg, Q, rfl⟩ := hBs
    exact ⟨k, fun i z => g i (Fin.init z), fun i => R_succ_lift hB (hg i), Q, rfl⟩
  rcases h with rfl | ⟨φ, hφ, rfl⟩ | ⟨φ, hφ, rfl⟩ | ⟨ψ, hψ, rfl⟩ | ⟨φ, ψ, hφ, hψ, _, rfl⟩
  · exact hBlift
  · refine (hBlift.inter (RSet.zero (R_succ_last_sub hB hφ))).congr ?_
    ext z; simp [sub_eq_zero]
  · refine (hBlift.inter (RSet.pos (R_succ_last_sub hB hφ))).congr ?_
    ext z; simp [sub_pos]
  · refine (hBlift.inter (RSet.neg (R_succ_last_sub hB hψ))).congr ?_
    ext z; simp [sub_neg]
  · refine ((hBlift.inter (RSet.pos (R_succ_last_sub hB hφ))).inter
      (RSet.neg (R_succ_last_sub hB hψ))).congr ?_
    ext z; simp [sub_pos, sub_neg, and_assoc]

end Algebra2

end Hilbert16.SetCells.Reduced
