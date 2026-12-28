import Hilbert16.Preparation.RootCells
import Hilbert16.Preparation.Statements
/-!
# Cylindrical partitions by ordered analytic graphs

Ordered definable analytic graphs over a common analytic base cell form
a finite cylindrical partition of their union. This gives a degree bound
for partitions of simple polynomial roots in a compact scalar window.
-/

namespace Hilbert16.Preparation

open Filter Set
open scoped Topology

/-- Initial projections below the last coordinate depend only on the image of the base projection. -/
theorem initialCoordinates_image_of_init_image_eq {n m : ℕ}
    {C : Set (Space (n + 1))} {B : Set (Space n)}
    (hinit : (fun z : Space (n + 1) => (Fin.init z : Space n)) '' C = B)
    (hm : m ≤ n) (hm' : m ≤ n + 1) :
    initialCoordinates m hm' '' C = initialCoordinates m hm '' B := by
  have hfactor : (initialCoordinates m hm' : Space (n + 1) → Space m) =
      (initialCoordinates m hm : Space n → Space m) ∘
        (fun z : Space (n + 1) => (Fin.init z : Space n)) := by
    funext z j
    rfl
  rw [hfactor, Set.image_comp, hinit]

/-- Ordered definable analytic graphs over one analytic base cell partition their union cylindrically. -/
theorem exists_ordered_graph_partition {n c : ℕ} {B : Set (Space n)}
    (hB : IsAnalyticCell B) (g : Fin c → Space n → ℝ)
    (hgdef : ∀ i, GloballySubanalyticOn B (g i))
    (hga : ∀ i, AnalyticOn ℝ (g i) B)
    (hmono : ∀ x ∈ B, StrictMono (fun i => g i x)) :
    ∃ D : AnalyticCellPartition {z : Space (n + 1) |
      Fin.init z ∈ B ∧ ∃ i, z (Fin.last n) = g i (Fin.init z)}, D.count = c := by
  let C : Fin c → Set (Space (n + 1)) := fun i =>
    {z | Fin.init z ∈ B ∧ z (Fin.last n) = g i (Fin.init z)}
  have hinit (i : Fin c) :
      (fun z : Space (n + 1) => (Fin.init z : Space n)) '' C i = B := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.1
    · intro hx
      refine ⟨(Fin.snoc x (g i x) : Space (n + 1)), ?_, ?_⟩
      · change (Fin.init (Fin.snoc x (g i x) : Space (n + 1)) ∈ B ∧ _)
        simpa only [Fin.init_snoc, Fin.snoc_last, and_true] using hx
      · simp only [Fin.init_snoc]
  have hdisjoint (i j : Fin c) (hij : i ≠ j) : Disjoint (C i) (C j) := by
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    exact hij ((hmono _ hzi.1).injective (hzi.2.symm.trans hzj.2))
  refine ⟨{ count := c
            cell := C
            analyticCell := fun i => IsAnalyticCell.graph hB (g i) (hgdef i) (hga i)
            definableCell := hgdef
            cover := ?_
            disjoint := hdisjoint
            cylindrical := ?_ }, rfl⟩
  · intro z
    constructor
    · rintro ⟨hz, i, hi⟩
      exact ⟨i, hz, hi⟩
    · rintro ⟨i, hz, hi⟩
      exact ⟨hz, i, hi⟩
  · intro m hm i j
    by_cases hmn : m ≤ n
    · left
      rw [initialCoordinates_image_of_init_image_eq (hinit i) hmn hm,
        initialCoordinates_image_of_init_image_eq (hinit j) hmn hm]
    · have hnm : n + 1 ≤ m := Nat.succ_le_of_lt (Nat.lt_of_not_ge hmn)
      have heq : m = n + 1 := le_antisymm hm hnm
      subst m
      have hid : (initialCoordinates (n + 1) hm : Space (n + 1) → Space (n + 1)) = id := by
        funext z k
        rfl
      simp only [hid, Set.image_id]
      by_cases hij : i = j
      · exact Or.inl (congrArg C hij)
      · exact Or.inr (hdisjoint i j hij)

/-- A definable family of simple interior polynomial roots over an analytic base cell has
a cylindrical analytic partition with at most the degree bound many cells. -/
theorem IsAnalyticCell.exists_polynomial_root_partition {n d : ℕ}
    {P : Space n → Polynomial ℝ} {B : Set (Space n)} {K : Set ℝ}
    (hB : IsAnalyticCell B) (hBdef : GloballySubanalytic B)
    (hcoeff : ∀ k, AnalyticOnNhd ℝ (fun x => (P x).coeff k) B)
    (hdeg : ∀ a ∈ B, ∀ᶠ x in 𝓝 a, (P x).natDegree ≤ d)
    (hne : ∀ a ∈ B, P a ≠ 0) (hK : IsCompact K)
    (hsimple : ∀ a ∈ B, ∀ b ∈ K,
      (P a).eval b = 0 → (P a).derivative.eval b ≠ 0)
    (hinterior : ∀ a ∈ B, ∀ b ∈ K,
      (P a).eval b = 0 → b ∈ interior K)
    (hrelation : GloballySubanalytic {z : Space (n + 1) |
      Fin.init z ∈ B ∧ z (Fin.last n) ∈ K ∧
        (P (Fin.init z)).eval (z (Fin.last n)) = 0}) :
    ∃ D : AnalyticCellPartition {z : Space (n + 1) |
      Fin.init z ∈ B ∧ z (Fin.last n) ∈ K ∧
        (P (Fin.init z)).eval (z (Fin.last n)) = 0}, D.count ≤ d := by
  obtain ⟨c, g, hcard, hg, hsheets⟩ :=
    hB.exists_ordered_polynomial_root_cells hBdef hcoeff hdeg hne hK hsimple hinterior hrelation
  obtain ⟨D, hD⟩ := exists_ordered_graph_partition hB g (fun i => (hg i).1)
    (fun i => (hg i).2.1.analyticOn) (fun x hx => (hsheets x hx).1)
  have hset : {z : Space (n + 1) | Fin.init z ∈ B ∧
      ∃ i, z (Fin.last n) = g i (Fin.init z)} =
      {z : Space (n + 1) | Fin.init z ∈ B ∧ z (Fin.last n) ∈ K ∧
        (P (Fin.init z)).eval (z (Fin.last n)) = 0} := by
    ext z
    constructor
    · rintro ⟨hz, i, hi⟩
      have hr := (hsheets (Fin.init z) hz).2.1 i
      rw [← hi] at hr
      exact ⟨hz, hr⟩
    · rintro ⟨hz, htK, htroot⟩
      obtain ⟨i, hi⟩ := ((hsheets (Fin.init z) hz).2.2 _ htK).mp htroot
      exact ⟨hz, i, hi.symm⟩
  rw [← hset]
  exact ⟨D, by rw [hD]; exact hcard⟩

end Hilbert16.Preparation
