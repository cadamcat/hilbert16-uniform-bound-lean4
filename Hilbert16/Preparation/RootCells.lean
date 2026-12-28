import Hilbert16.Preparation.Cells
import Hilbert16.Preparation.ConnectedRootGraphs
import Hilbert16.Preparation.DefinableRootGraphs
import Hilbert16.Preparation.Statements
/-!
# Analytic root cells over an analytic base cell

Simple interior roots in a compact scalar window define finitely many
ordered analytic graph cells over a given analytic base cell, provided
the base and its root relation are definable.
-/

namespace Hilbert16.Preparation

open Filter Set
open scoped Topology

/-- Every analytic cylindrical cell is nonempty. -/
theorem IsAnalyticCell.nonempty {n : ℕ} {C : Set (Space n)}
    (hC : IsAnalyticCell C) : C.Nonempty := by
  induction hC with
  | point => exact ⟨0, mem_univ _⟩
  | @graph n B hB f hf ha ih =>
      obtain ⟨x, hx⟩ := ih
      exact ⟨Fin.snoc x (f x), by simpa using And.intro hx (rfl : f x = f x)⟩
  | @band n B hB f g hf hg haf hag hlt ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨t, hlo, hhi⟩ := exists_between (hlt x hx)
      exact ⟨Fin.snoc x t, by simpa using And.intro hx (And.intro hlo hhi)⟩
  | @upperRegion n B hB f hf ha ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨t, ht⟩ := exists_gt (f x)
      exact ⟨Fin.snoc x t, by simpa using And.intro hx ht⟩
  | @lowerRegion n B hB f hf ha ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨t, ht⟩ := exists_lt (f x)
      exact ⟨Fin.snoc x t, by simpa using And.intro hx ht⟩
  | @cylinder n B hB ih =>
      obtain ⟨x, hx⟩ := ih
      exact ⟨Fin.snoc x 0, by simpa using hx⟩

/-- A definable simple-root relation over an analytic cell splits into at most the degree
bound many ordered analytic graph cells. -/
theorem IsAnalyticCell.exists_ordered_polynomial_root_cells {n d : ℕ}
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
    ∃ (c : ℕ) (g : Fin c → Space n → ℝ), c ≤ d ∧
      (∀ i, GloballySubanalyticOn B (g i) ∧ AnalyticOnNhd ℝ (g i) B ∧
        IsAnalyticCell {z : Space (n + 1) |
          Fin.init z ∈ B ∧ z (Fin.last n) = g i (Fin.init z)}) ∧
      ∀ x ∈ B, StrictMono (fun i => g i x) ∧
        (∀ i, g i x ∈ K ∧ (P x).eval (g i x) = 0) ∧
        ∀ t ∈ K, (P x).eval t = 0 ↔ ∃ i, g i x = t := by
  obtain ⟨c, g, hcard, hga, hsheets⟩ :=
    exists_ordered_analytic_root_graphs_on_preconnected hB.isPreconnected hB.nonempty
      hcoeff hdeg hne hK hsimple hinterior
  let R : Set (Space (n + 1)) := {z | Fin.init z ∈ B ∧ z (Fin.last n) ∈ K ∧
    (P (Fin.init z)).eval (z (Fin.last n)) = 0}
  have hfibers : ∀ x ∈ B, ∀ t : ℝ, Fin.snoc x t ∈ R ↔ ∃ j, g j x = t := by
    intro x hx t
    change (Fin.init (Fin.snoc x t : Space (n + 1)) ∈ B ∧ _) ↔ _
    simp only [Fin.init_snoc, Fin.snoc_last]
    constructor
    · rintro ⟨_, htK, htroot⟩
      exact ((hsheets x hx).2.2 t htK).mp htroot
    · rintro ⟨j, rfl⟩
      exact ⟨hx, (hsheets x hx).2.1 j⟩
  have hgdef (i : Fin c) : GloballySubanalyticOn B (g i) :=
    globallySubanalyticOn_of_ordered_fibers hBdef hrelation g
      (fun x hx => (hsheets x hx).1) hfibers i
  refine ⟨c, g, hcard, ?_, hsheets⟩
  intro i
  exact ⟨hgdef i, hga i, IsAnalyticCell.graph hB (g i) (hgdef i) (hga i).analyticOn⟩

end Hilbert16.Preparation
