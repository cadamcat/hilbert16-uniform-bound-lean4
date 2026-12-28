import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Fintype.EquivFin
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.DefinableRestriction
import Hilbert16.Preparation.LocalAnalyticDefinability
import Hilbert16.Preparation.Statements
/-!
# Analytic functions on definable subsets of compact sets

Local restricted analytic graphs cover a compact set by finitely many
cubes. Restricting those graphs to any definable subset and taking their
finite union gives the original analytic function graph on that subset.
-/

namespace Hilbert16.Preparation

open Filter Set
open scoped Topology

/-- A function analytic near a compact set is definable on every definable subset of it. -/
theorem IsCompact.globallySubanalyticOn_subset_of_analyticOnNhd {n : ℕ}
    {S K : Set (Space n)} (hK : IsCompact K) (hSK : S ⊆ K)
    (hSdef : GloballySubanalytic S) {f : Space n → ℝ}
    (hf : AnalyticOnNhd ℝ f K) : GloballySubanalyticOn S f := by
  classical
  have hlocal (b : K) : ∃ c : ℝ, 0 < c ∧
      GloballySubanalytic {x : Space n | ∀ j, |x j - b.val j| ≤ c} ∧
      GloballySubanalyticOn {x : Space n | ∀ j, |x j - b.val j| ≤ c} f := by
    obtain ⟨c, hc, _hsub, hBdef, hfdef⟩ :=
      exists_common_globallySubanalyticOn_cube b.val (fun _ : Fin 1 => f)
        (fun _ => hf b.val b.property) Set.univ Filter.univ_mem
    exact ⟨c, hc, hBdef, hfdef 0⟩
  choose c hc hBdef hfdef using hlocal
  let B : K → Set (Space n) := fun b => {x | ∀ j, |x j - b.val j| ≤ c b}
  let U : K → Set (Space n) := fun b => {x | ∀ j, |x j - b.val j| < c b}
  have hU (b : K) : IsOpen (U b) := by
    have hcoordinate (j : Fin n) : IsOpen {x : Space n | |x j - b.val j| < c b} :=
      isOpen_lt (((continuous_apply j).sub continuous_const).abs) continuous_const
    convert isOpen_iInter_of_finite hcoordinate using 1
    ext x
    simp only [U, mem_ofPred_eq, mem_iInter]
  have hcover : K ⊆ ⋃ b : K, U b := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    intro j
    simpa only [sub_self, abs_zero] using hc ⟨x, hx⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU hcover
  let I := {b : K // b ∈ t}
  let G : I → Set (Space (n + 1)) := fun i =>
    {z | Fin.init z ∈ S ∩ B i.val ∧ z (Fin.last n) = f (Fin.init z)}
  have hGdef (i : I) : GloballySubanalytic (G i) :=
    (hfdef i.val).mono (hSdef.inter (hBdef i.val)) Set.inter_subset_right
  have hgraph : {z : Space (n + 1) | Fin.init z ∈ S ∧
      z (Fin.last n) = f (Fin.init z)} = ⋃ i : I, G i := by
    ext z
    constructor
    · intro hz
      obtain ⟨b, hb, hzb⟩ := Set.mem_iUnion₂.mp (ht (hSK hz.1))
      refine Set.mem_iUnion.mpr ⟨⟨b, hb⟩, ⟨⟨hz.1, ?_⟩, hz.2⟩⟩
      intro j
      exact (hzb j).le
    · intro hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      exact ⟨hi.1.1, hi.2⟩
  change GloballySubanalytic {z : Space (n + 1) | Fin.init z ∈ S ∧
    z (Fin.last n) = f (Fin.init z)}
  rw [hgraph]
  exact GloballySubanalytic.iUnion hGdef

/-- A function analytic near a compact definable set is definable on that set. -/
theorem IsCompact.globallySubanalyticOn_of_analyticOnNhd {n : ℕ}
    {K : Set (Space n)} (hK : IsCompact K) (hKdef : GloballySubanalytic K)
    {f : Space n → ℝ} (hf : AnalyticOnNhd ℝ f K) : GloballySubanalyticOn K f :=
  IsCompact.globallySubanalyticOn_subset_of_analyticOnNhd hK (Subset.refl K) hKdef hf

end Hilbert16.Preparation
