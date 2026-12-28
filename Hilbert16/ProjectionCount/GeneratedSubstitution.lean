import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.ExpressionSubstitution
/-!
# Flattening generated analytic systems

Substituting expressions into a retained base system preserves the full domain
and zero locus. A homeomorphism of the full ambient spaces also preserves
isolated points, so absolute isolated-zero finiteness descends through such
substitutions.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem Set

/-- Isolation in a set is preserved by a homeomorphism of its ambient space. -/
theorem isIsolated_preimage_homeomorph_iff {d e : ℕ}
    (E : Space d ≃ₜ Space e) (s : Set (Space e)) (x : Space d) :
    IsIsolated (E ⁻¹' s) x ↔ IsIsolated s (E x) := by
  constructor
  · rintro ⟨hx, W, hW, hxW, huniq⟩
    refine ⟨hx, E '' W, E.isOpenMap W hW, mem_image_of_mem E hxW, ?_⟩
    intro y hy hyW
    obtain ⟨z, hz, rfl⟩ := hyW
    exact congrArg E (huniq z hy hz)
  · rintro ⟨hx, W, hW, hxW, huniq⟩
    refine ⟨hx, E ⁻¹' W, hW.preimage E.continuous, hxW, ?_⟩
    intro y hy hyW
    exact E.injective (huniq (E y) hy hyW)

theorem isolatedPoints_preimage_homeomorph {d e : ℕ}
    (E : Space d ≃ₜ Space e) (s : Set (Space e)) :
    isolatedPoints (E ⁻¹' s) = E ⁻¹' isolatedPoints s := by
  ext x
  exact isIsolated_preimage_homeomorph_iff E s x

theorem finite_isolatedPoints_preimage_homeomorph {d e : ℕ}
    (E : Space d ≃ₜ Space e) (s : Set (Space e))
    (hs : (isolatedPoints s).Finite) :
    (isolatedPoints (E ⁻¹' s)).Finite := by
  rw [isolatedPoints_preimage_homeomorph]
  exact hs.preimage fun _ _ _ _ h => E.injective h

namespace ExpressionSubstitution

variable {a n m extra b k l more : ℕ} {S : OpenSystem a n m} {T : OpenSystem b k l}

/-- Keep the base equations and restrictions and append the translated equations
and restrictions of a later generated system. -/
def flatten (σ : ExpressionSubstitution T S extra more)
    (B : Generated S extra) (G : Generated T more) : Generated S extra where
  equations := B.equations ++ G.equations.map σ.translate
  margins := B.margins ++ G.margins.map σ.translate

/-- The flattened domain consists of the base domain and all translated
regularity and strict positivity conditions. -/
theorem mem_flatten_domain_iff (σ : ExpressionSubstitution T S extra more)
    (B : Generated S extra) (G : Generated T more) (w : Space (a + n + extra)) :
    w ∈ (σ.flatten B G).domain ↔ w ∈ B.domain ∧
      (∀ f ∈ G.equations, (σ.translate f).RegularAt w) ∧
      (∀ f ∈ G.margins, (σ.translate f).RegularAt w ∧ 0 < (σ.translate f).eval w) := by
  simp only [flatten, Generated.domain, mem_setOf_eq, List.mem_append, or_imp,
    forall_and, List.forall_mem_map]
  tauto

/-- Exact retention of the base domain makes expression substitution preserve
the domain of every later generated system. -/
theorem flatten_domain_iff (σ : ExpressionSubstitution T S extra more)
    (B : Generated S extra) (G : Generated T more)
    (hB : ∀ z, σ.coordinates z ∈ B.domain ↔ T.original more z ∈ T.domain)
    (z : Space (b + k + more)) :
    σ.coordinates z ∈ (σ.flatten B G).domain ↔ z ∈ G.domain := by
  rw [σ.mem_flatten_domain_iff B G]
  constructor
  · rintro ⟨hbase, heq, hmargin⟩
    have hz := (hB z).mp hbase
    refine ⟨hz, fun f hf => (σ.translate_regularAt f hz).mp (heq f hf), ?_⟩
    intro f hf
    obtain ⟨hr, hp⟩ := hmargin f hf
    have hfr := (σ.translate_regularAt f hz).mp hr
    exact ⟨hfr, by simpa only [σ.translate_eval f hz hfr] using hp⟩
  · intro hz
    refine ⟨(hB z).mpr hz.1, fun f hf => (σ.translate_regularAt f hz.1).mpr
      (hz.2.1 f hf), ?_⟩
    intro f hf
    obtain ⟨hr, hp⟩ := hz.2.2 f hf
    exact ⟨(σ.translate_regularAt f hz.1).mpr hr,
      by simpa only [σ.translate_eval f hz.1 hr] using hp⟩

/-- Exact retention of the base zeros makes substitution preserve the complete
zero locus, including all source equations and restrictions. -/
theorem flatten_zeros_iff (σ : ExpressionSubstitution T S extra more)
    (B : Generated S extra) (G : Generated T more)
    (hB : ∀ z, σ.coordinates z ∈ B.domain ↔ T.original more z ∈ T.domain)
    (hBzero : ∀ z, σ.coordinates z ∈ B.zeros ↔ T.original more z ∈ T.zeros)
    (z : Space (b + k + more)) :
    σ.coordinates z ∈ (σ.flatten B G).zeros ↔ z ∈ G.zeros := by
  constructor
  · intro hz
    have hdom := (σ.flatten_domain_iff B G hB z).mp hz.1
    have hbase : σ.coordinates z ∈ B.zeros :=
      ⟨(hB z).mpr hdom.1, hz.2.1,
        fun f hf => hz.2.2 f (List.mem_append_left _ hf)⟩
    refine ⟨hdom, ((hBzero z).mp hbase).2, ?_⟩
    intro f hf
    have he := hz.2.2 (σ.translate f)
      (List.mem_append_right _ (List.mem_map_of_mem hf))
    simpa only [σ.translate_eval f hdom.1 (hdom.2.1 f hf)] using he
  · intro hz
    have hbase := (hBzero z).mpr (show T.original more z ∈ T.zeros from ⟨hz.1.1, hz.2.1⟩)
    refine ⟨(σ.flatten_domain_iff B G hB z).mpr hz.1, hbase.2.1, ?_⟩
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hbase.2.2 f hf
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      rw [σ.translate_eval g hz.1.1 (hz.1.2.1 g hg)]
      exact hz.2.2 g hg

theorem flatten_zeros_preimage (σ : ExpressionSubstitution T S extra more)
    (B : Generated S extra) (G : Generated T more)
    (hB : ∀ z, σ.coordinates z ∈ B.domain ↔ T.original more z ∈ T.domain)
    (hBzero : ∀ z, σ.coordinates z ∈ B.zeros ↔ T.original more z ∈ T.zeros) :
    G.zeros = σ.coordinates ⁻¹' (σ.flatten B G).zeros := by
  ext z
  exact (σ.flatten_zeros_iff B G hB hBzero z).symm

/-- Absolute isolated-zero finiteness of the source grammar applies to any
system flattened into it by a substitution retaining the base locus exactly. -/
theorem finite_isolatedPoints_of_flatten (σ : ExpressionSubstitution T S extra more)
    (B : Generated S extra) (G : Generated T more)
    (hB : ∀ z, σ.coordinates z ∈ B.domain ↔ T.original more z ∈ T.domain)
    (hBzero : ∀ z, σ.coordinates z ∈ B.zeros ↔ T.original more z ∈ T.zeros)
    (hS : S.AbsoluteZeroClosure) : (isolatedPoints G.zeros).Finite := by
  rw [σ.flatten_zeros_preimage B G hB hBzero]
  exact finite_isolatedPoints_preimage_homeomorph σ.coordinates.toHomeomorph _
    (hS extra (σ.flatten B G))

end ExpressionSubstitution

/-- A system inherits absolute zero closure when all its retained extensions
have expression substitutions and exact generated base realizations. -/
theorem absoluteZeroClosure_of_substitutions {a n m b k l : ℕ}
    {S : OpenSystem a n m} {T : OpenSystem b k l} (hS : S.AbsoluteZeroClosure)
    (h : ∀ more : ℕ, ∃ extra : ℕ, ∃ σ : ExpressionSubstitution T S extra more,
      ∃ B : Generated S extra,
        (∀ z, σ.coordinates z ∈ B.domain ↔ T.original more z ∈ T.domain) ∧
        (∀ z, σ.coordinates z ∈ B.zeros ↔ T.original more z ∈ T.zeros)) :
    T.AbsoluteZeroClosure := by
  intro more G
  obtain ⟨extra, σ, B, hB, hBzero⟩ := h more
  exact σ.finite_isolatedPoints_of_flatten B G hB hBzero hS

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.isIsolated_preimage_homeomorph_iff
#print axioms Hilbert16.ProjectionCount.ExpressionSubstitution.flatten_domain_iff
#print axioms Hilbert16.ProjectionCount.ExpressionSubstitution.flatten_zeros_iff
#print axioms Hilbert16.ProjectionCount.ExpressionSubstitution.finite_isolatedPoints_of_flatten
#print axioms Hilbert16.ProjectionCount.absoluteZeroClosure_of_substitutions
