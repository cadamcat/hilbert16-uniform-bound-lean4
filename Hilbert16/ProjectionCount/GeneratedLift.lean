import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.ExpressionRename
/-!
# Adding unused coordinates to generated systems

Lifting every equation and margin retains precisely the inverse image of the
original generated domain and zero locus under the old-coordinate projection.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem Set

variable {a n m extra : ℕ} {S : OpenSystem a n m}

/-- Append independent unused coordinates to every expression of a system. -/
def liftGenerated (more : ℕ) (G : Generated S extra) : Generated S (extra + more) where
  equations := G.equations.map (liftExpression more)
  margins := G.margins.map (liftExpression more)

/-- Lifting preserves exactly the generated domain under the old-coordinate
projection, including every divisor and strict margin. -/
theorem liftGenerated_domain_iff (more : ℕ) (G : Generated S extra)
    (z : Space (a + n + (extra + more))) :
    z ∈ (liftGenerated more G).domain ↔
      (RetainedCoordinateEmbedding.append (a + n) extra more).project z ∈ G.domain := by
  simp only [liftGenerated, Generated.domain, mem_ofPred_eq, List.forall_mem_map]
  constructor
  · rintro ⟨hz, heq, hmargin⟩
    refine ⟨by simpa only [original_coordinateProjection] using hz,
      fun f hf => (liftExpression_regularAt more f hz).mp (heq f hf), ?_⟩
    intro f hf
    obtain ⟨hr, hp⟩ := hmargin f hf
    have hfr := (liftExpression_regularAt more f hz).mp hr
    exact ⟨hfr, by simpa only [liftExpression_eval more f hz hfr] using hp⟩
  · rintro ⟨hz, heq, hmargin⟩
    have hz' : S.original (extra + more) z ∈ S.domain := by
      simpa only [original_coordinateProjection] using hz
    refine ⟨hz', fun f hf => (liftExpression_regularAt more f hz').mpr (heq f hf), ?_⟩
    intro f hf
    obtain ⟨hr, hp⟩ := hmargin f hf
    exact ⟨(liftExpression_regularAt more f hz').mpr hr,
      by simpa only [liftExpression_eval more f hz' hr] using hp⟩

/-- Lifting also retains the original equations and all added zero equations. -/
theorem liftGenerated_zeros_iff (more : ℕ) (G : Generated S extra)
    (z : Space (a + n + (extra + more))) :
    z ∈ (liftGenerated more G).zeros ↔
      (RetainedCoordinateEmbedding.append (a + n) extra more).project z ∈ G.zeros := by
  constructor
  · intro hz
    have hdom := (liftGenerated_domain_iff more G z).mp hz.1
    refine ⟨hdom, by simpa only [original_coordinateProjection] using hz.2.1, ?_⟩
    intro f hf
    have he := hz.2.2 (liftExpression more f) (List.mem_map_of_mem hf)
    simpa only [liftExpression_eval more f hz.1.1 (hdom.2.1 f hf)] using he
  · intro hz
    have hdom := (liftGenerated_domain_iff more G z).mpr hz.1
    refine ⟨hdom, by simpa only [original_coordinateProjection] using hz.2.1, ?_⟩
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    rw [liftExpression_eval more g hdom.1 (hz.1.2.1 g hg)]
    exact hz.2.2 g hg

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.liftGenerated_domain_iff
#print axioms Hilbert16.ProjectionCount.liftGenerated_zeros_iff
