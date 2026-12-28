import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CoarseFloorSize
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.SingleThicknessAssembly
/-! # The negligible normalized value on the retested initial chart

The new ordinary backgrounds do not change the retained sample of
an old formula. Hence the selected normalized value is negligible
for the realized width already on the retested initial chart.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:636–649,691–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X W J : Endpoint source}
  {p : Retention X J} {s : ℕ → ℕ}

/-- The selected samples of any old formula agree under a retested start. -/
theorem Starts.formula_samples (h : p.Starts s) (f : PacketFormula (X.d+1) X.n X.m X.k) :
    J.history.value (p.raise f) ∘ J.anchors.point =ᶠ[atTop]
      X.history.value f ∘ X.anchors.point ∘ s := by
  rcases h with ⟨rfl,ep,rfl⟩ | ⟨step,_⟩
  · obtain rfl := eq_of_heq ep
    apply Eventually.of_forall
    intro a
    have sameAt (x : Space (X.n+X.k)) : (Retention.identity X).matchesAt x := by
      unfold matchesAt
      rw [Retention.identity_project]
      constructor <;> intro i <;> rfl
    have h := (Retention.identity X).formula_germ
      (Eventually.of_forall sameAt : ∀ᶠ z in 𝓝 (X.anchors.point a), (Retention.identity X).matchesAt z) f
    simpa only [Function.comp_apply,Retention.identity_project,id_eq] using h.self_of_nhds
  · have read := step.1.values f
    filter_upwards [read,step.1.2.1] with a ha hit
    have eq := ha.self_of_nhds
    rw [hit] at eq
    exact eq

/-- Negligibility of the last normalized coordinate after the active
block is equivalently a bound on the actual raised formula at the
retained initial reference inputs. -/
theorem Starts.normalized_negligible (h : p.Starts s) (B : Segment X X W)
    (plain : B.Plain) (hits : B.Hits) (i : Fin (X.d+1)) (l : ℕ) (dim : W.n = l+1)
    (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (read : ∀ x ∈ W.field.core.realDomain,
      X.history.value (X.division i nz) (B.input x) =
        x (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))))
    (v : ℕ → ℕ) (clock : s = X.indexAt W B.earlier ∘ v)
    (w : StageWidth J)
    (small : ∀ M : ℕ, ∀ᶠ a in atTop,
      |W.anchors.point (v a) (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))| ≤
        w.current J (J.anchors.point a) ^ M) :
    ∀ M : ℕ, ∀ᶠ a in atTop,
      |J.history.value (p.raise (X.division i nz)) (J.anchors.point a)| ≤
        w.current J (J.anchors.point a) ^ M := by
  intro M
  filter_upwards [h.formula_samples (X.division i nz),small M] with a value bound
  have eq := read (W.anchors.point (v a)) (W.anchors.admissible (v a))
  rw [hits.exact_hit,plain.index] at eq
  change J.history.value (p.raise (X.division i nz)) (J.anchors.point a) =
    X.history.value (X.division i nz) (X.anchors.point (s a)) at value
  rw [clock,Function.comp_apply,eq] at value
  rw [value]
  exact bound

#print axioms Starts.formula_samples
#print axioms Starts.normalized_negligible

end Hilbert16.CleanRoom.Retention
