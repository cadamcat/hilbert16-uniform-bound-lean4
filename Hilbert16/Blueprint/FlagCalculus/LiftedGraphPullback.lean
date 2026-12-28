import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.GraphCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.TestedSheets
/-!
# Actual lifted scalar functions on an implicit graph

A pullback representative pairs one joint graph room with one original
scalar room at the erased determination. Its domain is their actual
intersection after graph substitution.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag Lift : Type} {n k q : ℕ}

/-- Substitute the solved coordinates into the original input ordering. -/
def LiftedVectorFunction.graphInput (G : LiftedVectorFunction Lift (n + k) q)
    (r : G.Representative) (y : ComplexSpace (n + k)) : ComplexSpace ((n + q) + k) :=
  ordinaryGraphInput y (G.value r y)

theorem LiftedVectorFunction.graphInput_smooth (G : LiftedVectorFunction Lift (n + k) q)
    (r : G.Representative) : ContDiffOn ℝ (⊤ : ℕ∞) (G.graphInput r) (G.domain r) :=
  ((ordinaryGraphEquiv n k q).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
    (contDiffOn_id.prodMk (G.smooth r))

/-- Only pairs with the actual original determination are used.
Source: 04-calculus.tex:998–1004,1068–1073. -/
structure GraphPullbackRepresentative (erase : Lift → Tag)
    (G : LiftedVectorFunction Lift (n + k) q) (f : LiftedFunction Tag ((n + q) + k)) where
  graph : G.Representative
  scalar : f.Representative
  same_lift : f.tag scalar = erase (G.tag graph)

/-- Pull back the original local scalar functions, retaining every joint
graph room on which the original scalar is actually defined.
Source: 04-calculus.tex:998–1004,1068–1087. -/
def LiftedVectorFunction.pullback (G : LiftedVectorFunction Lift (n + k) q)
    (erase : Lift → Tag) (f : LiftedFunction Tag ((n + q) + k)) : LiftedFunction Lift (n + k) where
  Representative := GraphPullbackRepresentative erase G f
  tag := fun r => G.tag r.graph
  domain := fun r => G.domain r.graph ∩ G.graphInput r.graph ⁻¹' f.domain r.scalar
  domain_open := fun r => (G.graphInput_smooth r.graph).continuousOn.isOpen_inter_preimage
    (G.domain_open r.graph) (f.domain_open r.scalar)
  value := fun r y => f.value r.scalar (G.graphInput r.graph y)
  smooth := fun r => (f.smooth r.scalar).comp
    ((G.graphInput_smooth r.graph).mono inter_subset_left) (fun _ hy => hy.2)
  overlap := by
    intro r s htag y hy
    have hg := G.overlap r.graph s.graph htag ⟨hy.1.1, hy.2.1⟩
    have hi : G.graphInput r.graph y = G.graphInput s.graph y :=
      congrArg (ordinaryGraphInput y) hg
    have ht : f.tag r.scalar = f.tag s.scalar :=
      r.same_lift.trans ((congrArg erase htag).trans s.same_lift.symm)
    exact (f.overlap r.scalar s.scalar ht ⟨hy.1.2, by rw [hi]; exact hy.2.2⟩).trans
      (congrArg _ hi)

@[simp] theorem LiftedVectorFunction.pullback_domain
    (G : LiftedVectorFunction Lift (n + k) q) (erase : Lift → Tag)
    (f : LiftedFunction Tag ((n + q) + k)) (r : GraphPullbackRepresentative erase G f)
    (y : ComplexSpace (n + k)) :
    y ∈ (G.pullback erase f).domain r ↔
      y ∈ G.domain r.graph ∧ ordinaryGraphInput y (G.value r.graph y) ∈ f.domain r.scalar :=
  Iff.rfl

@[simp] theorem LiftedVectorFunction.pullback_value
    (G : LiftedVectorFunction Lift (n + k) q) (erase : Lift → Tag)
    (f : LiftedFunction Tag ((n + q) + k)) (r : GraphPullbackRepresentative erase G f)
    (y : ComplexSpace (n + k)) :
    (G.pullback erase f).value r y = f.value r.scalar (ordinaryGraphInput y (G.value r.graph y)) :=
  rfl

/-- Actual graph and original scalar samples supply actual coverage;
no additional existence or continuation predicate is required. -/
def VectorRepresentativeAt.pullback {G : LiftedVectorFunction Lift (n + k) q}
    {erase : Lift → Tag} {f : LiftedFunction Tag ((n + q) + k)}
    {lift : Lift} {y : ComplexSpace (n + k)} (g : VectorRepresentativeAt G lift y)
    (r : RepresentativeAt f (erase lift) (ordinaryGraphInput y g.value)) :
    RepresentativeAt (G.pullback erase f) lift y :=
  ⟨⟨g.representative, r.representative, r.same_lift.trans (congrArg erase g.same_lift.symm)⟩,
    ⟨g.contains, r.contains⟩, g.same_lift⟩

@[simp] theorem VectorRepresentativeAt.pullback_value
    {G : LiftedVectorFunction Lift (n + k) q} {erase : Lift → Tag}
    {f : LiftedFunction Tag ((n + q) + k)} {lift : Lift} {y : ComplexSpace (n + k)}
    (g : VectorRepresentativeAt G lift y)
    (r : RepresentativeAt f (erase lift) (ordinaryGraphInput y g.value)) :
    (g.pullback r).value = r.value := rfl

/-- Vanishing discarded inputs of the graph and original scalar are
preserved before any path is substituted. -/
theorem LiftedVectorFunction.pullback_independent
    (G : LiftedVectorFunction Lift (n + k) q) (erase : Lift → Tag)
    (f : LiftedFunction Tag ((n + q) + k)) (node : Fin k → ℕ) (depth : ℕ)
    (hf : f.IndependentBefore node depth)
    (hg : ∀ r x y, x ∈ G.domain r → y ∈ G.domain r →
      (∀ j : Fin n, x (Fin.castAdd k j) = y (Fin.castAdd k j)) →
      (∀ j : Fin k, depth ≤ node j → x (Fin.natAdd n j) = y (Fin.natAdd n j)) →
        G.value r x = G.value r y) :
    (G.pullback erase f).IndependentBefore node depth := by
  intro r x y hx hy hordinary hfree
  have heq := hg r.graph x y hx.1 hy.1 hordinary hfree
  apply hf r.scalar _ _ hx.2 hy.2
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [LiftedVectorFunction.graphInput, ordinaryGraphInput] using hordinary i
    · simpa [LiftedVectorFunction.graphInput, ordinaryGraphInput] using congrFun heq i
  · intro j hj
    simpa [LiftedVectorFunction.graphInput, ordinaryGraphInput] using hfree j hj

/-- A primitive real cutoff remains real and between zero and one on
every actual pullback room. -/
theorem LiftedVectorFunction.pullback_cutoff
    (G : LiftedVectorFunction Lift (n + k) q) (erase : Lift → Tag)
    (f : LiftedFunction Tag ((n + q) + k))
    (hf : ∀ r x, x ∈ f.domain r →
      (f.value r x).im = 0 ∧ 0 ≤ (f.value r x).re ∧ (f.value r x).re ≤ 1) :
    ∀ r y, y ∈ (G.pullback erase f).domain r →
      ((G.pullback erase f).value r y).im = 0 ∧
        0 ≤ ((G.pullback erase f).value r y).re ∧ ((G.pullback erase f).value r y).re ≤ 1 :=
  fun r y hy => hf r.scalar (G.graphInput r.graph y) hy.2

/-- Central holomorphy follows from the original central holomorphy
and the actual holomorphic joint graph on the intersected room. -/
theorem LiftedVectorFunction.pullback_holomorphic
    (G : LiftedVectorFunction Lift (n + k) q) (erase : Lift → Tag)
    (f : LiftedFunction Tag ((n + q) + k))
    (hg : ∀ r, AnalyticOnNhd ℂ (G.value r) (G.domain r))
    (hf : ∀ r, AnalyticOnNhd ℂ (f.value r) (f.domain r)) :
    ∀ r, AnalyticOnNhd ℂ ((G.pullback erase f).value r) ((G.pullback erase f).domain r) := by
  intro r
  have hinput : AnalyticOnNhd ℂ (G.graphInput r.graph) (G.domain r.graph) :=
    ((ordinaryGraphEquiv n k q).toContinuousLinearMap.analyticOnNhd Set.univ).comp
      (analyticOnNhd_id.prod (hg r.graph)) (fun _ _ => Set.mem_univ _)
  exact (hf r.scalar).comp (hinput.mono inter_subset_left) (fun _ hy => hy.2)

#print axioms LiftedVectorFunction.graphInput_smooth
#print axioms LiftedVectorFunction.pullback
#print axioms VectorRepresentativeAt.pullback
#print axioms LiftedVectorFunction.pullback_independent
#print axioms LiftedVectorFunction.pullback_cutoff
#print axioms LiftedVectorFunction.pullback_holomorphic

end Hilbert16.Blueprint
