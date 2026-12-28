import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScaleLogJets
import Hilbert16.CleanRoom.SectionScale
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.CleanRoom.Tools.CorrectedPrimitiveTests
import Hilbert16.EliminationNumerics.MonomialTools
/-! # The common real scale formulas of a retained flag

With the independent free coordinates and the retained triangular
rows fixed, the real scale values of the earlier primitive are
uniquely determined by its actual background functions. Source:
`02-flags.tex:120–158`, `04-calculus.tex:1121–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Real Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

/-- The exact equality of retained real background formulas on a
common input implies equality of the retained real scale formulas. -/
theorem realScale_of_background {x : Space (D.n+D.k)}
    (hx : x ∈ D.field.core.realDomain) (hy : p.project x ∈ E.field.core.realDomain)
    (background : ∀ i, i ∉ range E.F.freeNode → D.field.core.realBackgroundFunction x (p.node i) =
      E.field.core.realBackgroundFunction (p.project x) i) :
    ∀ i, D.field.core.realScaleFunction x (p.node i) = E.field.core.realScaleFunction (p.project x) i := by
  intro i
  suffices ∀ j : Fin E.m, i ≤ j → D.field.core.realScaleFunction x (p.node j) =
      E.field.core.realScaleFunction (p.project x) j from this i le_rfl
  apply downward_induction i
  intro j hj ih
  by_cases free : j ∈ range E.F.freeNode
  · obtain ⟨l,rfl⟩ := free
    rw [p.freeNode,Target.independent D.field.core x hx,Target.independent E.field.core (p.project x) hy]
    simp only [Retention.project,Fin.append_right]
  · have dep := p.dependent j free
    apply Real.log_injOn_pos (by rw [D.field.core.realScale_identity x hx]; exact exp_pos _)
      (by rw [E.field.core.realScale_identity _ hy]; exact exp_pos _)
    rw [Target.dependent D.field.core x hx _ dep,Target.dependent E.field.core _ hy _ free,
      background j free]
    congr 1
    let nodes := Finset.univ.map p.node.toEmbedding
    have subsum : ∑ l ∈ nodes, D.F.coefficient (p.node j) l * D.field.core.realScaleFunction x l =
        ∑ l, D.F.coefficient (p.node j) l * D.field.core.realScaleFunction x l := by
      apply Finset.sum_subset (Finset.subset_univ nodes)
      intro l _ unused
      have fresh : l ∉ range p.node := by
        rintro ⟨a,rfl⟩
        exact unused (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩)
      rw [p.unused j free l fresh,zero_mul]
    rw [← subsum]
    change (∑ l ∈ Finset.univ.map p.node.toEmbedding, D.F.coefficient (p.node j) l * D.field.core.realScaleFunction x l) = _
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro l _
    change D.F.coefficient (p.node j) (p.node l) * D.field.core.realScaleFunction x (p.node l) = _
    rw [p.coefficients j free l]
    rcases le_or_gt l j with low | high
    · rw [E.F.triangular j l low,zero_mul,zero_mul]
    · rw [ih l high]

/-- The remaining real formulas are the scalar and original input
comparisons, together with the actual retained background rows. -/
theorem commonReal_of_background
    (input : ∀ x ∈ D.field.core.realDomain, p.project x ∈ E.field.core.realDomain →
      D.input x = E.input (p.project x))
    (scalar : ∀ x ∈ D.field.core.realDomain, p.project x ∈ E.field.core.realDomain →
      ∀ i, (D.slots (p.slot i)).value x = (E.slots i).value (p.project x))
    (bg : ∀ x ∈ D.field.core.realDomain, p.project x ∈ E.field.core.realDomain →
      ∀ i, i ∉ range E.F.freeNode → D.field.core.realBackgroundFunction x (p.node i) =
        E.field.core.realBackgroundFunction (p.project x) i) : p.CommonReal := by
  intro x hx hy
  refine ⟨input x hx hy,fun i => ?_,scalar x hx hy⟩
  exact (congrFun (RealPacketField.scale_eq_real D.field x hx) (p.node i)).trans
    ((p.realScale_of_background hx hy (bg x hx hy) i).trans
      (congrFun (RealPacketField.scale_eq_real E.field (p.project x) hy) i).symm)

#print axioms realScale_of_background
#print axioms commonReal_of_background

end Hilbert16.CleanRoom.Retention
