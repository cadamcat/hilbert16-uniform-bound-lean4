import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.CorrectedPrimitiveTests
import Hilbert16.CleanRoom.Tools.RelativeRealScales
/-! # Real comparisons through a common primitive presentation

Two tests on the same initial chart determine the same physical
input, retained scalar and original background values on their common
admitted room. The earlier inserted dependent rows must also keep
their actual ordinary formulas. Source: `04-calculus.tex:1121–1137`,
`05-elimination.tex:593–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {O E D : Endpoint source} (r : Retention O E) (p : Retention E D) (s : Retention O D)

/-- Commuting retained ordinary and free embeddings give the same
common root input. -/
theorem project_comp (ordinary : ∀ i, p.ordinary (r.ordinary i) = s.ordinary i)
    (free : ∀ j, p.free (r.free j) = s.free j) {𝕜 : Type}
    (x : Fin (D.n+D.k) → 𝕜) : r.project (p.project x) = s.project x := by
  funext j
  induction j using Fin.addCases with
  | left j => simp only [project,Fin.append_left,ordinary]
  | right j => simp only [project,Fin.append_right,free]

/-- Exact retained original backgrounds follow from the common root
comparisons. The earlier inserted dependent rows have an additional
ordinary formula, whose preservation supplies the remaining rows. -/
theorem commonReal_of_root_tests
    (ordinary : ∀ i, p.ordinary (r.ordinary i) = s.ordinary i)
    (free : ∀ j, p.free (r.free j) = s.free j)
    (node : ∀ i, p.node (r.node i) = s.node i)
    (slot : ∀ i, p.slot (r.slot i) = s.slot i) (all : Function.Surjective r.slot)
    (oldRoom : ∀ x ∈ E.field.core.realDomain, r.project x ∈ O.field.core.realDomain)
    (old : r.CommonReal) (new : s.CommonReal)
    (oldBg : ∀ x ∈ E.field.core.realDomain, ∀ i,
      E.field.core.realBackgroundFunction x (r.node i) = O.field.core.realBackgroundFunction (r.project x) i)
    (newBg : ∀ x ∈ D.field.core.realDomain, ∀ i,
      D.field.core.realBackgroundFunction x (s.node i) = O.field.core.realBackgroundFunction (s.project x) i)
    (insertedBg : ∀ x ∈ D.field.core.realDomain, p.project x ∈ E.field.core.realDomain →
      ∀ i, i ∉ range r.node → i ∉ range E.F.freeNode →
        D.field.core.realBackgroundFunction x (p.node i) = E.field.core.realBackgroundFunction (p.project x) i) :
    p.CommonReal := by
  apply p.commonReal_of_background
  · intro x hx hy
    have project := r.project_comp p s ordinary free x
    have oldCompare := old (p.project x) hy (oldRoom _ hy)
    have newCompare := new x hx (project ▸ oldRoom _ hy)
    exact newCompare.1.trans ((congrArg O.input project).symm.trans oldCompare.1.symm)
  · intro x hx hy j
    have project := r.project_comp p s ordinary free x
    have oldCompare := old (p.project x) hy (oldRoom _ hy)
    have newCompare := new x hx (project ▸ oldRoom _ hy)
    obtain ⟨i,rfl⟩ := all j
    rw [slot,newCompare.2.2 i,oldCompare.2.2 i,project]
  · intro x hx hy i dep
    by_cases h : i ∈ range r.node
    · obtain ⟨j,rfl⟩ := h
      rw [node,newBg x hx,oldBg _ hy,r.project_comp p s ordinary free]
    · exact insertedBg x hx hy i h dep

/-- A common real comparison and the exact selected anchor and array
receipts give the whole relative real/formal stage comparison. -/
theorem sameStage_of_common_real (sub : ℕ → ℕ) (strict : StrictMono sub)
    (anchor : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a))
    (index : ∀ a, D.index a = E.index (sub a))
    (common : p.CommonReal) (arrays : ∀ i, p.arrays i) : p.SameStage sub := by
  refine ⟨strict,Eventually.of_forall anchor,Eventually.of_forall index,?_,arrays⟩
  exact p.boxAt_of_commonReal common D.anchors.admissible (fun a => (anchor a).symm ▸ E.anchors.admissible (sub a))

#print axioms project_comp
#print axioms commonReal_of_root_tests
#print axioms sameStage_of_common_real

end Hilbert16.CleanRoom.Retention
