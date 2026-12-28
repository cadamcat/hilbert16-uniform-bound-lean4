import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.CorrectedPrimitiveTests
import Hilbert16.CleanRoom.Tools.RelativeNearReal
import Hilbert16.CleanRoom.Tools.RelativeRootArrays
/-! # The real and formal comparisons of two actual primitive tests

The common root tests determine the relative terminal arrays. A
fixed ordinary neighborhood on which the earlier inserted background
germs agree then gives the full relative real and formal stage receipt.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:593–605`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {O E D : Endpoint source} (r : Retention O E) (p : Retention E D) (s : Retention O D)

/-- The selected arrays of all old scalar slots are retained by a
relative insertion built over the same original tested expression. -/
theorem arrays_all_of_common_root (ordinary : ∀ i, p.ordinary (r.ordinary i) = s.ordinary i)
    (node : ∀ i, p.node (r.node i) = s.node i)
    (slot : ∀ i, p.slot (r.slot i) = s.slot i) (all : Function.Surjective r.slot)
    (old : ∀ i, r.arrays i) (new : ∀ i, s.arrays i) : ∀ j, p.arrays j := by
  intro j
  obtain ⟨i,rfl⟩ := all j
  exact r.arrays_of_common_root p s ordinary node slot (old i) (new i)

/-- All the real and formal fields of the actual relative stage
comparison follow from the common root tests and the local inserted
background comparison on the common admitted room. -/
theorem sameStage_of_common_root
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
    (insertedBg : ∀ᶠ u in 𝓝 D.b, ∀ i, i ∉ range r.node → i ∉ range E.F.freeNode →
      ∀ x ∈ D.field.core.realDomain, p.project x ∈ E.field.core.realDomain →
      D.field.ordinaryInput x = u →
      D.field.core.realBackgroundFunction x (p.node i) = E.field.core.realBackgroundFunction (p.project x) i)
    (oldArrays : ∀ i, r.arrays i) (newArrays : ∀ i, s.arrays i)
    (sub : ℕ → ℕ) (strict : StrictMono sub)
    (anchor : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a))
    (index : ∀ a, D.index a = E.index (sub a)) :
    p.SameStage sub ∧ p.CommonRealNear := by
  have common := p.commonRealNear_of_root_tests r s ordinary free node slot all oldRoom old new oldBg newBg insertedBg
  exact ⟨p.sameStage_of_commonRealNear sub strict anchor index common
    (r.arrays_all_of_common_root p s ordinary node slot all oldArrays newArrays),common⟩

#print axioms arrays_all_of_common_root
#print axioms sameStage_of_common_root

end Hilbert16.CleanRoom.Retention
