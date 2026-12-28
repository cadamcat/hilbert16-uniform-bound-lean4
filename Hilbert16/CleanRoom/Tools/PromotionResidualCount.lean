import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.PromotionLiftAssembly
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The single exogenous coordinate of a promoted floor

The coarse member's exogenous list is precisely the complement of
its retained active inputs. Therefore a plan that adds one
independent degree has exactly one exogenous coordinate in every
such member of the family. Source: `05-elimination.tex:836–845,1009–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I J E : Endpoint source} {C : Segment X J E} (L : Layout C e r) (p : Retention I J)

/-- Cardinality of the complement of the retained active inputs. -/
theorem exogenous_count_of_complement
    (added : ∀ j, j ∈ range L.exogenous ↔ j ∉ range p.position) :
    I.n + I.k + e = J.n + J.k := by
  let assign : Fin (I.n+I.k) ⊕ Fin e → Fin (J.n+J.k) := Sum.elim p.position L.exogenous
  have injection : Function.Injective assign := by
    rintro (a | b) (c | d) eq
    · exact congrArg Sum.inl (p.position_injective eq)
    · have h : L.exogenous d ∈ range p.position := ⟨a,eq⟩
      exact ((added _).mp ⟨d,rfl⟩ h).elim
    · have h : L.exogenous b ∈ range p.position := ⟨c,eq.symm⟩
      exact ((added _).mp ⟨b,rfl⟩ h).elim
    · exact congrArg Sum.inr (L.exogenous.injective eq)
  have surjective : Function.Surjective assign := by
    intro j
    by_cases h : j ∈ range p.position
    · obtain ⟨a,rfl⟩ := h
      exact ⟨Sum.inl a,rfl⟩
    · obtain ⟨a,rfl⟩ := (added j).mpr h
      exact ⟨Sum.inr a,rfl⟩
  simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_congr (Equiv.ofBijective assign ⟨injection,surjective⟩)

/-- Every measured member on a one-residual realization has one
exogenous slot, and its location is the unique added position. -/
theorem exogenous_one_of_residual (R : FloorPlan I) (one : R.OneResidual)
    (ordinary : J.n = R.extension.ordinaryCount) (free : J.k = R.extension.freeCount)
    (added : ∀ j, j ∈ range L.exogenous ↔ j ∉ range p.position) : e = 1 := by
  have size := L.exogenous_count_of_complement p added
  rw [ordinary,free,one] at size
  omega

#print axioms exogenous_count_of_complement
#print axioms exogenous_one_of_residual

end Hilbert16.CleanRoom.Layout
