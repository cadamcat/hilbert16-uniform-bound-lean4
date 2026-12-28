import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.PacketCalculus.FormalRateTranslation
/-!
# Coherence of the displayed exponential monomial

Representatives are identified by the tag retained in their common room.
Equal tags give the same logarithm, background and monomial germ.
Source: 04-calculus.tex:90–100,315–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Filter
open scoped Topology

variable {m n k : ℕ} {b : Space n}

section

open Classical

/-- The original ordinary domain is unchanged by the displayed monomial. -/
theorem displayedCore_ordinaryDomain {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    (displayedCore F C γ scaleCoeff scaleRep).ordinaryDomain = C.ordinaryDomain := rfl

/-- Determinations of the displayed monomial are the retained tags. -/
theorem displayedCore_primitiveLift {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) (t : Tag) :
    (displayedCore F C γ scaleCoeff scaleRep).primitiveLift t = t := rfl

/-- Equal primitive determinations are equal retained tags. -/
theorem displayedCore_primitiveLift_injective {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {t₁ t₂ : Tag}
    (h : (displayedCore F C γ scaleCoeff scaleRep).primitiveLift t₁ =
      (displayedCore F C γ scaleCoeff scaleRep).primitiveLift t₂) :
    t₁ = t₂ :=
  (displayedCore_primitiveLift F C γ scaleCoeff scaleRep t₁).symm.trans
    (h.trans (displayedCore_primitiveLift F C γ scaleCoeff scaleRep t₂))

/-- Equal retained tags give order-zero coherence on every finite plan. -/
theorem displayedCoherence {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (D : PacketData C) :
    PacketCoherence (displayedCore F C γ scaleCoeff scaleRep) 0
      (displayedPlan F C γ scaleCoeff scaleRep D) where
  identifies := by
    intro R O ι κ A B E V _ _
    refine ⟨⟨[]⟩, ⟨[]⟩, ?_, ?_, ?_⟩
    · intro e he
      cases he
    · intro e he
      cases he
    · intro i j z a _ _ _ _ equivalent hprim _ _ _ _ r s
      have htag : (a.evaluation (E i)).lift = (a.evaluation (V j)).lift :=
        displayedCore_primitiveLift_injective F C γ scaleCoeff scaleRep hprim
      have input : (A.test i).input z = (B.test j).input z := by
        simp only [PacketTest.input, equivalent.1, equivalent.2.1]
      have contains : (A.test i).input z ∈ a.function.domain s.representative := by
        rw [input]
        exact s.contains
      filter_upwards [(a.function.domain_open r.representative).mem_nhds r.contains,
        (a.function.domain_open s.representative).mem_nhds contains] with x hx hy
      exact a.function.overlap r.representative s.representative
        (r.same_lift.trans (htag.trans s.same_lift.symm)) ⟨hx, hy⟩
  identifies_flag := by
    intro R O ι κ A B E V _ _
    refine ⟨⟨[]⟩, ⟨[]⟩, ?_, ?_, ?_⟩
    · intro e he
      cases he
    · intro e he
      cases he
    · intro i j z a _ _ _ _ equivalent hprim _ _ _ _ r s
      have htag : (a.evaluation (E i)).lift = (a.evaluation (V j)).lift :=
        displayedCore_primitiveLift_injective F C γ scaleCoeff scaleRep hprim
      have input : (A.test i).input z = (B.test j).input z := by
        simp only [PacketTest.input, equivalent.1, equivalent.2.1]
      have contains : (A.test i).input z ∈ a.function.domain s.representative := by
        rw [input]
        exact s.contains
      filter_upwards [(a.function.domain_open r.representative).mem_nhds r.contains,
        (a.function.domain_open s.representative).mem_nhds contains] with x hx hy
      exact a.function.overlap r.representative s.representative
        (r.same_lift.trans (htag.trans s.same_lift.symm)) ⟨hx, hy⟩

end

#print axioms displayedCore_ordinaryDomain
#print axioms displayedCore_primitiveLift
#print axioms displayedCore_primitiveLift_injective
#print axioms displayedCoherence

end Hilbert16.ExponentialMonomial
