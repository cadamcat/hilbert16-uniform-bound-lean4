import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyCoherence
import Hilbert16.FramePolynomial.Pending.FramePolyPlanned
import Hilbert16.FramePolynomial.Pending.FramePolyRoom
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Plan
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Packet data from frame polynomial path data

Source: 03-separation.tex:78–112,149–204; 04-calculus.tex:95–127,245–313.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- Assemble polynomial packet data from availability and uniform forward production
on the same plan, with the growth function of the joint estimates.
Source: 03-separation.tex:78–112,149–204; 04-calculus.tex:95–127,245–313. -/
theorem framePolyData_of_path {C : PacketCore Tag F n b} (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g)
    (V' : PacketAvailability (framePolyCore A p) (framePolyPlan A p D prepare refines Q hQ))
    (U : UniformForwardAnchorProduction (framePolyCore A p)
      (framePolyPlan A p D prepare refines Q hQ) V') (hUg : U.growthBound = g) :
    ∃ data : PacketData (framePolyCore A p),
      Nonempty (PacketPathSupply (framePolyCore A p) data) := by
  classical
  obtain ⟨resp, htr, hbg, hgrow⟩ := framePolyPlannedEstimates_exists
    D Src prepare refines L.plannedSeeds W L A index hindex p Q g hQ hrule
  let data : PacketData (framePolyCore A p) := {
    regime := { polyOrdinaryRegime A p D with }
    plan := framePolyPlan A p D prepare refines Q hQ
    coherenceOrder := polyCoherenceOrder A p D
    coherence := framePolyCoherence A p D _
    availability := V'
    uniform_forward_anchors := U
    ordinary_room := framePolyPlan_ordinaryRoom A p D prepare refines Q hQ
    independent_tests := fun R targets => by
      obtain ⟨I, _⟩ := V'.through_anchors R targets
      exact ⟨I⟩
    familyRooms := framePolyFamilyRooms D prepare refines A p Q hQ
    carrier := D.carrier.transfer _ (PacketCalculus.polyRealDomain_subset A) (fun _ _ => rfl) fun _ _ => rfl
    familyReserve := fun R => D.familyReserve (framePolyBase prepare (Q (framePolyControlPlan A p D R).working) R)
    familyReserve_nonnegative := fun R => D.familyReserve_nonnegative
      (framePolyBase prepare (Q (framePolyControlPlan A p D R).working) R)
    familyRooms_angular := framePolyFamilyRooms_angular D prepare refines A p Q hQ
    planned_response := resp
    planned_transition := htr
    planned_background := hbg
    planned_growth := fun R κ T h hr E J hJ => by
      change PacketLabelGrowth _ _ J (U.growthBound J)
      rw [hUg]
      exact hgrow R κ T h hr E J hJ }
  exact ⟨data, ⟨data.pathSupply⟩⟩


end Hilbert16.FramePolynomial
