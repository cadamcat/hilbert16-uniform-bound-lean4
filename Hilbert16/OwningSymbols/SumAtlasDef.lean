import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.Pending.SumAtlas
import Hilbert16.OwningSymbols.Pending.SummandRequests
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
/-!
# The sum atlas and the sum demand

The demand of a sum tail is the union of its requested part with the demands of
the two summand tails at the common summand request, with its ordinary room cut into
the terminal coefficient domains at the concrete summand-request labels. Thus the
terminal children of summand transitions at the last band are bounded by compactness.
Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The sum atlas. -/
def sumAtlas (V₁ V₂ : PacketAtlas Tag F n b) : PacketAtlas Tag F n b :=
  (sumAtlas_exists V₁ V₂).choose

theorem sumAtlas_spec (V₁ V₂ : PacketAtlas Tag F n b) :
    (sumAtlas V₁ V₂).tree = addPacketTrees V₁.tree V₂.tree ∧
      ∀ sign α, (sumAtlas V₁ V₂).raw sign α = liftedAdd (V₁.raw sign α) (V₂.raw sign α) :=
  (sumAtlas_exists V₁ V₂).choose_spec

section

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g h : Bool → LiftedFunction Tag (n + k)}
  (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)

/-- The first summand demand. -/
def firstSummandDemand (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    PacketRequest m n k b :=
  T₁.demand (summandRequest T₁.atlas T₂.atlas R) ((summandSpec T₁.atlas T₂.atlas).tail R hR)

/-- The second summand demand. -/
def secondSummandDemand (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    PacketRequest m n k b :=
  T₂.demand (summandRequest T₁.atlas T₂.atlas R) ((summandSpec T₁.atlas T₂.atlas).tail R hR)

/-- The demand of the sum tail. -/
def sumDemand (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    PacketRequest m n k b :=
  unionReq (unionReq (tailRequested p π R) (firstSummandDemand T₁ T₂ R hR))
    (secondSummandDemand T₁ T₂ R hR)

open Classical in
/-- Indices for the ordinary room cut at the summands and their retained children.
Source: 04-calculus.tex:157–158,280–313. -/
def sumCutLabels (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  R.labels ∪ summandChildLabels T₁.atlas T₂.atlas R

/-- The full sum demand with its room cut at the concrete summand-request labels.
Source: 04-calculus.tex:157–158,280–303. -/
def sumLeafDemand (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    PacketRequest m n k b :=
  leafRoomRequestSelected [T₁.atlas, T₂.atlas] (sumCutLabels T₁ T₂ R)
    (sumDemand T₁ T₂ R hR)

/-- The summands enlarge each transition budget at its own band.
Trace through that change and the two summand preparations.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem sumLeafDemand_transitions (L R : PacketRequest m n k b)
    (hL : PrefixTailRequest p π L) (hR : PrefixTailRequest p π R) :
    TransitionOrigins L.transitions R.transitions (sumLeafDemand T₁ T₂ L hL).transitions
      (sumLeafDemand T₁ T₂ R hR).transitions := by
  let S := summandRequest T₁.atlas T₂.atlas
  have h : TransitionOrigins L.transitions R.transitions (S L).transitions (S R).transitions :=
    TransitionOrigins.map (fun t => ⟨t.sign, t.band, t.prefixValues, summandBudget t.budget⟩)
      (fun _ => rfl)
  have l := (summandSpec T₁.atlas T₂.atlas).tail L hL
  have r := (summandSpec T₁.atlas T₂.atlas).tail R hR
  exact ((TransitionOrigins.identity L.transitions R.transitions).append
    (h.trans (T₁.demand_transitions _ _ l r))).append (h.trans (T₂.demand_transitions _ _ l r))

theorem sumDemand_refines_leaf (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    (sumDemand T₁ T₂ R hR).Refines (sumLeafDemand T₁ T₂ R hR) :=
  leafRoomRequestSelected_refines _ _ _

theorem sumDemand_refines (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    (tailRequested p π R).Refines (sumDemand T₁ T₂ R hR) :=
  (unionReq_refines_left _ _).trans (unionReq_refines_left _ _)

theorem firstSummandDemand_refines (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    (firstSummandDemand T₁ T₂ R hR).Refines (sumDemand T₁ T₂ R hR) :=
  (unionReq_refines_right _ _).trans (unionReq_refines_left _ _)

theorem secondSummandDemand_refines (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    (secondSummandDemand T₁ T₂ R hR).Refines (sumDemand T₁ T₂ R hR) :=
  unionReq_refines_right _ _

theorem firstSummandLeafDemand_refines (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    (firstSummandDemand T₁ T₂ R hR).Refines (sumLeafDemand T₁ T₂ R hR) :=
  (firstSummandDemand_refines T₁ T₂ R hR).trans (sumDemand_refines_leaf T₁ T₂ R hR)

theorem secondSummandLeafDemand_refines (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    (secondSummandDemand T₁ T₂ R hR).Refines (sumLeafDemand T₁ T₂ R hR) :=
  (secondSummandDemand_refines T₁ T₂ R hR).trans (sumDemand_refines_leaf T₁ T₂ R hR)

end

end Hilbert16.OwningSymbols
