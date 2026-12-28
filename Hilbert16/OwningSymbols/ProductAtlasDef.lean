import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.FactorRequests
import Hilbert16.OwningSymbols.Pending.ProductAtlas
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# The product atlas and the product demand

The demand of a product tail is the union of its requested part with the demands
of the two factor tails at the factor requests, with its ordinary room cut into the
terminal coefficient domains at the concrete factor-request labels. Thus the
terminal children of factor transitions at the last band are bounded by compactness.
Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The chosen product atlas of two normal atlases. -/
def productAtlas {p : Fin m} {π π' : Space p.val} {V₁ V₂ : PacketAtlas Tag F n b}
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂) : PacketAtlas Tag F n b :=
  (productAtlas_exists hN₁ hN₂).choose

theorem productAtlas_spec {p : Fin m} {π π' : Space p.val} {V₁ V₂ : PacketAtlas Tag F n b}
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂) :
    (productAtlas hN₁ hN₂).tree = rawProductTree V₁.tree V₂.tree ∧
      (∀ sign, (productAtlas hN₁ hN₂).raw sign ⟨p.castSucc, π + π'⟩ =
        liftedMul (V₁.raw sign ⟨p.castSucc, π⟩) (V₂.raw sign ⟨p.castSucc, π'⟩)) ∧
      ∀ sign (d : Fin (m + 1)) (μ : Space d.val),
        (⟨d, μ⟩ : PacketLabel m) ≠ ⟨p.castSucc, π + π'⟩ →
          (productAtlas hN₁ hN₂).raw sign ⟨d, μ⟩ =
            liftedRawProduct V₁.coefficientFamily V₂.coefficientFamily sign d μ :=
  (productAtlas_exists hN₁ hN₂).choose_spec

/-- An evaluation of the product atlas is a product of factor evaluations: on its domain
the factor evaluations cover the root factors (at the root) or the whole fiber (elsewhere),
and off its domain its jets vanish. -/
def ProductEvalSpec {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b} (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {S₁ S₂ S : PacketRequest m n k b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (L₁ : TailEvalOn S₁ V₁ E) (L₂ : TailEvalOn S₂ V₂ E)
    (L : TailEvalOn S (productAtlas hN₁ hN₂) E) : Prop :=
  (∀ sign z, z ∈ L.domain sign ⟨p.castSucc, π + π'⟩ →
    z ∈ L₁.domain sign ⟨p.castSucc, π⟩ ∧ z ∈ L₂.domain sign ⟨p.castSucc, π'⟩) ∧
  (∀ sign (d : Fin (m + 1)) (μ : Space d.val), (⟨d, μ⟩ : PacketLabel m) ≠ ⟨p.castSucc, π + π'⟩ →
    ∀ z, z ∈ L.domain sign ⟨d, μ⟩ → ∀ q ∈ prodFiber V₁ V₂ sign d μ,
      z ∈ L₁.domain sign ⟨d, q.1⟩ ∧ z ∈ L₂.domain sign ⟨d, q.2⟩) ∧
  ∀ sign α word z, z ∉ L.domain sign α → (L.raw sign α).jet word z = 0

/-- The domains of a product evaluation are fixed by those of the factor evaluations: the
intersection of the two root domains at the root, and elsewhere the intersection over the raw
product fiber. Source: 04-calculus.tex:93–109,245–268. -/
def ProductEvalDomains {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b} (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {S₁ S₂ S : PacketRequest m n k b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (L₁ : TailEvalOn S₁ V₁ E) (L₂ : TailEvalOn S₂ V₂ E)
    (L : TailEvalOn S (productAtlas hN₁ hN₂) E) : Prop :=
  (∀ sign, L.domain sign ⟨p.castSucc, π + π'⟩ =
    L₁.domain sign ⟨p.castSucc, π⟩ ∩ L₂.domain sign ⟨p.castSucc, π'⟩) ∧
  ∀ sign (d : Fin (m + 1)) (μ : Space d.val), (⟨d, μ⟩ : PacketLabel m) ≠ ⟨p.castSucc, π + π'⟩ →
    L.domain sign ⟨d, μ⟩ =
      ⋂ q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign d μ,
        L₁.domain sign ⟨d, q.val.1⟩ ∩ L₂.domain sign ⟨d, q.val.2⟩

section

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π π' : Space p.val}
  {g h : Bool → LiftedFunction Tag (n + k)}
  (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
  (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)

/-- The left factor demand. -/
def leftDemand (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R) :
    PacketRequest m n k b :=
  T₁.demand (factorRequest T₁.atlas T₂.atlas true R) ((factorSpec hN₁ hN₂).tail true R hR)

/-- The right factor demand. -/
def rightDemand (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R) :
    PacketRequest m n k b :=
  T₂.demand (factorRequest T₁.atlas T₂.atlas false R) ((factorSpec hN₁ hN₂).tail false R hR)

/-- The demand of the product tail. -/
def productDemand (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R) :
    PacketRequest m n k b :=
  unionReq (unionReq (tailRequested p (π + π') R) (leftDemand T₁ T₂ hN₁ hN₂ R hR))
    (rightDemand T₁ T₂ hN₁ hN₂ R hR)

open Classical in
/-- Labels at which the outer product construction uses its factors.
Source: 04-calculus.tex:157–158,280–313. -/
def productCutLabels (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  factorCutLabels T₁.atlas T₂.atlas true p π R ∪
    factorCutLabels T₁.atlas T₂.atlas false p π' R

/-- The full product demand with its room cut at the concrete factor-request labels.
Source: 04-calculus.tex:157–158,280–303. -/
def productLeafDemand (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R) :
    PacketRequest m n k b :=
  leafRoomRequestSelected [T₁.atlas, T₂.atlas] (productCutLabels T₁ T₂ R)
    (productDemand T₁ T₂ hN₁ hN₂ R hR)

/-- The finite product fiber expands each transition separately at
its owning band, before the two factor preparations.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem productLeafDemand_transitions (L R : PacketRequest m n k b)
    (hL : PrefixTailRequest p (π + π') L) (hR : PrefixTailRequest p (π + π') R) :
    TransitionOrigins L.transitions R.transitions
      (productLeafDemand T₁ T₂ hN₁ hN₂ L hL).transitions
      (productLeafDemand T₁ T₂ hN₁ hN₂ R hR).transitions := by
  let S := factorRequest T₁.atlas T₂.atlas
  have h (left : Bool) : TransitionOrigins L.transitions R.transitions
      (S left L).transitions (S left R).transitions := by
    unfold S factorRequest
    refine TransitionOrigins.flatMap _ ?_
    intro u t ht
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ht
    rfl
  have req := (factorSpec hN₁ hN₂).tail
  exact ((TransitionOrigins.identity L.transitions R.transitions).append
    ((h true).trans (T₁.demand_transitions _ _ (req true L hL) (req true R hR)))).append
    ((h false).trans (T₂.demand_transitions _ _ (req false L hL) (req false R hR)))

theorem productDemand_refines_leaf (R : PacketRequest m n k b)
    (hR : PrefixTailRequest p (π + π') R) :
    (productDemand T₁ T₂ hN₁ hN₂ R hR).Refines (productLeafDemand T₁ T₂ hN₁ hN₂ R hR) :=
  leafRoomRequestSelected_refines _ _ _

theorem productDemand_refines (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R) :
    (tailRequested p (π + π') R).Refines (productDemand T₁ T₂ hN₁ hN₂ R hR) :=
  (unionReq_refines_left _ _).trans (unionReq_refines_left _ _)

theorem leftDemand_refines (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R) :
    (leftDemand T₁ T₂ hN₁ hN₂ R hR).Refines (productDemand T₁ T₂ hN₁ hN₂ R hR) :=
  (unionReq_refines_right _ _).trans (unionReq_refines_left _ _)

theorem rightDemand_refines (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R) :
    (rightDemand T₁ T₂ hN₁ hN₂ R hR).Refines (productDemand T₁ T₂ hN₁ hN₂ R hR) :=
  unionReq_refines_right _ _

theorem leftLeafDemand_refines (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R) :
    (leftDemand T₁ T₂ hN₁ hN₂ R hR).Refines (productLeafDemand T₁ T₂ hN₁ hN₂ R hR) :=
  (leftDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans (productDemand_refines_leaf T₁ T₂ hN₁ hN₂ R hR)

theorem rightLeafDemand_refines (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R) :
    (rightDemand T₁ T₂ hN₁ hN₂ R hR).Refines (productLeafDemand T₁ T₂ hN₁ hN₂ R hR) :=
  (rightDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans (productDemand_refines_leaf T₁ T₂ hN₁ hN₂ R hR)

end

end Hilbert16.OwningSymbols
