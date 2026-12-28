import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.OrdinaryPacketPackages.Pending.PolynomialSourceBaseDomainPullback
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanTwoCallDomains
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanTwoCallUses
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-!
# The polynomial initial source plan's ordinary domains

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,245–313.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

private theorem polyCore_pays_originalBase (A : PacketTuple C s) (p : PacketPolynomial s)
    (X : ItemDomainLists m n b) {K L : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (used : PacketRequest.NewBaseItemDomain C X K L U) :
    PacketRequest.NewBaseItemDomain (polyOrdinaryTerminalCore A p) X K L U := by
  rcases used with ⟨t, ht, hnt, used⟩ | ⟨x, hx, hnx, used⟩ | ⟨u, hu, hnu, used⟩
  · rcases List.mem_append.mp used with base | listed
    · have hBase : U ∈ polyBaseTransition A t := List.mem_flatMap.mpr
        ⟨C, List.mem_cons_self, List.mem_append_left _ base⟩
      have hDomain : U ∈ polyTransitionLists A p t :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨t, List.mem_cons_self, hBase⟩)))))
      exact Or.inl ⟨t, ht, hnt, List.mem_append_left _ (List.mem_append_right _ hDomain)⟩
    · exact Or.inl ⟨t, ht, hnt, List.mem_append_right _ listed⟩
  · rcases List.mem_append.mp used with base | listed
    · have hBase : U ∈ polyBaseLabel A x := List.mem_flatMap.mpr
        ⟨C, List.mem_cons_self, List.mem_append_left _ base⟩
      have hDomain : U ∈ polyLabelLists A p x := List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨x, List.mem_cons_self, hBase⟩))
      exact Or.inr (Or.inl ⟨x, hx, hnx, List.mem_append_left _ (List.mem_append_right _ hDomain)⟩)
    · exact Or.inr (Or.inl ⟨x, hx, hnx, List.mem_append_right _ listed⟩)
  · rcases List.mem_append.mp used with base | listed
    · have hBase : U ∈ polyBaseUse A u := List.mem_flatMap.mpr
        ⟨C, List.mem_cons_self, List.mem_append_left _ base⟩
      have hDomain : U ∈ polyUseLists A p u :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨u, List.mem_cons_self, hBase⟩)
      exact Or.inr (Or.inr ⟨u, hu, hnu, List.mem_append_left _ (List.mem_append_right _ hDomain)⟩)
    · exact Or.inr (Or.inr ⟨u, hu, hnu, List.mem_append_right _ listed⟩)

private theorem polyCore_pays_leafRequirement (A : PacketTuple C s) (p : PacketPolynomial s)
    (X : ItemDomainLists m n b) {K L : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (used : U ∈ (polyOrdinarySourceRequest A p (polyTransitionClosure A p L)).ordinaryDomainRequirements)
    (old : U ∉ (polyOrdinarySourceRequest A p (polyTransitionClosure A p K)).ordinaryDomainRequirements)
    (original : U ∉ L.ordinaryDomainRequirements) :
    PacketRequest.NewBaseItemDomain (polyOrdinaryTerminalCore A p) X K L U := by
  rcases List.mem_append.mp used with literal | cut
  · exact (original literal).elim
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp cut
    obtain ⟨t, ht, leaf⟩ := List.mem_flatMap.mp hx
    have fresh : t ∉ K.transitions := fun htK =>
      old (List.mem_append_right _
        (List.mem_map.mpr ⟨x, List.mem_flatMap.mpr ⟨t, htK, leaf⟩, rfl⟩))
    have listed : (polyTerminalCoefficient A x.1 x.2.1 x.2.2).domain ∈ polyTransitionLists A p t :=
      List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨x, leaf, rfl⟩)))
    exact Or.inl ⟨t, ht, fresh, List.mem_append_left _ (List.mem_append_right _ listed)⟩

/-- Fixed finite lists pay the initial source plan's new domains at the
actual polynomial source requests. -/
theorem polynomialInitialSource_domains_exists
    (A : PacketTuple C s) (p : PacketPolynomial s) :
    let Y := Classical.choose (initialSourcePlan_twoCallDomains_exists C)
    let labelList := fun x : Bool × PacketLabel m =>
      (polyLabelSources A p x).flatMap (Y.baseLabel C) ++
        (polyLabelBandSources A p x).flatMap (Y.baseUse C)
    let useList := fun u : PacketDomainUse m =>
      (polyUseSources A p u).flatMap (Y.baseUse C)
    let transitionList := fun t : TransitionRequest m =>
      (t :: polyTransitionSourceTransitions A p t).flatMap (Y.baseTransition C) ++
        (polyLabelSources A p (polyTransitionParent t)).flatMap (Y.baseLabel C) ++
        (polyTransitionItemUses A p t).flatMap (Y.baseUse C)
    let prepare := fun R : PacketRequest m n k b =>
      (buildInitialSourcePlan C
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p R))).working
    ∃ X : ItemDomainLists m n b,
      X.label = labelList ∧
      X.use = useList ∧
      X.transition = transitionList ∧
      ∀ K L : PacketRequest m n k b,
        (∀ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m),
          PacketRequest.NewLabel C (prepare K) (prepare L) sign α →
            PacketRequest.NewBaseItemDomain (polyOrdinaryTerminalCore A p) X K L
              (C.coefficient sign (α.terminalExponent hα)).domain) ∧
        (∀ U ∈ (prepare L).ordinaryDomainRequirements,
          U ∉ (prepare K).ordinaryDomainRequirements → U ∉ L.ordinaryDomainRequirements →
            PacketRequest.NewBaseItemDomain (polyOrdinaryTerminalCore A p) X K L U) ∧
        (∀ U : Set (ComplexSpace n),
          PacketRequest.NewItemDomain C (prepare K) (prepare L) U →
            PacketRequest.NewBaseItemDomain (polyOrdinaryTerminalCore A p) X K L U) := by
  intro Y labelList useList transitionList prepare
  obtain ⟨X, hlabel, huse, htrans, pullback⟩ :=
    polynomialSourceStep_pullbackBaseDomains_exists A p Y
  refine ⟨X, hlabel, huse, htrans, ?_⟩
  intro K L
  let source := fun R => polyOrdinarySourceRequest A p (polyTransitionClosure A p R)
  have pay := (Classical.choose_spec (initialSourcePlan_twoCallDomains_exists C)).2.2.2
    (source K) (source L)
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα used
    exact polyCore_pays_originalBase A p X
      (pullback K L _ (pay.1 sign α hα used))
  · intro U used old original
    change U ∈ (buildInitialSourcePlan C (source L)).working.ordinaryDomainRequirements at used
    change U ∉ (buildInitialSourcePlan C (source K)).working.ordinaryDomainRequirements at old
    rw [buildInitialSourcePlan_requirements] at used old
    exact polyCore_pays_leafRequirement A p X used old original
  · intro U used
    exact polyCore_pays_originalBase A p X (pullback K L U (pay.2.2 U used))

#print axioms polynomialInitialSource_domains_exists

end Hilbert16.OrdinaryPacketPackages
