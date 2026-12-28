import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Pending.BaseItemBudget
import Hilbert16.IndependentDerivatives.Pending.BaseItemNhds
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolySourceItemOrigins
import Hilbert16.PacketCalculus.Pending.PolyTransitionListsBudget
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.SourceRequirements
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Set Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

private theorem mem_sourceStep_transitions {A : PacketTuple C s} {p : PacketPolynomial s}
    {R : PacketRequest m n k b} {t' : TransitionRequest m} :
    t' ∈ (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).transitions ↔
      ∃ t ∈ R.transitions, t' ∈ t :: polyTransitionSourceTransitions A p t := by
  change t' ∈ R.transitions ++ polySourceTransitions A p (polyTransitionClosure A p R) ↔ _
  rw [List.mem_append]
  constructor
  · rintro (ht' | ht')
    · exact ⟨t', ht', List.mem_cons_self⟩
    · obtain ⟨t, ht, ht'⟩ := List.mem_flatMap.mp ht'
      exact ⟨t, ht, List.mem_cons_of_mem _ ht'⟩
  · rintro ⟨t, ht, ht'⟩
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact Or.inl ht
    · exact Or.inr (List.mem_flatMap.mpr ⟨t, ht, ht'⟩)

/- Read the literal transition-closure and polynomial-source item formulas.
A new generated item has a new original label, use or transition.
Charge its arbitrary payload to the corresponding finite flatMap.
Use actual generated-budget growth, with no side-weight or room comparison.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,245–313. -/
/-- Fixed arbitrary payload lists after a polynomial source step pull back to
finite lists of the original items, chosen before either request.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,245–313. -/
theorem polynomialSourceStep_pullbackBaseDomains_exists
    (A : PacketTuple C s) (p : PacketPolynomial s) (Y : ItemDomainLists m n b) :
    let labelList := fun x : Bool × PacketLabel m =>
      (polyLabelSources A p x).flatMap (Y.baseLabel C) ++
        (polyLabelBandSources A p x).flatMap (Y.baseUse C)
    let useList := fun u : PacketDomainUse m =>
      (polyUseSources A p u).flatMap (Y.baseUse C)
    let transitionList := fun t : TransitionRequest m =>
      (t :: polyTransitionSourceTransitions A p t).flatMap (Y.baseTransition C) ++
        (polyLabelSources A p (polyTransitionParent t)).flatMap (Y.baseLabel C) ++
        (polyTransitionItemUses A p t).flatMap (Y.baseUse C)
    let sourceStep := fun R : PacketRequest m n k b =>
      polyOrdinarySourceRequest A p (polyTransitionClosure A p R)
    ∃ X : ItemDomainLists m n b,
      X.label = labelList ∧
      X.use = useList ∧
      X.transition = transitionList ∧
      ∀ (K L : PacketRequest m n k b) (U : Set (ComplexSpace n)),
        PacketRequest.NewBaseItemDomain C Y (sourceStep K) (sourceStep L) U →
        PacketRequest.NewBaseItemDomain C X K L U := by
  intro labelList useList transitionList sourceStep
  have hnhds := Y.base_nhds C
  let X : ItemDomainLists m n b := {
    transition := transitionList
    label := labelList
    use := useList
    transition_nhds := fun _ U hU => by
      rcases List.mem_append.mp hU with hU | hU
      · rcases List.mem_append.mp hU with hU | hU
        · obtain ⟨t', _, hUt'⟩ := List.mem_flatMap.mp hU
          exact hnhds.1 t' U hUt'
        · obtain ⟨x, _, hUx⟩ := List.mem_flatMap.mp hU
          exact hnhds.2.1 x U hUx
      · obtain ⟨u, _, hUu⟩ := List.mem_flatMap.mp hU
        exact hnhds.2.2 u U hUu
    label_nhds := fun _ U hU => by
      rcases List.mem_append.mp hU with labels | uses
      · obtain ⟨y, _, hUy⟩ := List.mem_flatMap.mp labels
        exact hnhds.2.1 y U hUy
      · obtain ⟨u, _, hUu⟩ := List.mem_flatMap.mp uses
        exact hnhds.2.2 u U hUu
    use_nhds := fun _ U hU => by
      obtain ⟨v, _, hUv⟩ := List.mem_flatMap.mp hU
      exact hnhds.2.2 v U hUv
    transition_budget := fun t B U hB hU => by
      rcases List.mem_append.mp hU with hU | hU
      · rcases List.mem_append.mp hU with hU | hU
        · obtain ⟨x, hx, hUx⟩ := List.mem_flatMap.mp hU
          rcases List.mem_cons.mp hx with hxt | hx
          · rw [hxt] at hUx
            exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_flatMap.mpr ⟨{ t with budget := B }, List.mem_cons_self,
                Y.baseTransition_budget C t B U hB hUx⟩))
          · obtain ⟨N', hle, hmem⟩ :=
              polyTransitionSourceTransitions_budget_mono A p t B hB x hx
            exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_flatMap.mpr ⟨{ x with budget := N' }, List.mem_cons_of_mem _ hmem,
                Y.baseTransition_budget C x N' U hle hUx⟩))
        · obtain ⟨x, hx, hUx⟩ := List.mem_flatMap.mp hU
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨x, hx, hUx⟩))
      · obtain ⟨u, hu, hUu⟩ := List.mem_flatMap.mp hU
        exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨u, polyTransitionItemUses_budget_mono A p t B hB hu, hUu⟩)
    transition_open := fun _ U hU => by
      rcases List.mem_append.mp hU with hU | hU
      · rcases List.mem_append.mp hU with hU | hU
        · obtain ⟨t', _, hUt'⟩ := List.mem_flatMap.mp hU
          exact Y.baseTransition_open C t' U hUt'
        · obtain ⟨x, _, hUx⟩ := List.mem_flatMap.mp hU
          exact Y.baseLabel_open C x U hUx
      · obtain ⟨u, _, hUu⟩ := List.mem_flatMap.mp hU
        exact Y.baseUse_open C u U hUu
    label_open := fun _ U hU => by
      rcases List.mem_append.mp hU with labels | uses
      · obtain ⟨y, _, hUy⟩ := List.mem_flatMap.mp labels
        exact Y.baseLabel_open C y U hUy
      · obtain ⟨u, _, hUu⟩ := List.mem_flatMap.mp uses
        exact Y.baseUse_open C u U hUu
    use_open := fun _ U hU => by
      obtain ⟨v, _, hUv⟩ := List.mem_flatMap.mp hU
      exact Y.baseUse_open C v U hUv }
  refine ⟨X, rfl, rfl, rfl, ?_⟩
  intro K L U hU
  rcases hU with ⟨t', ht', hnt', hUt'⟩ | ⟨x, hx, hnx, hUx⟩ | ⟨u, hu, hnu, hUu⟩
  · obtain ⟨t, ht, htt'⟩ := mem_sourceStep_transitions.mp ht'
    have hnt : t ∉ K.transitions := fun hmem =>
      hnt' (mem_sourceStep_transitions.mpr ⟨t, hmem, htt'⟩)
    refine Or.inl ⟨t, ht, hnt, List.mem_append_right _ ?_⟩
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨t', htt', hUt'⟩))
  · rcases mem_polySourceStep_labels.mp hx with ⟨y, hy, hxy⟩ | ⟨t, ht, hxt⟩
    · have hny : y ∉ K.labels := fun hmem =>
        hnx (mem_polySourceStep_labels.mpr (Or.inl ⟨y, hmem, hxy⟩))
      refine Or.inr (Or.inl ⟨y, hy, hny, List.mem_append_right _ ?_⟩)
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, hxy, hUx⟩)
    · have hnt : t ∉ K.transitions := fun hmem =>
        hnx (mem_polySourceStep_labels.mpr (Or.inr ⟨t, hmem, hxt⟩))
      refine Or.inl ⟨t, ht, hnt, List.mem_append_right _ ?_⟩
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨x, hxt, hUx⟩))
  · rcases mem_polySourceStep_uses.mp hu with ⟨v, hv, huv⟩ | ⟨x, hx, hux⟩ | ⟨t, ht, hut⟩
    · have hnv : v ∉ K.domainUses := fun hmem =>
        hnu (mem_polySourceStep_uses.mpr (Or.inl ⟨v, hmem, huv⟩))
      exact Or.inr (Or.inr ⟨v, hv, hnv, List.mem_append_right _
        (List.mem_flatMap.mpr ⟨u, huv, hUu⟩)⟩)
    · have hnx : x ∉ K.labels := fun hmem =>
        hnu (mem_polySourceStep_uses.mpr (Or.inr (Or.inl ⟨x, hmem, hux⟩)))
      exact Or.inr (Or.inl ⟨x, hx, hnx, List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨u, hux, hUu⟩))⟩)
    · have hnt : t ∉ K.transitions := fun hmem =>
        hnu (mem_polySourceStep_uses.mpr (Or.inr (Or.inr ⟨t, hmem, hut⟩)))
      exact Or.inl ⟨t, ht, hnt, List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨u, hut, hUu⟩))⟩

#print axioms polynomialSourceStep_pullbackBaseDomains_exists

end Hilbert16.OrdinaryPacketPackages
