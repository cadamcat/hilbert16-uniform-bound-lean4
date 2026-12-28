import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.SourceItemCore
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanTwoCallDomains
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanTwoCallUses
import Hilbert16.Retest.FormalArray
/-! # Ordinary fits under local source preparation

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages Set
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem mem_buildInitialSourcePlan_domainUses_fitted (C : PacketCore Tag F n b)
    (K : PacketRequest m n k b) (u : PacketDomainUse m) :
    u ∈ (buildInitialSourcePlan C (fittedSourcePlan (frameSourceItemCore C) K 1 one_pos).working).working.domainUses ↔
      u ∈ (fittedSourcePlan (frameSourceItemCore C) K 1 one_pos).working.domainUses := by
  change u ∈ (buildInitialSourcePlan C (buildInitialSourcePlan C K).working).working.domainUses ↔
    u ∈ (buildInitialSourcePlan C K).working.domainUses
  rw [(buildInitialSourcePlan_items_idempotent C K).2]

private theorem mem_buildInitialSourcePlan_labels_fitted (C : PacketCore Tag F n b)
    (K : PacketRequest m n k b) (x : Bool × PacketLabel m) :
    x ∈ (buildInitialSourcePlan C (fittedSourcePlan (frameSourceItemCore C) K 1 one_pos).working).working.labels ↔
      x ∈ (fittedSourcePlan (frameSourceItemCore C) K 1 one_pos).working.labels := by
  change x ∈ (buildInitialSourcePlan C (buildInitialSourcePlan C K).working).working.labels ↔
    x ∈ (buildInitialSourcePlan C K).working.labels
  rw [(buildInitialSourcePlan_items_idempotent C K).1]

private theorem newBaseItemDomain_fits (C : PacketCore Tag F n b)
    (K L O : PacketRequest m n k b)
    (hfit : OrdinaryRoomFits (frameSourceItemCore C)
      (((fittedSourcePlan (frameSourceItemCore C) K 1 one_pos).working).overlay O) L)
    {U : Set (ComplexSpace n)}
    (hU : PacketRequest.NewBaseItemDomain C (frameSourceItemDomains C)
      (fittedSourcePlan (frameSourceItemCore C) K 1 one_pos).working L U) :
    closure (((fittedSourcePlan (frameSourceItemCore C) K 1 one_pos).working).overlay O).ordinary.larger ⊆ U := by
  let E := frameSourceItemCore C
  let X := frameSourceItemDomains C
  let W0 := (fittedSourcePlan E K 1 one_pos).working
  let R_orig := W0.overlay O
  rcases hU with ⟨t, htL, htW0, hUt⟩ | ⟨x, hxL, hxW0, hUx⟩ | ⟨u, huL, huW0, hUu⟩
  · have htR : t ∉ R_orig.transitions := htW0
    unfold ItemDomainLists.baseTransition at hUt
    rcases List.mem_append.mp hUt with hwin_or_core | hX_trans
    · rcases List.mem_append.mp hwin_or_core with hwin | hcore
      · unfold PacketRequest.transitionWindowDomains at hwin
        split at hwin
        · rename_i hfin
          rw [Finset.mem_toList, hfin.mem_toFinset] at hwin
          obtain ⟨sign, α, hα, a, ha, hcase, rfl⟩ := hwin
          apply hfit.1 sign α hα
          refine Or.inr (Or.inr ⟨t, htL, htR, a, ha, hcase⟩)
        · cases hwin
      · have hUt_E : U ∈ E.transitionDomains t := List.mem_append_left _ hcore
        exact hfit.2.2 U (Or.inl ⟨t, htL, htR, hUt_E⟩)
    · have hUt_E : U ∈ E.transitionDomains t := List.mem_append_right _ hX_trans
      exact hfit.2.2 U (Or.inl ⟨t, htL, htR, hUt_E⟩)
  · have hxR : x ∉ R_orig.labels := hxW0
    unfold ItemDomainLists.baseLabel at hUx
    rcases List.mem_append.mp hUx with hterm_or_core | hX_label_mem
    · rcases List.mem_append.mp hterm_or_core with hterm | hcore
      · unfold PacketRequest.labelTerminalDomains at hterm
        split at hterm
        · rename_i hx_last
          rw [List.mem_singleton] at hterm
          subst hterm
          exact hfit.1 x.1 x.2 hx_last (Or.inl ⟨hxL, hxR⟩)
        · cases hterm
      · exact hfit.2.2 U (Or.inr (Or.inl ⟨x, hxL, hxR, List.mem_append_left _ hcore⟩))
    · exact hfit.2.2 U (Or.inr (Or.inl ⟨x, hxL, hxR, List.mem_append_right _ hX_label_mem⟩))
  · have huR : u ∉ R_orig.domainUses := huW0
    unfold ItemDomainLists.baseUse at hUu
    rcases List.mem_append.mp hUu with hterm_or_core | hX_use_mem
    · rcases List.mem_append.mp hterm_or_core with hterm | hcore
      · unfold PacketRequest.labelTerminalDomains at hterm
        split at hterm
        · rename_i hu_last
          rw [List.mem_singleton] at hterm
          subst hterm
          exact hfit.1 u.sign u.label hu_last (Or.inr (Or.inl ⟨u, huL, huR, rfl, rfl⟩))
        · cases hterm
      · have hUu_E : U ∈ E.useDomains u := List.mem_append_left _ hcore
        exact hfit.2.2 U (Or.inr (Or.inr ⟨u, huL, huR, hUu_E⟩))
    · have hUu_E : U ∈ E.useDomains u := List.mem_append_right _ hX_use_mem
      exact hfit.2.2 U (Or.inr (Or.inr ⟨u, huL, huR, hUu_E⟩))

/- Keep the appended assignment's exact lists. Source planning is idempotent
for label and use membership: own-band completion is membership-idempotent,
and transitions stay fixed. Apply the existing two-call charge at the OLD
working request, not its input. For appended use domains apply the same new
generator provenance and completion idempotence. Preserve requirements and
the literal coefficient trees. No room comparison is needed here. -/
/-- After the fixed finite lists are appended, a room fitting the later
original items also fits their canonical source completion at the same core.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–158. -/
theorem frameSourceItemCore_plan_fit (C : PacketCore Tag F n b)
    (K L O : PacketRequest m n k b)
    (hfit : OrdinaryRoomFits (frameSourceItemCore C)
      (((fittedSourcePlan (frameSourceItemCore C) K 1 one_pos).working).overlay O) L) :
    OrdinaryRoomFits (frameSourceItemCore C)
      (((fittedSourcePlan (frameSourceItemCore C) K 1 one_pos).working).overlay O)
      (fittedSourcePlan (frameSourceItemCore C) L 1 one_pos).working := by
  let E := frameSourceItemCore C
  let X := frameSourceItemDomains C
  let W0 := (fittedSourcePlan E K 1 one_pos).working
  let W_L := (fittedSourcePlan E L 1 one_pos).working
  let R_orig := W0.overlay O
  have hX := Classical.choose_spec (initialSourcePlan_twoCallDomains_exists C)
  have labelDomains (x : Bool × PacketLabel m) :
      X.label x = (sourceLabelBandUses x).flatMap
        (fun y => C.labelDomains (y.sign, y.label) ++ C.useDomains y) := congr_fun hX.1 x
  have useDomains (y : PacketDomainUse m) :
      X.use y = [y].flatMap
        (fun y => C.labelDomains (y.sign, y.label) ++ C.useDomains y) := congr_fun hX.2.1 y
  have transitionDomains (t : TransitionRequest m) :
      X.transition t = (sourceMainUses C t ++ sourceBackgroundUses C t).flatMap
        (fun y => C.labelDomains (y.sign, y.label) ++ C.useDomains y) := congr_fun hX.2.2.1 t
  have htwo := hX.2.2.2 W0 L
  have hW0_trans : (buildInitialSourcePlan C W0).working.transitions = R_orig.transitions := rfl
  have hWL_trans : (buildInitialSourcePlan C L).working.transitions = W_L.transitions := rfl
  have hWL_uses : (buildInitialSourcePlan C L).working.domainUses = W_L.domainUses := rfl
  have hWL_labels : (buildInitialSourcePlan C L).working.labels = W_L.labels := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hnew
    apply newBaseItemDomain_fits C K L O hfit
    apply htwo.1 sign α hα
    unfold PacketRequest.NewLabel at hnew ⊢
    rcases hnew with ⟨h1, h2⟩ | ⟨u, hu1, hu2, hu3, hu4⟩ | ⟨t, ht1, ht2, a, ha, hcase⟩
    · refine Or.inl ⟨hWL_labels.symm ▸ h1, ?_⟩
      intro h_in
      apply h2
      exact (mem_buildInitialSourcePlan_labels_fitted C K (sign, α)).mp h_in
    · refine Or.inr (Or.inl ⟨u, hWL_uses.symm ▸ hu1, ?_, hu3, hu4⟩)
      intro h_in
      apply hu2
      exact (mem_buildInitialSourcePlan_domainUses_fitted C K u).mp h_in
    · refine Or.inr (Or.inr ⟨t, hWL_trans.symm ▸ ht1, hW0_trans.symm ▸ ht2, a, ha, ?_⟩)
      exact hcase
  · intro U hU1 hU2
    exact hfit.2.1 U hU1 hU2
  · intro U hitem
    rcases hitem with ⟨t, htL, htR, hUt⟩ | ⟨x, hxL, hxR, hUx⟩ | ⟨y, hyL, hyR, hUy⟩
    · rcases List.mem_append.mp hUt with hUt_C | hUt_X
      · apply newBaseItemDomain_fits C K L O hfit
        apply htwo.2.2 U
        exact Or.inl ⟨t, hWL_trans.symm ▸ htL, hW0_trans.symm ▸ htR, hUt_C⟩
      · have hUt_E : U ∈ E.transitionDomains t := List.mem_append_right _ hUt_X
        exact hfit.2.2 U (Or.inl ⟨t, htL, htR, hUt_E⟩)
    · have hxR' : x ∉ (buildInitialSourcePlan C W0).working.labels := by
        intro h_in
        exact hxR ((mem_buildInitialSourcePlan_labels_fitted C K x).mp h_in)
      rcases List.mem_append.mp hUx with hUx_C | hUx_X
      · exact newBaseItemDomain_fits C K L O hfit (htwo.2.2 U
          (Or.inr (Or.inl ⟨x, hWL_labels.symm ▸ hxL, hxR', hUx_C⟩)))
      · rcases initialSourcePlan_newLabel_from_new_item C W0 L x (hWL_labels.symm ▸ hxL) hxR' with
            ⟨listed, absent⟩ | ⟨t, transition, absent, parent⟩
        · exact hfit.2.2 U (Or.inr (Or.inl ⟨x, listed, absent, List.mem_append_right _ hUx_X⟩))
        · have singleton : sourceLabelBandUses (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) =
              [sourceParentUse t] := by
            unfold sourceLabelBandUses
            have below : t.band.castSucc.val < m := t.band.isLt
            rw [dite_eq_left below]
            rfl
          change U ∈ X.label x at hUx_X
          rw [labelDomains x, ← parent, singleton] at hUx_X
          obtain ⟨y, eq, hUy⟩ := List.mem_flatMap.mp hUx_X
          obtain rfl := List.mem_singleton.mp eq
          have inTransition : U ∈ X.transition t := by
            rw [transitionDomains t]
            exact List.mem_flatMap.mpr ⟨_, List.mem_append_left _ (List.mem_cons_self ..), hUy⟩
          exact hfit.2.2 U (Or.inl ⟨t, transition, absent, List.mem_append_right _ inTransition⟩)
    · have hyR' : y ∉ (buildInitialSourcePlan C W0).working.domainUses := by
        intro h_in
        exact hyR ((mem_buildInitialSourcePlan_domainUses_fitted C K y).mp h_in)
      rcases List.mem_append.mp hUy with hUy_C | hUy_X
      · exact newBaseItemDomain_fits C K L O hfit (htwo.2.2 U
          (Or.inr (Or.inr ⟨y, hWL_uses.symm ▸ hyL, hyR', hUy_C⟩)))
      · rcases initialSourcePlan_newUse_from_new_item C W0 L y (hWL_uses.symm ▸ hyL) hyR' with
            ⟨asked, absent⟩ | ⟨x, listed, absent, useOfLabel⟩ | ⟨t, transition, absent, useOfTransition⟩
        · exact hfit.2.2 U (Or.inr (Or.inr ⟨y, asked, absent, List.mem_append_right _ hUy_X⟩))
        · change U ∈ X.use y at hUy_X
          rw [useDomains y] at hUy_X
          obtain ⟨z, member, hUz⟩ := List.mem_flatMap.mp hUy_X
          have same := List.mem_singleton.mp member
          subst z
          have inLabel : U ∈ X.label x := by
            rw [labelDomains x]
            exact List.mem_flatMap.mpr ⟨y, useOfLabel, hUz⟩
          exact hfit.2.2 U (Or.inr (Or.inl ⟨x, listed, absent, List.mem_append_right _ inLabel⟩))
        · change U ∈ X.use y at hUy_X
          rw [useDomains y] at hUy_X
          obtain ⟨z, member, hUz⟩ := List.mem_flatMap.mp hUy_X
          have same := List.mem_singleton.mp member
          subst z
          have inTransition : U ∈ X.transition t := by
            rw [transitionDomains t]
            exact List.mem_flatMap.mpr ⟨y, useOfTransition.elim (List.mem_append_left _)
              (List.mem_append_right _), hUz⟩
          exact hfit.2.2 U (Or.inl ⟨t, transition, absent, List.mem_append_right _ inTransition⟩)

#print axioms frameSourceItemCore_plan_fit

end Hilbert16.FramePolynomial
