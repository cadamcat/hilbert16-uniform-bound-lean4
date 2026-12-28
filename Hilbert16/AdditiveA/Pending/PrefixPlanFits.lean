import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
import Hilbert16.Retest.FormalArray
/-! # Room fit of the additive plans -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OrdinaryPacketPackages

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- `NewLabel` depends on a pair of requests only through their labels, domain uses and
transitions. -/
private theorem fits_newLabel_congr {Tag : Type} (C : PacketCore Tag F n b)
    {R R' S S' : PacketRequest m n k b}
    (hl : R.labels = S.labels) (hu : R.domainUses = S.domainUses)
    (ht : R.transitions = S.transitions) (hl' : R'.labels = S'.labels)
    (hu' : R'.domainUses = S'.domainUses) (ht' : R'.transitions = S'.transitions)
    (sign : Bool) (α : PacketLabel m) :
    PacketRequest.NewLabel C R R' sign α ↔ PacketRequest.NewLabel C S S' sign α := by
  unfold PacketRequest.NewLabel
  rw [hl, hu, ht, hl', hu', ht']

/-- A new label of the initial plan of `R'` over the initial plan of `R₀` is a new label of `R'`
over that plan. -/
private theorem fits_newLabel_of_build {Tag : Type} (C : PacketCore Tag F n b)
    (R₀ R' : PacketRequest m n k b) (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m)
    (h : PacketRequest.NewLabel C (buildInitialPlan_local C R₀).working
      (buildInitialPlan_local C R').working sign α) :
    PacketRequest.NewLabel C (buildInitialPlan_local C R₀).working R' sign α := by
  have key : ∀ u : PacketDomainUse m, u ∈ (buildInitialPlan_local C R').working.domainUses →
      u.label.1 = Fin.last m → u ∉ (buildInitialPlan_local C R₀).working.domainUses →
      PacketRequest.NewLabel C (buildInitialPlan_local C R₀).working R' u.sign u.label := by
    intro u hu hterm hnu
    rcases terminalSourceUse_cases C R' hu hterm with hR | fixed | ⟨t, ht, c, hc, rfl⟩ |
      ⟨t, ht, l, sg, j, matchAt, c, hc, rfl⟩
    · exact Or.inr (Or.inl ⟨u, hR, hnu, rfl, rfl⟩)
    · exact absurd (fixedZeroTerminalUse_planned C fixed R₀) hnu
    · by_cases ht0 : t ∈ (buildInitialPlan_local C R₀).working.transitions
      · exact absurd ((buildInitialPlan_local C R₀).child_use t ht0 c hc) hnu
      · have hex := (sourcePrefixTruncation_local C.tree t.sign t.band t.prefixValues
          t.budget).exact_terms c
        exact Or.inr (Or.inr ⟨t, ht, ht0, c, (hex.mp hc).2, Or.inl ⟨rfl, (hex.mp hc).1, rfl⟩⟩)
    · by_cases ht0 : t ∈ (buildInitialPlan_local C R₀).working.transitions
      · exact absurd ((buildInitialSourcePlan C R₀).background_child_use l sg j t ht0 matchAt c hc) hnu
      · have hex := (sourcePrefixTruncation_local (C.backgroundAtlas l).tree sg j 0
          t.budget).exact_terms c
        exact Or.inr (Or.inr ⟨t, ht, ht0, c, (hex.mp hc).2, Or.inr ⟨j, l, (hex.mp hc).1, rfl⟩⟩)
  rcases h with ⟨hlab, hnW⟩ | ⟨u, hu, hnu, hus, hul⟩ | ⟨t, ht, hnt, a, ha, hform⟩
  · have listed := (buildInitialSourcePlan_terminalLabel_iff C R' (x := (sign, α)) hα).mp hlab
    exact Or.inl ⟨listed, hnW⟩
  · have hterm : u.label.1 = Fin.last m := by rw [hul]; exact hα
    have hk := key u hu hterm hnu
    rw [hus, hul] at hk
    exact hk
  · exact Or.inr (Or.inr ⟨t, ht, hnt, a, ha, hform⟩)

/-- The new labels of a later request over the working plan of `R₀` are the new labels over the
plan of `R'`: the working plan of `R'` has the labels, domain uses and transitions of its initial
plan, and so does the working plan of `R₀`. -/
private theorem fits_newLabel_plan {Tag : Type} (C : PacketCore Tag F n b)
    (R₀ R' W P : PacketRequest m n k b)
    (hWl : W.labels = (buildInitialPlan_local C R₀).working.labels)
    (hWd : W.domainUses = (buildInitialPlan_local C R₀).working.domainUses)
    (hWt : W.transitions = (buildInitialPlan_local C R₀).working.transitions)
    (hPl : P.labels = (buildInitialPlan_local C R').working.labels)
    (hPd : P.domainUses = (buildInitialPlan_local C R').working.domainUses)
    (hPt : P.transitions = (buildInitialPlan_local C R').working.transitions)
    (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m)
    (hN : PacketRequest.NewLabel C W P sign α) :
    PacketRequest.NewLabel C W R' sign α := by
  have h₁ := (fits_newLabel_congr C hWl hWd hWt hPl hPd hPt sign α).mp hN
  have h₂ := fits_newLabel_of_build C R₀ R' sign α hα h₁
  exact (fits_newLabel_congr C hWl hWd hWt rfl rfl rfl sign α).mpr h₂

/-- A core whose item domain lists are empty lists no item domain. -/
private theorem fits_not_newItemDomain {Tag : Type} (C : PacketCore Tag F n b)
    (R R' : PacketRequest m n k b) (U : Set (ComplexSpace n))
    (hT : C.transitionDomains = fun _ => []) (hL : C.labelDomains = fun _ => [])
    (hV : C.useDomains = fun _ => []) : ¬ PacketRequest.NewItemDomain C R R' U := by
  unfold PacketRequest.NewItemDomain
  rintro (⟨t, -, -, h⟩ | ⟨x, -, -, h⟩ | ⟨u, -, -, h⟩)
  · simp [hT] at h
  · simp [hL] at h
  · simp [hV] at h

/-- The plan of a later request whose room lies in that of an additive plan and fits it there adds
nothing that this room does not fit. Source: 03-separation.tex:91–112,1146–1162. -/
theorem additivePrefixPlan_fits (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (pd : AdditivePrefixData F n b) (R₀ R' : PacketRequest m n k b)
    (h : LaterRequestExtension (additivePrefixPlan hmodel X G word pd R₀).working R')
    (hsub : R'.ordinary.larger ⊆ (additivePrefixPlan hmodel X G word pd R₀).working.ordinary.larger)
    (hfits : OrdinaryRoomFits ((additivePrefixJet hmodel X G word pd).toCore
      (additiveMap_nodes_pos hmodel G))
      ((additivePrefixPlan hmodel X G word pd R₀).working.withRoom R'.ordinary) R') :
    OrdinaryRoomFits ((additivePrefixJet hmodel X G word pd).toCore
      (additiveMap_nodes_pos hmodel G))
      ((additivePrefixPlan hmodel X G word pd R₀).working.withRoom R'.ordinary)
      (additivePrefixPlan hmodel X G word pd R').working := by
  unfold OrdinaryRoomFits at hfits ⊢
  obtain ⟨hf1, hf2, -⟩ := hfits
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hN
    refine hf1 sign α hα ?_
    exact fits_newLabel_plan _ R₀ R' _ _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      sign α hα hN
  · intro U hU hUn
    exact hf2 U hU hUn
  · intro U hU
    exact absurd hU (fits_not_newItemDomain _ _ _ _ (by rfl) (by rfl) (by rfl))

end Hilbert16.AdditiveA

#print axioms Hilbert16.AdditiveA.additivePrefixPlan_fits
