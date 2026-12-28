import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Pending.FringeTail
import Hilbert16.IndependentDerivatives.SourceControls.Pending.BackgroundTailFactors
import Hilbert16.IndependentDerivatives.SourceControls.Pending.FringeTailFactors
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundAtlas
import Hilbert16.OwningSymbols.BackgroundEval
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.Pending.BackgroundDemandMono
import Hilbert16.OwningSymbols.Pending.BackgroundDemandShape
import Hilbert16.OwningSymbols.Pending.BackgroundDemandSpec
import Hilbert16.OwningSymbols.Pending.BackgroundEvalWeaken
import Hilbert16.OwningSymbols.Pending.BackgroundGrowth
import Hilbert16.OwningSymbols.Pending.BackgroundItemFits
import Hilbert16.OwningSymbols.Pending.BackgroundLabelBounds
import Hilbert16.OwningSymbols.Pending.BackgroundTransitions
import Hilbert16.OwningSymbols.Pending.LeafRoomMono
import Hilbert16.OwningSymbols.Pending.LeafRoomSpec
import Hilbert16.OwningSymbols.Pending.OpenBackgroundDemandFloor
import Hilbert16.OwningSymbols.Pending.RestrictedAtlasFormula
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # A background tail with its selected original sources

Source: 03-separation.tex:91–205; 04-calculus.tex:101–158,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Construct full background-tail bounds together with the factor-one source
certificate. The analytic label bounds and transitions are supplied from the
original inputs; the source lists are rebuilt from those same input bounds.
Source: 03-separation.tex:91–205; 04-calculus.tex:101–158,403–489. -/
def backgroundTailBoundsOf (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (hG : TailUsesGuarded R)
    (W : PacketRequest m n k b)
    (hW : (backgroundRoomDemand (C.backgroundAtlas l) l p π R).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) :
    { TB : OwningSymbols.TailBoundsOn (tailRequested p π R) (restrictedAtlas C l p π) A E B
        (fun a => (backgroundEval C l p π R hR W ((backgroundRoomDemand_refines _ _ _ _ _).trans hW)
          (A.test a) (E a)).restrict (S := backgroundDemand l p π R)
          (S' := tailRequested p π R) (fun _ hx => hx)
          (fun _ hu => List.mem_append_left _ hu) le_rfl) //
      TailSourceFactorOutput B TB.toTailLabelBoundsOn 1 } := by
  classical
  let LB := Classical.choice (backgroundLabelBounds C l p π R hR hG W hW ι A E B)
  let selected := Classical.choice
    (backgroundLabelBounds_select_sources C l p π R hR W hW ι A E B LB)
  let full : OwningSymbols.TailBoundsOn (backgroundDemand l p π R) (restrictedAtlas C l p π) A E B
      (fun a => backgroundEval C l p π R hR W ((backgroundRoomDemand_refines _ _ _ _ _).trans hW)
        (A.test a) (E a)) := {
    toTailLabelBoundsOn := selected.val
    transitionThreshold := B.threshold
    transitionThreshold_expressions := B.threshold_expressions
    transitionConstant := B.constant
    transition := Classical.choice (backgroundTransitions C l p π R hR W
      ((backgroundRoomDemand_refines _ _ _ _ _).trans hW) ι A E B) }
  exact ⟨fringeTailBoundsRestrict (S := backgroundDemand l p π R)
      (S' := tailRequested p π R) (fun _ hx => hx)
      (fun _ hu => List.mem_append_left _ hu) le_rfl (fun _ hw => hw) (fun _ ht => ht) full,
    (fringeTailBoundsRestrict_factor_output (S := backgroundDemand l p π R)
      (S' := tailRequested p π R) (fun _ hx => hx)
      (fun _ hu => List.mem_append_left _ hu) le_rfl (fun _ hw => hw) (fun _ ht => ht) full
      selected.property.1).1⟩

/-- The literal restricted background tail, retaining the full original
request, growth, collar, numerical loss and transition data.
Source: 04-calculus.tex:101–158,403–489. -/
def backgroundTailCoreOf (C : PacketCore Tag F n b) (D : PacketData C) (l p : Fin m)
    (π : Space p.val) :
    PacketTailCore C D p π (fun sign => (C.backgroundAtlas l).raw sign ⟨p.castSucc, π⟩) := by
  have hV := restrictedAtlas_spec C l p π
  have spec := backgroundDemand_spec (n := n) (k := k) (b := b) l p π
  refine {
    atlas := restrictedAtlas C l p π
    root_eq := fun sign => hV.1 sign _ (underPrefix_root p π)
    prefix_support := ?_
    formula := fun sign α _ => restrictedAtlas_formula C l p π sign α
    demand := fun R _ => backgroundRoomDemand (C.backgroundAtlas l) l p π R
    demand_refines := fun R hR => PacketRequest.Refines.trans
      (show (tailRequested p π R).Refines (backgroundDemand l p π R) from
        ⟨subset_rfl, (spec.refines R hR).2⟩) (backgroundRoomDemand_refines _ _ _ _ _)
    demand_guarded := fun R _ h => spec.guarded R h
    demand_loose := fun R _ =>
      (leafRoomRequestSelected_loose _ (backgroundCutLabels p π R) _).trans (spec.loose R)
    demand_raiseSideWeight := fun R _ W =>
      (congrArg (leafRoomRequestSelected _ (backgroundCutLabels p π R)) (spec.raiseSideWeight R W)).trans
        (leafRoomRequestSelected_raiseSideWeight _ (backgroundCutLabels p π R) _ W)
    demand_transitions := fun L R _ _ => TransitionOrigins.identity L.transitions R.transitions
    demand_growthExtension := fun L R _ _ h =>
      leafRoomRequestSelected_growthExtension _ (backgroundCutLabels_mono p π h.refines)
        (spec.growthExtension L R h)
    demand_mono := fun _ _ _ _ h =>
      leafRoomRequestSelected_mono _ (backgroundCutLabels_mono p π h) (backgroundDemand_mono l p π h)
    demand_itemFits := (backgroundDemand_itemFits C l p π).elim fun X hX => ⟨X, fun L R _ _ h => hX L R h⟩
    demand_floor := (backgroundDemand_open_floor C C.labelDomains_open C.useDomains_open l p π).elim fun Lst h => ⟨Lst, h.1, h.2.1, fun E _ hE => h.2.2 E hE⟩
    evaluate := fun R hR W hW T E =>
      (backgroundEval C l p π R hR W ((backgroundRoomDemand_refines _ _ _ _ _).trans hW) T E).restrict
      (S := backgroundDemand l p π R) (S' := tailRequested p π R)
      (fun _ hx => hx) (fun _ hu => List.mem_append_left _ hu) le_rfl
    evaluate_weaken := fun R hR W W' hW hW' h _ T E =>
      backgroundEval_weaken C l p π R hR W W' ((backgroundRoomDemand_refines _ _ _ _ _).trans hW)
        ((backgroundRoomDemand_refines _ _ _ _ _).trans hW') h T E
    demand_sameShape := fun _ _ _ _ h => backgroundTailDemand_sameShape (C.backgroundAtlas l) l p π h
    growth_sameShape := fun _ _ _ _ => rfl
    growth := fun _ K => |K|
    growth_raiseSideWeight := fun _ _ _ => rfl
    growthOfBase := fun R hR W hW ι A E L hL K hLR hK =>
      (backgroundGrowth C l p π R hR W ((backgroundRoomDemand_refines _ _ _ _ _).trans hW) ι A E L hL K hLR
        (PacketLabelGrowth.of_refines (backgroundRoomDemand_refines _ _ _ _ _) hK)).restrict
        (S := backgroundDemand l p π R) (S' := tailRequested p π R) (fun _ hx => hx) (fun _ hu => List.mem_append_left _ hu) le_rfl
    sideNeed := fun _ _ => 0
    sideNeed_raiseSideWeight := fun _ _ _ => rfl
    bounds := fun R hR hG W hW ι A E B _ _ _ =>
      ⟨(backgroundTailBoundsOf C l p π R hR hG W hW ι A E B).val⟩ }
  intro sign ν h j hj
  rw [hV.2.2.2 sign ν] at h
  split_ifs at h with hc
  · exact hc j hj
  · exact absurd rfl h

/-- Restricting the background atlas preserves its coefficient support and
both requested derivative orders. Source: 04-calculus.tex:101–158. -/
theorem backgroundTailCoreOf_spec (C : PacketCore Tag F n b) (D : PacketData C)
    (l p : Fin m) (π : Space p.val) :
    (∀ sign ν, ((backgroundTailCoreOf C D l p π).atlas.tree.array sign).coeff ν =
      if ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩ then
        ((C.backgroundAtlas l).tree.array sign).coeff ν else 0) ∧
      (backgroundTailCoreOf C D l p π).KeepsOrders :=
  ⟨(restrictedAtlas_spec C l p π).2.2.2, fun _ _ => ⟨rfl, rfl⟩⟩

end Hilbert16.IndependentDerivatives
