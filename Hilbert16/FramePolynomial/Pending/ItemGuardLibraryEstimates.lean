import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameStateSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.RecipeOverlayFrameEstimates
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.WithContext
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ItemGuardCopy
import Hilbert16.FramePolynomial.ItemGuardCore
import Hilbert16.FramePolynomial.Pending.FramePolyEstimates
import Hilbert16.FramePolynomial.Recipes
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Joint library estimates with one more layer of fixed item domains

The estimates of any tuple of library members, the context and one new atom pass to the
atom with one more layer of item domains. The atom is a variable, so the copy compares one
layer only; several layers are compositions.

Source: 03-separation.tex:149–204; 04-calculus.tex:95–127,245–313,407–429.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial.ItemGuard
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private def originalEvaluation {C : PacketCore Tag F n b} (Y : FrameAtom C) (X₀ : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (itemGuardCore Y.core X₀) T) :
    PacketEvaluation (Y.core) T := { E with domain := E.domain }

private def originalRecipe {C : PacketCore Tag F n b} (Y : FrameAtom C) (X₀ : ItemDomainLists m n b)
    {β : Type} {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    (ρ : SeedRecipe Src prepare refines (itemGuardAtom Y X₀)) :
    SeedRecipe Src prepare refines (Y) where
  sourceCount := ρ.sourceCount
  source := ρ.source
  target R' O hPO T E Es hEs :=
    originalEvaluation Y X₀ (ρ.target R' O hPO T E Es hEs)
  target_lifts R' O hPO T E Es hEs sign j :=
    ρ.target_lifts R' O hPO T E Es hEs sign j

private def toOriginalSourceEval {C : PacketCore Tag F n b} (Y : FrameAtom C) (X₀ : ItemDomainLists m n b)
    {β : Type} {Src : β → SeededFrameAtom C}
    {prepare' : PacketRequest m n k b → PacketRequest m n k b}
    {refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R)}
    {ι : Type} {W : ι → FrameAtom C} (xc : β)
    (ρ : SeedRecipe Src prepare' refines' (itemGuardAtom Y X₀))
    (ρs : ∀ i, SeedRecipe Src prepare' refines' (W i))
    {O : PacketRequest m n k b} {T : PacketTest F n b O} :
    ∀ (o : Option (Option ι))
      (Es : ∀ x, PacketEvaluation (Src ((SeedRecipe.withContext
        (SeedRecipe.context Src prepare' refines' xc)
        (SeedRecipe.withNew ρ ρs) o).source x)).core T)
      (x : Fin (SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' xc)
        (SeedRecipe.withNew (originalRecipe Y X₀ ρ) ρs) o).sourceCount),
      PacketEvaluation (Src ((SeedRecipe.withContext
        (SeedRecipe.context Src prepare' refines' xc)
        (SeedRecipe.withNew (originalRecipe Y X₀ ρ) ρs) o).source x)).core T
  | none, Es, x => Es x
  | some none, Es, x => Es x
  | some (some _), Es, x => Es x

private theorem toOriginalSourceGood {C : PacketCore Tag F n b} (Y : FrameAtom C) (X₀ : ItemDomainLists m n b)
    {β : Type} {Src : β → SeededFrameAtom C}
    {prepare' : PacketRequest m n k b → PacketRequest m n k b}
    {refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R)}
    {ι : Type} {W : ι → FrameAtom C} (xc : β)
    (ρ : SeedRecipe Src prepare' refines' (itemGuardAtom Y X₀))
    (ρs : ∀ i, SeedRecipe Src prepare' refines' (W i))
    {O : PacketRequest m n k b} {T : PacketTest F n b O}
    (o : Option (Option ι))
    (Es : ∀ x, PacketEvaluation (Src ((SeedRecipe.withContext
      (SeedRecipe.context Src prepare' refines' xc)
      (SeedRecipe.withNew ρ ρs) o).source x)).core T)
    (hgood : ∀ x, (Src ((SeedRecipe.withContext
      (SeedRecipe.context Src prepare' refines' xc)
      (SeedRecipe.withNew ρ ρs) o).source x)).Good O T (Es x))
    (x : Fin (SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' xc)
      (SeedRecipe.withNew (originalRecipe Y X₀ ρ) ρs) o).sourceCount) :
    (Src ((SeedRecipe.withContext
      (SeedRecipe.context Src prepare' refines' xc)
      (SeedRecipe.withNew (originalRecipe Y X₀ ρ) ρs) o).source x)).Good O T
      (toOriginalSourceEval Y X₀ xc ρ ρs o Es x) := by
  cases o with
  | none => exact hgood x
  | some o' => cases o' <;> exact hgood x

private theorem toOriginalSourceLift {C : PacketCore Tag F n b} (Y : FrameAtom C) (X₀ : ItemDomainLists m n b)
    {β : Type} {Src : β → SeededFrameAtom C}
    {prepare' : PacketRequest m n k b → PacketRequest m n k b}
    {refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R)}
    {ι : Type} {W : ι → FrameAtom C} (xc : β)
    (ρ : SeedRecipe Src prepare' refines' (itemGuardAtom Y X₀))
    (ρs : ∀ i, SeedRecipe Src prepare' refines' (W i))
    {O : PacketRequest m n k b} {T : PacketTest F n b O}
    (o : Option (Option ι)) (E : PacketEvaluation C T)
    (Es : ∀ x, PacketEvaluation (Src ((SeedRecipe.withContext
      (SeedRecipe.context Src prepare' refines' xc)
      (SeedRecipe.withNew ρ ρs) o).source x)).core T)
    (hEs : ∀ x sign j, (Es x).lift sign j = E.lift sign j)
    (x : Fin (SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' xc)
      (SeedRecipe.withNew (originalRecipe Y X₀ ρ) ρs) o).sourceCount)
    (sign : Bool) (j : Fin m) :
    (toOriginalSourceEval Y X₀ xc ρ ρs o Es x).lift sign j = E.lift sign j := by
  cases o with
  | none => exact hEs x sign j
  | some o' => cases o' <;> exact hEs x sign j

private def memberEvaluation {C : PacketCore Tag F n b} (Y : FrameAtom C) (X₀ : ItemDomainLists m n b)
    {ι : Type} (W : ι → FrameAtom C) {R : PacketRequest m n k b} {T : PacketTest F n b R} :
    ∀ (o : Option (Option ι)),
      PacketEvaluation (Option.elim o (FrameAtom.context C)
        (fun o' => Option.elim o' (Y) W)).core T →
      PacketEvaluation (Option.elim o (FrameAtom.context C)
        (fun o' => Option.elim o' (itemGuardAtom Y X₀) W)).core T
  | none, E => E
  | some none, E => itemGuardEvaluation Y.core X₀ E
  | some (some _), E => E

private theorem memberEvaluation_lift {C : PacketCore Tag F n b} (Y : FrameAtom C) (X₀ : ItemDomainLists m n b)
    {ι : Type} (W : ι → FrameAtom C) {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (o : Option (Option ι))
    (E : PacketEvaluation (Option.elim o (FrameAtom.context C)
      (fun o' => Option.elim o' (Y) W)).core T)
    (sign : Bool) (j : Fin m) :
    (memberEvaluation Y X₀ W o E).lift sign j = E.lift sign j := by
  cases o with
  | none => rfl
  | some o' => cases o' <;> rfl

private theorem memberGrowth {C : PacketCore Tag F n b} (Y : FrameAtom C) (X₀ : ItemDomainLists m n b)
    {ι : Type} (W : ι → FrameAtom C) {R L : PacketRequest m n k b} {κ : Type}
    {T : ControlledPacketTests F b R κ} (o : Option (Option ι))
    {E : ∀ i, PacketEvaluation (Option.elim o (FrameAtom.context C)
      (fun o' => Option.elim o' (Y) W)).core (T.test i)}
    {K : ℝ} (P : PacketLabelGrowth T E L K) :
    PacketLabelGrowth T (fun i => memberEvaluation Y X₀ W o (E i)) L K := by
  cases o with
  | none => exact P
  | some o' =>
    cases o' with
    | none => exact growth (Y.core) (X₀) P
    | some _ => exact P

private def memberBounds {C : PacketCore Tag F n b} (Y : FrameAtom C) (X₀ : ItemDomainLists m n b)
    {ι : Type} (W : ι → FrameAtom C) {R : PacketRequest m n k b} {κ : Type}
    {T : ControlledPacketTests F b R κ} :
    ∀ (o : Option (Option ι))
      {E : ∀ i, PacketEvaluation (Option.elim o (FrameAtom.context C)
        (fun o' => Option.elim o' (Y) W)).core (T.test i)},
      DifferentiatedPacketBounds T E →
      DifferentiatedPacketBounds T (fun i => memberEvaluation Y X₀ W o (E i))
  | none, _, B => B
  | some none, _, B => differentiatedBounds (Y.core) (X₀) B
  | some (some _), _, B => B

private theorem memberBounds_threshold {C : PacketCore Tag F n b} (Y : FrameAtom C) (X₀ : ItemDomainLists m n b)
    {ι : Type} (W : ι → FrameAtom C) {R : PacketRequest m n k b} {κ : Type}
    {T : ControlledPacketTests F b R κ} (o : Option (Option ι))
    {E : ∀ i, PacketEvaluation (Option.elim o (FrameAtom.context C)
      (fun o' => Option.elim o' (Y) W)).core (T.test i)}
    (B : DifferentiatedPacketBounds T E) :
    (memberBounds Y X₀ W o B).threshold = B.threshold := by
  cases o with
  | none => rfl
  | some o' => cases o' <;> rfl

private theorem memberSafeColumn {C : PacketCore Tag F n b} (Y : FrameAtom C) (X₀ : ItemDomainLists m n b)
    {ι : Type} (W : ι → FrameAtom C) {R : PacketRequest m n k b} {κ : Type}
    {T : ControlledPacketTests F b R κ} (o : Option (Option ι))
    {E : ∀ i, PacketEvaluation (Option.elim o (FrameAtom.context C)
      (fun o' => Option.elim o' (Y) W)).core (T.test i)}
    {B : DifferentiatedPacketBounds T E} {i : κ} {u : ℝ}
    (h : SafeColumn (E i) B.threshold B.constant u) :
    SafeColumn (memberEvaluation Y X₀ W o (E i))
      (memberBounds Y X₀ W o B).threshold (memberBounds Y X₀ W o B).constant u := by
  cases o with
  | none => exact h
  | some o' =>
    cases o' with
    | none => exact safeColumn (Y.core) (X₀) h
    | some _ => exact h

private theorem member_lossFactorsAt {C : PacketCore Tag F n b} (Y : FrameAtom C) (X₀ : ItemDomainLists m n b)
    {ι : Type} (W : ι → FrameAtom C) {R : PacketRequest m n k b} {κ : Type}
    {T : ControlledPacketTests F b R κ} (o : Option (Option ι))
    {E : ∀ i, PacketEvaluation (Option.elim o (FrameAtom.context C)
      (fun o' => Option.elim o' (Y) W)).core (T.test i)}
    (B : DifferentiatedPacketBounds T E)
    {epsilon c : ℝ} {i : κ} {sign : Bool} {j : Fin m} {z : ℂ} {cost : ℝ}
    (h : NumericalLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData epsilon c i sign j z cost) :
    NumericalLossFactorsAt (memberBounds Y X₀ W o B).toUniformPacketBounds
      (memberBounds Y X₀ W o B).fixedSourceLossData epsilon c i sign j z cost := by
  cases o with
  | none => exact h
  | some o' =>
    cases o' with
    | none => exact h
    | some _ => exact h

private theorem member_joinLossFactorsAt {C : PacketCore Tag F n b} (Y : FrameAtom C) (X₀ : ItemDomainLists m n b)
    {ι : Type} (W : ι → FrameAtom C) {R : PacketRequest m n k b} {κ : Type}
    {T : ControlledPacketTests F b R κ} (o : Option (Option ι))
    {E : ∀ i, PacketEvaluation (Option.elim o (FrameAtom.context C)
      (fun o' => Option.elim o' (Y) W)).core (T.test i)}
    (B : DifferentiatedPacketBounds T E)
    {epsilon c w : ℝ} {i : κ} {sign : Bool} {j : Fin m} {z : ℂ}
    (h : NumericalJoinLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData epsilon c w i sign j z) :
    NumericalJoinLossFactorsAt (memberBounds Y X₀ W o B).toUniformPacketBounds
      (memberBounds Y X₀ W o B).fixedSourceLossData epsilon c w i sign j z := by
  cases o with
  | none => exact h
  | some o' =>
    cases o' with
    | none => exact h
    | some _ => exact h

private def originalMemberSourceIndex {C : PacketCore Tag F n b} (Y : FrameAtom C) (X₀ : ItemDomainLists m n b)
    {ι : Type} (W : ι → FrameAtom C) {R : PacketRequest m n k b} {κ : Type}
    {T : ControlledPacketTests F b R κ} :
    ∀ (o : Option (Option ι))
      {E : ∀ i, PacketEvaluation (Option.elim o (FrameAtom.context C)
        (fun o' => Option.elim o' (Y) W)).core (T.test i)}
      {B : DifferentiatedPacketBounds T E},
      PacketSourceIndex (memberBounds Y X₀ W o B).toUniformPacketBounds →
      PacketSourceIndex B.toUniformPacketBounds
  | none, _, _, src => src
  | some none, _, _, src => originalSourceIndex (Y.core) (X₀) src
  | some (some _), _, _, src => src

private theorem member_crossLossAt {C : PacketCore Tag F n b} (Y : FrameAtom C) (X₀ : ItemDomainLists m n b)
    {ι : Type} (W : ι → FrameAtom C) {R : PacketRequest m n k b} {κ : Type}
    {T : ControlledPacketTests F b R κ} (o o' : Option (Option ι))
    {E : ∀ i, PacketEvaluation (Option.elim o (FrameAtom.context C)
      (fun x => Option.elim x (Y) W)).core (T.test i)}
    {E' : ∀ i, PacketEvaluation (Option.elim o' (FrameAtom.context C)
      (fun x => Option.elim x (Y) W)).core (T.test i)}
    (B : DifferentiatedPacketBounds T E) (B' : DifferentiatedPacketBounds T E')
    (src : PacketSourceIndex (memberBounds Y X₀ W o' B').toUniformPacketBounds)
    {H : RateThreshold m} {epsilon c w : ℝ}
    (h : NumericalCrossLossAt B.toUniformPacketBounds B.fixedSourceLossData
      (originalMemberSourceIndex Y X₀ W o' src) H epsilon c w) :
    NumericalCrossLossAt (memberBounds Y X₀ W o B).toUniformPacketBounds
      (memberBounds Y X₀ W o B).fixedSourceLossData src H epsilon c w := by
  cases o' with
  | none =>
    exact ⟨fun hjoin z hz hready =>
        member_lossFactorsAt Y X₀ W o B (h.1 hjoin z hz hready),
      fun j hjoin z hz hready =>
        member_joinLossFactorsAt Y X₀ W o B (h.2 j hjoin z hz hready)⟩
  | some x =>
    cases x with
    | none =>
      exact ⟨fun hjoin z hz hready =>
          member_lossFactorsAt Y X₀ W o B
            (h.1 ((sourceIndex_joinIndex (Y.core) (X₀) src).symm.trans hjoin) z (activeOriginal Y.core X₀ src hz) hready),
        fun j hjoin z hz hready =>
          member_joinLossFactorsAt Y X₀ W o B
            (h.2 j ((sourceIndex_joinIndex (Y.core) (X₀) src).symm.trans hjoin) z (activeOriginal Y.core X₀ src hz) hready)⟩
    | some _ =>
      exact ⟨fun hjoin z hz hready =>
          member_lossFactorsAt Y X₀ W o B (h.1 hjoin z hz hready),
        fun j hjoin z hz hready =>
          member_joinLossFactorsAt Y X₀ W o B (h.2 j hjoin z hz hready)⟩

private theorem member_crossLossEvent {C : PacketCore Tag F n b} (Y : FrameAtom C) (X₀ : ItemDomainLists m n b)
    {ι : Type} (W : ι → FrameAtom C) {R : PacketRequest m n k b} {κ : Type}
    {T : ControlledPacketTests F b R κ} (o o' : Option (Option ι))
    {E : ∀ i, PacketEvaluation (Option.elim o (FrameAtom.context C)
      (fun x => Option.elim x (Y) W)).core (T.test i)}
    {E' : ∀ i, PacketEvaluation (Option.elim o' (FrameAtom.context C)
      (fun x => Option.elim x (Y) W)).core (T.test i)}
    (B : DifferentiatedPacketBounds T E) (B' : DifferentiatedPacketBounds T E')
    {weight : ℝ}
    (h : FixedCrossLossEvent B.toUniformPacketBounds B.fixedSourceLossData
      B'.toUniformPacketBounds weight) :
    FixedCrossLossEvent (memberBounds Y X₀ W o B).toUniformPacketBounds
      (memberBounds Y X₀ W o B).fixedSourceLossData
      (memberBounds Y X₀ W o' B').toUniformPacketBounds weight := by
  intro epsilon hε
  obtain ⟨K₀, H₀, hallowed, htail⟩ := h epsilon hε
  refine ⟨K₀, H₀, hallowed, ?_⟩
  intro K H hK hH
  obtain ⟨hKnn, hcross⟩ := htail K H hK hH
  refine ⟨hKnn, fun hU hU' src => ?_⟩
  rw [memberBounds_threshold Y X₀ W o B] at hU
  rw [memberBounds_threshold Y X₀ W o' B'] at hU'
  exact member_crossLossAt Y X₀ W o o' B B' src
    (hcross hU hU' (originalMemberSourceIndex Y X₀ W o' src))

private theorem member_joinRoom {C : PacketCore Tag F n b} (Y : FrameAtom C) (X₀ : ItemDomainLists m n b)
    {ι : Type} (W : ι → FrameAtom C) {R : PacketRequest m n k b} {κ : Type}
    {T : ControlledPacketTests F b R κ} (o' : Option (Option ι))
    {E' : ∀ i, PacketEvaluation (Option.elim o' (FrameAtom.context C)
      (fun x => Option.elim x (Y) W)).core (T.test i)}
    (B' : DifferentiatedPacketBounds T E') {w : ℝ}
    (hroom : ∀ (src : PacketSourceIndex B'.toUniformPacketBounds) j,
      src.term.mechanism.joinIndex = some j →
        w * (T.test src.member).geometry.constant *
            (T.test src.member).geometry.epsilon j ≤
          B'.joinReserve * (src.term.precision * src.term.costLower))
    (src : PacketSourceIndex (memberBounds Y X₀ W o' B').toUniformPacketBounds)
    (j : Fin m) (hj : src.term.mechanism.joinIndex = some j) :
    w * (T.test src.member).geometry.constant *
        (T.test src.member).geometry.epsilon j ≤
      (memberBounds Y X₀ W o' B').joinReserve *
        (src.term.precision * src.term.costLower) := by
  cases o' with
  | none => exact hroom src j hj
  | some x =>
    cases x with
    | none =>
      exact hroom (originalSourceIndex (Y.core) (X₀) src) j
        ((sourceIndex_joinIndex (Y.core) (X₀) src).symm.trans hj)
    | some _ => exact hroom src j hj

private def frameEstimates {C : PacketCore Tag F n b} (Y : FrameAtom C) (X₀ : ItemDomainLists m n b)
    {ι : Type} (W : ι → FrameAtom C) {R : PacketRequest m n k b} {κ : Type}
    {T : ControlledPacketTests F b R κ} {s' : ℕ} (index' : Fin s' → Option (Option ι))
    {seed₀ : ∀ e i, PacketEvaluation
      (Option.elim (index' e) (FrameAtom.context C) (fun o => Option.elim o (Y) W)).core
      (T.test i)}
    (seed₁ : ∀ e i, PacketEvaluation
      (Option.elim (index' e) (FrameAtom.context C) (fun o => Option.elim o (itemGuardAtom Y X₀) W)).core
      (T.test i))
    (hseed : ∀ e i sign j, (seed₁ e i).lift sign j = (seed₀ e i).lift sign j)
    (B₀ : FrameEstimates T s'
      (fun e => Option.elim (index' e) (FrameAtom.context C) (fun o => Option.elim o (Y) W))
      seed₀ (fun _ _ _ _ => True)) :
    FrameEstimates T s'
      (fun e => Option.elim (index' e) (FrameAtom.context C) (fun o => Option.elim o (itemGuardAtom Y X₀) W))
      seed₁ (fun _ _ _ _ => True) where
  evaluation := fun e i => memberEvaluation Y X₀ W (index' e) (B₀.evaluation e i)
  same_lifts := fun e i sign j => by
    rw [memberEvaluation_lift Y X₀ W (index' e) (B₀.evaluation e i) sign j,
      B₀.same_lifts e i sign j, hseed e i sign j]
  good_evaluation := fun _ _ => trivial
  growthBound := B₀.growthBound
  growth := fun e L hL => memberGrowth Y X₀ W (index' e) (B₀.growth e L hL)
  bounds := fun e => memberBounds Y X₀ W (index' e) (B₀.bounds e)
  commonThreshold := B₀.commonThreshold
  common_threshold_expressions := B₀.common_threshold_expressions
  common_comparisons_diverge := B₀.common_comparisons_diverge
  bounds_ready := fun e i u hu => by
    rw [memberBounds_threshold Y X₀ W (index' e) (B₀.bounds e)]
    exact B₀.bounds_ready e i u hu
  crossJoinWeight := B₀.crossJoinWeight
  crossJoinWeight_nonnegative := B₀.crossJoinWeight_nonnegative
  cross_loss := fun e e' =>
    member_crossLossEvent Y X₀ W (index' e) (index' e')
      (B₀.bounds e) (B₀.bounds e') (B₀.cross_loss e e')
  cross_join_room := fun e e' src j hj =>
    member_joinRoom Y X₀ W (index' e') (B₀.bounds e')
      (B₀.cross_join_room e e') src j hj
  common_join_room := by
    obtain ⟨w, hw, hdom, hroom⟩ := B₀.common_join_room
    exact ⟨w, hw, hdom, fun e' src j hj =>
      member_joinRoom Y X₀ W (index' e') (B₀.bounds e') (hroom e') src j hj⟩
  common_safe_columns := by
    intro i a hstart hready
    obtain ⟨u, hu, hsafe⟩ := B₀.common_safe_columns i a hstart hready
    exact ⟨u, hu, fun e =>
      memberSafeColumn Y X₀ W (index' e) (hsafe e)⟩

private theorem context_keep_cutoff {C : PacketCore Tag F n b} (Y : FrameAtom C) (X₀ : ItemDomainLists m n b)
    {β : Type} {Src : β → SeededFrameAtom C}
    {prepare' : PacketRequest m n k b → PacketRequest m n k b}
    {refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R)}
    {ι : Type} (W : ι → FrameAtom C) (xc : β)
    (ρ : SeedRecipe Src prepare' refines' (itemGuardAtom Y X₀))
    (ρs : ∀ i, SeedRecipe Src prepare' refines' (W i))
    (o : Option (Option ι)) (ho : o = none)
    {R' O : PacketRequest m n k b} (hPO : (prepare' R').Refines O)
    (T : PacketTest F n b O) (E : PacketEvaluation C T)
    (Es : ∀ x, PacketEvaluation (Src ((SeedRecipe.withContext
      (SeedRecipe.context Src prepare' refines' xc)
      (SeedRecipe.withNew ρ ρs) o).source x)).core T)
    (hEs : ∀ x sign j, (Es x).lift sign j = E.lift sign j)
    (F₀ : PacketEvaluation (Option.elim o (FrameAtom.context C)
      (fun o' => Option.elim o' (Y) W)).core
      (T.weaken (PacketRequest.frameOverlay_refines_right ((refines' R').trans hPO))))
    (hK : ∀ c, (F₀.cutoff c).lift =
      (((SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' xc)
        (SeedRecipe.withNew (originalRecipe Y X₀ ρ) ρs) o).target R' O hPO T E
        (toOriginalSourceEval Y X₀ xc ρ ρs o Es)
        (toOriginalSourceLift Y X₀ xc ρ ρs o E Es hEs)).cutoff c).lift) :
    ∀ c, ((memberEvaluation Y X₀ W o F₀).cutoff c).lift =
      (((SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' xc)
        (SeedRecipe.withNew ρ ρs) o).target R' O hPO T E Es hEs).cutoff c).lift := by
  subst ho
  exact hK

/-- Joint estimates of the members and an atom pass to the atom with one more layer of item
domains, member by member at the same tests and constants. The atom is a variable. -/
private theorem jointEstimates {C : PacketCore Tag F n b} (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C) (xc : β)
    (prepare' : PacketRequest m n k b → PacketRequest m n k b)
    (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R))
    {ι : Type} (W : ι → FrameAtom C) (ρs : ∀ i, SeedRecipe Src prepare' refines' (W i))
    (Y : FrameAtom C) (X₀ : ItemDomainLists m n b)
    (ρ : SeedRecipe Src prepare' refines' (itemGuardAtom Y X₀))
    (s' : ℕ) (index' : Fin s' → Option (Option ι)) (growth : Fin s' → PacketRequest m n k b → ℝ)
    (base : RecipeOverlayFrameEstimates D Src prepare' refines' s'
      (fun e => Option.elim (index' e) (FrameAtom.context C) (fun o => Option.elim o Y W))
      (fun e => SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' xc)
        (SeedRecipe.withNew (originalRecipe Y X₀ ρ) ρs) (index' e))
      growth (fun e => index' e = none)) :
    RecipeOverlayFrameEstimates D Src prepare' refines' s'
      (fun e => Option.elim (index' e) (FrameAtom.context C)
        (fun o => Option.elim o (itemGuardAtom Y X₀) W))
      (fun e => SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' xc)
        (SeedRecipe.withNew ρ ρs) (index' e))
      growth (fun e => index' e = none) := by
  intro R' O hPO hplan κ T E E₀ hgood hE₀
  let E₀' : ∀ e x i, PacketEvaluation (Src ((SeedRecipe.withContext
      (SeedRecipe.context Src prepare' refines' xc)
      (SeedRecipe.withNew (originalRecipe Y X₀ ρ) ρs) (index' e)).source x)).core (T.test i) :=
    fun e x i => toOriginalSourceEval Y X₀ xc ρ ρs (index' e) (fun y => E₀ e y i) x
  have hgood' : ∀ e x i, (Src ((SeedRecipe.withContext
      (SeedRecipe.context Src prepare' refines' xc)
      (SeedRecipe.withNew (originalRecipe Y X₀ ρ) ρs) (index' e)).source x)).Good O
        (T.test i) (E₀' e x i) :=
    fun e x i => toOriginalSourceGood Y X₀ xc ρ ρs (index' e)
      (fun y => E₀ e y i) (fun y => hgood e y i) x
  have hE₀' : ∀ e x i sign j, (E₀' e x i).lift sign j = (E i).lift sign j :=
    fun e x i sign j => toOriginalSourceLift Y X₀ xc ρ ρs (index' e) (E i)
      (fun y => E₀ e y i) (fun y => hE₀ e y i) x sign j
  obtain ⟨B₀, hB₀, hB₀keep⟩ := base R' O hPO hplan κ T E E₀' hgood' hE₀'
  let seed₁ : ∀ e i, PacketEvaluation
      (Option.elim (index' e) (FrameAtom.context C) (fun o => Option.elim o (itemGuardAtom Y X₀) W)).core
      ((T.weaken (PacketRequest.frameOverlay_refines_right ((refines' R').trans hPO)) rfl).test i) :=
    fun e i => (SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' xc)
      (SeedRecipe.withNew ρ ρs) (index' e)).target R' O hPO (T.test i) (E i)
      (fun x => E₀ e x i) (fun x => hE₀ e x i)
  have hseed : ∀ e i sign j, (seed₁ e i).lift sign j =
      ((SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' xc)
        (SeedRecipe.withNew (originalRecipe Y X₀ ρ) ρs) (index' e)).target R' O hPO (T.test i) (E i)
        (fun x => E₀' e x i) (fun x => hE₀' e x i)).lift sign j := by
    intro e i sign j
    rw [(SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' xc)
        (SeedRecipe.withNew ρ ρs) (index' e)).target_lifts R' O hPO (T.test i) (E i)
        (fun x => E₀ e x i) (fun x => hE₀ e x i) sign j,
      (SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' xc)
        (SeedRecipe.withNew (originalRecipe Y X₀ ρ) ρs) (index' e)).target_lifts R' O hPO (T.test i)
        (E i) (fun x => E₀' e x i) (fun x => hE₀' e x i) sign j]
  refine ⟨frameEstimates Y X₀ W index' seed₁ hseed B₀, hB₀, ?_⟩
  intro e he i c
  exact context_keep_cutoff Y X₀ W xc ρ ρs (index' e) he hPO
    (T.test i) (E i) (fun x => E₀ e x i) (fun x => hE₀ e x i)
    (B₀.evaluation e i) (hB₀keep e he i) c

/-- The joint estimates of every recipe of an atom whose sources satisfy `P` give those of every
recipe of the copied atom whose sources satisfy `P`: the sources are literally the same. -/
theorem jointEstimates_of_sources {C : PacketCore Tag F n b} (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C) (xc : β)
    (prepare' : PacketRequest m n k b → PacketRequest m n k b)
    (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R))
    {ι : Type} (W : ι → FrameAtom C) (ρs : ∀ i, SeedRecipe Src prepare' refines' (W i))
    (Y : FrameAtom C) (X₀ : ItemDomainLists m n b)
    (s' : ℕ) (index' : Fin s' → Option (Option ι)) (growth : Fin s' → PacketRequest m n k b → ℝ)
    (P : ∀ N : ℕ, (Fin N → β) → Prop)
    (base : ∀ ρ₀ : SeedRecipe Src prepare' refines' Y, P ρ₀.sourceCount ρ₀.source →
      RecipeOverlayFrameEstimates D Src prepare' refines' s'
        (fun e => Option.elim (index' e) (FrameAtom.context C) (fun o => Option.elim o Y W))
        (fun e => SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' xc)
          (SeedRecipe.withNew ρ₀ ρs) (index' e))
        growth (fun e => index' e = none))
    (ρ : SeedRecipe Src prepare' refines' (itemGuardAtom Y X₀)) (hP : P ρ.sourceCount ρ.source) :
    RecipeOverlayFrameEstimates D Src prepare' refines' s'
      (fun e => Option.elim (index' e) (FrameAtom.context C)
        (fun o => Option.elim o (itemGuardAtom Y X₀) W))
      (fun e => SeedRecipe.withContext (SeedRecipe.context Src prepare' refines' xc)
        (SeedRecipe.withNew ρ ρs) (index' e))
      growth (fun e => index' e = none) :=
  jointEstimates D Src xc prepare' refines' W ρs Y X₀ ρ s' index' growth (base (originalRecipe Y X₀ ρ) hP)

/-- The copied recipe has literally the same sources: every fact on them passes on. -/
theorem recipe_sources {C : PacketCore Tag F n b} {β : Type} {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)} {Y : FrameAtom C}
    (ρ : SeedRecipe Src prepare refines Y) (X : ItemDomainLists m n b)
    (P : ∀ N : ℕ, (Fin N → β) → Prop) (source : P ρ.sourceCount ρ.source) :
    P (itemGuardRecipe ρ X).sourceCount (itemGuardRecipe ρ X).source := source

/-- The stored seeds of a recipe are those of the copied recipe. -/
theorem recipe_seeds {C : PacketCore Tag F n b} {D : PacketData C} {β : Type} {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)} {Y : FrameAtom C}
    (ρ : SeedRecipe Src prepare refines Y) (X : ItemDomainLists m n b)
    (seeds : FrameStateSeeds D Src prepare refines ρ) :
    FrameStateSeeds D Src prepare refines (itemGuardRecipe ρ X) := seeds

/-- The cutoffs of the copied atom are those of the original one. -/
theorem atom_cutoffValues {C : PacketCore Tag F n b} (Y : FrameAtom C) (X : ItemDomainLists m n b)
    (values : ∀ (c : Y.core.Cutoff) r s, (Y.core.cutoff c).value r = (Y.core.cutoff c).value s) :
    ∀ (c : (itemGuardAtom Y X).core.Cutoff) r s,
      ((itemGuardAtom Y X).core.cutoff c).value r = ((itemGuardAtom Y X).core.cutoff c).value s := values

end Hilbert16.FramePolynomial.ItemGuard
