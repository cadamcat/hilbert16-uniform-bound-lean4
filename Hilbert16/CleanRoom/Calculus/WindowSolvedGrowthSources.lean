import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsRead
import Hilbert16.CleanRoom.Calculus.SelectedListTrialReply
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedGrowthDemands
import Hilbert16.CleanRoom.Calculus.SolvedGrowthOrders
import Hilbert16.CleanRoom.Calculus.SolvedGrowthPrice
import Hilbert16.CleanRoom.Calculus.SolvedGrowthTailControls
import Hilbert16.CleanRoom.Calculus.SolvedGrowthTailPlan
import Hilbert16.CleanRoom.Calculus.SolvedMemberAsks
import Hilbert16.CleanRoom.Calculus.SolvedMemberAssembly
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.SolvedMemberTails
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.SolvedTailRequests
import Hilbert16.CleanRoom.Calculus.SymbolCeilingRequests
import Hilbert16.CleanRoom.Calculus.WindowAtlasReads
import Hilbert16.CleanRoom.Calculus.WindowCentralRootBands
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowOldAnswerReads
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.Calculus.WindowSolvedMemberAtlas
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSide
/-! # The old source bounds of a smaller growth request

The old working list contains the finite demands of the smaller
growth request. Its main, equation and owning-tail reads use the
prices of those demands. They can all be read on the same sheet trials.
Source: `03-separation.tex:91–112`; `04-calculus.tex:95–109,288–304,356–402,905–977`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.OrdinaryPacketPackages (ProductRoom)
open SheetService (memberAtlas memberClean)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko}
  {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  {A₀ : ListAnswers (V.restrict frameCut) old g} {a : A₀.Answer}
  {C' : PacketCore G.Lift F n b} {X : SolvedMembers G old C'} {e : Fin v}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {ρ : ℝ} {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι}

namespace MemberSetting

variable (useCentral : Bool) (M : MemberSetting (X.withOperandRoot useCentral) e) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q)
  (equation : Fin q → Fin v) (ctx : Fin v) (tails : MemberGrowthTails M J)

/-- Restrict the old atlas reads to the prepared smaller growth shape.
The terms of the fixed price bound all the reads at the working controls. -/
theorem growth_atlasPaidAtOldControls (Q : PacketRequest m n k b)
    {Wold : ListRequest m (n + q) k v (Fin.append b u)} (roomIn : RoomInRequirements (Wold.member ctx))
    (trial : WindowSheetService G V mark branch J ρ Wold.controls A (M.growthOrder Q + 1))
    (trialReply : trial.MarkedMemberReplies frameCut old g (W := Wold))
    (shape : ∀ x U U', U.SameGrowthShape U' → g x U = g x U')
    (atlasE : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    {extra level : ℕ}
    (kept : ∀ x, DemandsIn ((M.memberKept J equation ctx (M.paidSymbolSet J) (M.paidSymbolSet_free J) (M.paidSymbolSet_band J)).request
      Q (M.growthOrder Q + extra) (concentricRoom (Fin.append b u) one_pos) x) (Wold.member x))
    (spec : ∀ p ∈ partsOf (M.oldItems J) Q, ∀ j i im,
      (tails.pair p.1 p.2 (M.growthOrder Q) j i im).demandLength ≤ extra ∧
      (tails.pair p.1 p.2 (M.growthOrder Q) j i im).controlBound (g ctx) ≤ level)
    (jet : level ≤ Wold.controls.jetOrder) (taylor : level ≤ Wold.controls.taylorOrder)
    (side : (level : ℝ) ≤ Wold.controls.minimumSideWeight) :
    ∃ (H : RateThreshold m) (κ K p M₀ K₀ p₀ : ℝ) (next : trial.Index → Bool → Fin m → Tag),
      κ ≤ Nat.card (Option (Fin m)) * (Nat.card (Source m q) *
        M.growthSourceTotal J equation ctx (M.paidSymbolSet J) (M.paidSymbolSet_free J) (M.paidSymbolSet_band J) g tails.growthRequest Q) ∧
      ∀ s, WindowAtlasPaid (contextSymbols S) (memberAtlas (coreWithRoot (old e).core useCentral) s) (memberClean (X.clean e) s)
        trial ((M.oldItems J).all Q) (M.growthOrder Q) H κ K p M₀ K₀ p₀ next := by
  classical
  let d := M.growthOrder Q
  let C := (old e).core
  let parts := partsOf (M.oldItems J) Q
  let symbolSet := M.paidSymbolSet J
  let free := M.paidSymbolSet_free J
  let band := M.paidSymbolSet_band J
  let recipe := M.memberKept J equation ctx symbolSet free band
  let room := concentricRoom (Fin.append b u) one_pos
  let need (x : Fin v) := recipe.request Q d room x
  let needLarge (x : Fin v) := recipe.request Q (d + extra) room x
  let working (x : Fin v) := Wold.member x
  let ask (x : Fin v) := (working x).withItems (need x)
  have asks (x : Fin v) : (ask x).Refines (working x) :=
    refines_with_working_controls ((recipe.request_demandsIn (DemandsIn.refl Q) x (Nat.le_add_right _ _) room room).trans (kept x))
  have askWords (x : Fin v) (w : List (ComplexDerivativeSlot ((n + q) + k))) (hw : w.length ≤ d) : w ∈ (ask x).derivatives :=
    Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr hw
  let total := M.growthSourceTotal J equation ctx symbolSet free band g tails.growthRequest Q
  have priceMain : |g e (ask e)| ≤ total := by
    rw [price_at_working_controls _ (shape e)]
    exact M.growthSourcePrice_le J equation ctx symbolSet free band g tails.growthRequest Q (.inl ())
  have priceEquation (r : Fin q) : |g (equation r) (ask (equation r))| ≤ total := by
    rw [price_at_working_controls _ (shape (equation r))]
    exact M.growthSourcePrice_le J equation ctx symbolSet free band g tails.growthRequest Q (.inr (.inl r))
  let W := working ctx
  have fits : RoomInRequirements W := roomIn
  suffices original :
    ∃ (H : RateThreshold m) (κ K p M₀ K₀ p₀ : ℝ) (next : trial.Index → Bool → Fin m → Tag),
      κ ≤ Nat.card (Option (Fin m)) * (Nat.card (Source m q) *
        M.growthSourceTotal J equation ctx (M.paidSymbolSet J) (M.paidSymbolSet_free J) (M.paidSymbolSet_band J) g tails.growthRequest Q) ∧
      ∀ s, WindowAtlasPaid (contextSymbols S) (memberAtlas (old e).core s) (memberClean (X.clean e) s)
        trial ((M.oldItems J).all Q) (M.growthOrder Q) H κ K p M₀ K₀ p₀ next by
    obtain ⟨H, κ, K, p, M₀, K₀, p₀, next, price, pay⟩ := original
    exact ⟨H, κ, K, p, M₀, K₀, p₀, next, price, fun s => (pay s).onCoreWithRoot useCentral s⟩
  refine trial.exists_member_atlasPaid_of_marked_members (C := C) (x := e) (clean := X.clean e) rfl M.backAtlas le_rfl
    (fun r => M.equation_zero r) (asks e) priceMain (askWords e)
    (main_labels_asked (contextSymbols S) C (X.clean e) e equation ctx symbolSet (nodeBudgets (M.β J)) (M.oldItems J) free band Q d room)
    (back_uses_asked (contextSymbols S) C (X.clean e) e equation ctx symbolSet (nodeBudgets (M.β J)) (M.oldItems J) free band Q d room)
    atlasE (fun r => ask (equation r)) (fun r => asks (equation r)) (fun r => askWords (equation r))
    (fun s r => equation_labels_asked (contextSymbols S) C (X.clean e) e equation ctx symbolSet
      (nodeBudgets (M.β J)) (M.oldItems J) free band Q d room s r) priceEquation Dc ctxCore ?_ trialReply
  intro s j i im
  let symbol := contextSymbols S j (unknownDerivativeSlot n k i im)
  let part (p : Fin parts.length) := parts.get p
  let pair (p : Fin parts.length) := tails.pair (part p).1 (part p).2 d j i im
  let step (p : Fin parts.length) := withCeilingOf (pair p).step W
  let grow (p : Fin parts.length) := withCeilingOf (pair p).growth W
  let hStep (p : Fin parts.length) := tailRequest_withCeilingOf W (pair p).stepTail
  let hGrow (p : Fin parts.length) := tailRequest_withCeilingOf W (pair p).growthTail
  refine ⟨parts.length, step, grow, hStep, hGrow, fun p => ?_, fun y hy => ?_⟩
  · have mem : part p ∈ partsOf (M.oldItems J) Q := List.get_mem _ _
    have covered := symbols_in (contextSymbols S) C (X.clean e) e equation ctx symbolSet (nodeBudgets (M.β J))
      (M.oldItems J) free band Q (d + extra) room mem
    have control := spec (part p) mem j i im
    obtain ⟨extension, guard, stepPaid, growPaid, sidePaid, price⟩ :=
      (pair p).working (g ctx) (shape ctx)
        (retainedSymbols_ceilingRead S.context S.contextData j _)
        (Hilbert16.RetestCompatibility.DerivativePassive.retainedSymbols_sideBeforeCeiling S.context S.contextData j _)
        covered (kept ctx) fits
        (fun w hw => Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr ((hw.trans control.1).trans (Nat.le_add_left _ _)))
        (control.2.trans jet) (control.2.trans taylor) ((Nat.cast_le.mpr control.2).trans side)
    refine ⟨extension, guard, stepPaid, growPaid, sidePaid, tails.words (part p).1 (part p).2 d j i im, ?_⟩
    change |symbol.growth (grow p) (g ctx (symbol.demand (grow p) (hGrow p)))| ≤ total
    rw [price]
    exact M.growthSourcePrice_le J equation ctx symbolSet free band g tails.growthRequest Q (.inr (.inr (p, j, i, im)))
  · obtain ⟨o, ho, label⟩ := exists_mem_itemLabels hy
    obtain ⟨Pt, mem, hoPt⟩ := exists_part_of_mem_all ho
    obtain ⟨p, hp⟩ := List.mem_iff_get.mp mem
    refine ⟨p, ?_⟩
    change y ∈ (tails.pair (part p).1 (part p).2 d j i im).growth.labels
    change part p = Pt at hp
    rw [hp]
    exact tails.labels Pt.1 Pt.2 d j i im s (itemLabels_mono (Finset.singleton_subset_iff.mpr hoPt) _ label)

/-- Restrict the old atlas reads to the prepared smaller growth shape.
The terms of the fixed price bound all the reads at the working controls. -/
theorem growth_atlasPaidWithRoot (Q : PacketRequest m n k b) (on : A₀.On a univ)
    (trial : WindowSheetService G V mark branch J ρ (A₀.working a).controls A (M.growthOrder Q + 1))
    (trialReply : A₀.RepliesOnTrials a trial.serving.actual)
    (shape : ∀ x U U', U.SameGrowthShape U' → g x U = g x U')
    (atlasE : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    {extra level : ℕ}
    (kept : ∀ x, DemandsIn ((M.memberKept J equation ctx (M.paidSymbolSet J) (M.paidSymbolSet_free J) (M.paidSymbolSet_band J)).request
      Q (M.growthOrder Q + extra) (concentricRoom (Fin.append b u) one_pos) x) ((A₀.working a).member x))
    (spec : ∀ p ∈ partsOf (M.oldItems J) Q, ∀ j i im,
      (tails.pair p.1 p.2 (M.growthOrder Q) j i im).demandLength ≤ extra ∧
      (tails.pair p.1 p.2 (M.growthOrder Q) j i im).controlBound (g ctx) ≤ level)
    (jet : level ≤ (A₀.working a).controls.jetOrder) (taylor : level ≤ (A₀.working a).controls.taylorOrder)
    (side : (level : ℝ) ≤ (A₀.working a).controls.minimumSideWeight) :
    ∃ (H : RateThreshold m) (κ K p M₀ K₀ p₀ : ℝ) (next : trial.Index → Bool → Fin m → Tag),
      κ ≤ Nat.card (Option (Fin m)) * (Nat.card (Source m q) *
        M.growthSourceTotal J equation ctx (M.paidSymbolSet J) (M.paidSymbolSet_free J) (M.paidSymbolSet_band J) g tails.growthRequest Q) ∧
      ∀ s, WindowAtlasPaid (contextSymbols S) (memberAtlas (coreWithRoot (old e).core useCentral) s) (memberClean (X.clean e) s)
        trial ((M.oldItems J).all Q) (M.growthOrder Q) H κ K p M₀ K₀ p₀ next := by
  classical
  let d := M.growthOrder Q
  let C := (old e).core
  let parts := partsOf (M.oldItems J) Q
  let symbolSet := M.paidSymbolSet J
  let free := M.paidSymbolSet_free J
  let band := M.paidSymbolSet_band J
  let recipe := M.memberKept J equation ctx symbolSet free band
  let room := concentricRoom (Fin.append b u) one_pos
  let need (x : Fin v) := recipe.request Q d room x
  let needLarge (x : Fin v) := recipe.request Q (d + extra) room x
  let working (x : Fin v) := (A₀.working a).member x
  let ask (x : Fin v) := (working x).withItems (need x)
  have asks (x : Fin v) : (ask x).Refines (working x) :=
    refines_with_working_controls ((recipe.request_demandsIn (DemandsIn.refl Q) x (Nat.le_add_right _ _) room room).trans (kept x))
  have askWords (x : Fin v) (w : List (ComplexDerivativeSlot ((n + q) + k))) (hw : w.length ≤ d) : w ∈ (ask x).derivatives :=
    Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr hw
  let total := M.growthSourceTotal J equation ctx symbolSet free band g tails.growthRequest Q
  have priceMain : |g e (ask e)| ≤ total := by
    rw [price_at_working_controls _ (shape e)]
    exact M.growthSourcePrice_le J equation ctx symbolSet free band g tails.growthRequest Q (.inl ())
  have priceEquation (r : Fin q) : |g (equation r) (ask (equation r))| ≤ total := by
    rw [price_at_working_controls _ (shape (equation r))]
    exact M.growthSourcePrice_le J equation ctx symbolSet free band g tails.growthRequest Q (.inr (.inl r))
  let W := working ctx
  have fits : RoomInRequirements W := (A₀.fits a ctx (A₀.on_subset a univ {ctx} (subset_univ _) on)).2.2
  suffices original :
    ∃ (H : RateThreshold m) (κ K p M₀ K₀ p₀ : ℝ) (next : trial.Index → Bool → Fin m → Tag),
      κ ≤ Nat.card (Option (Fin m)) * (Nat.card (Source m q) *
        M.growthSourceTotal J equation ctx (M.paidSymbolSet J) (M.paidSymbolSet_free J) (M.paidSymbolSet_band J) g tails.growthRequest Q) ∧
      ∀ s, WindowAtlasPaid (contextSymbols S) (memberAtlas (old e).core s) (memberClean (X.clean e) s)
        trial ((M.oldItems J).all Q) (M.growthOrder Q) H κ K p M₀ K₀ p₀ next by
    obtain ⟨H, κ, K, p, M₀, K₀, p₀, next, price, pay⟩ := original
    exact ⟨H, κ, K, p, M₀, K₀, p₀, next, price, fun s => (pay s).onCoreWithRoot useCentral s⟩
  refine trial.exists_member_atlasPaid A₀ on (C := C) (x := e) (clean := X.clean e) rfl M.backAtlas le_rfl
    (fun r => M.equation_zero r) (asks e) priceMain (askWords e)
    (main_labels_asked (contextSymbols S) C (X.clean e) e equation ctx symbolSet (nodeBudgets (M.β J)) (M.oldItems J) free band Q d room)
    (back_uses_asked (contextSymbols S) C (X.clean e) e equation ctx symbolSet (nodeBudgets (M.β J)) (M.oldItems J) free band Q d room)
    atlasE (fun r => ask (equation r)) (fun r => asks (equation r)) (fun r => askWords (equation r))
    (fun s r => equation_labels_asked (contextSymbols S) C (X.clean e) e equation ctx symbolSet
      (nodeBudgets (M.β J)) (M.oldItems J) free band Q d room s r) priceEquation Dc ctxCore ?_ trialReply
  intro s j i im
  let symbol := contextSymbols S j (unknownDerivativeSlot n k i im)
  let part (p : Fin parts.length) := parts.get p
  let pair (p : Fin parts.length) := tails.pair (part p).1 (part p).2 d j i im
  let step (p : Fin parts.length) := withCeilingOf (pair p).step W
  let grow (p : Fin parts.length) := withCeilingOf (pair p).growth W
  let hStep (p : Fin parts.length) := tailRequest_withCeilingOf W (pair p).stepTail
  let hGrow (p : Fin parts.length) := tailRequest_withCeilingOf W (pair p).growthTail
  refine ⟨parts.length, step, grow, hStep, hGrow, fun p => ?_, fun y hy => ?_⟩
  · have mem : part p ∈ partsOf (M.oldItems J) Q := List.get_mem _ _
    have covered := symbols_in (contextSymbols S) C (X.clean e) e equation ctx symbolSet (nodeBudgets (M.β J))
      (M.oldItems J) free band Q (d + extra) room mem
    have control := spec (part p) mem j i im
    obtain ⟨extension, guard, stepPaid, growPaid, sidePaid, price⟩ :=
      (pair p).working (g ctx) (shape ctx)
        (retainedSymbols_ceilingRead S.context S.contextData j _)
        (Hilbert16.RetestCompatibility.DerivativePassive.retainedSymbols_sideBeforeCeiling S.context S.contextData j _)
        covered (kept ctx) fits
        (fun w hw => Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr ((hw.trans control.1).trans (Nat.le_add_left _ _)))
        (control.2.trans jet) (control.2.trans taylor) ((Nat.cast_le.mpr control.2).trans side)
    refine ⟨extension, guard, stepPaid, growPaid, sidePaid, tails.words (part p).1 (part p).2 d j i im, ?_⟩
    change |symbol.growth (grow p) (g ctx (symbol.demand (grow p) (hGrow p)))| ≤ total
    rw [price]
    exact M.growthSourcePrice_le J equation ctx symbolSet free band g tails.growthRequest Q (.inr (.inr (p, j, i, im)))
  · obtain ⟨o, ho, label⟩ := exists_mem_itemLabels hy
    obtain ⟨Pt, mem, hoPt⟩ := exists_part_of_mem_all ho
    obtain ⟨p, hp⟩ := List.mem_iff_get.mp mem
    refine ⟨p, ?_⟩
    change y ∈ (tails.pair (part p).1 (part p).2 d j i im).growth.labels
    change part p = Pt at hp
    rw [hp]
    exact tails.labels Pt.1 Pt.2 d j i im s (itemLabels_mono (Finset.singleton_subset_iff.mpr hoPt) _ label)

end MemberSetting

namespace MemberSetting

variable (M : MemberSetting X e) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q)
  (equation : Fin q → Fin v) (ctx : Fin v) (tails : MemberGrowthTails M J)

/-- Restrict the old atlas reads to the prepared smaller growth shape.
The terms of the fixed price bound all the reads at the working controls. -/
theorem growth_atlasPaid (Q : PacketRequest m n k b) (on : A₀.On a univ)
    (trial : WindowSheetService G V mark branch J ρ (A₀.working a).controls A (M.growthOrder Q + 1))
    (trialReply : A₀.RepliesOnTrials a trial.serving.actual)
    (shape : ∀ x U U', U.SameGrowthShape U' → g x U = g x U')
    (atlasE : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    {extra level : ℕ}
    (kept : ∀ x, DemandsIn ((M.memberKept J equation ctx (M.paidSymbolSet J) (M.paidSymbolSet_free J) (M.paidSymbolSet_band J)).request
      Q (M.growthOrder Q + extra) (concentricRoom (Fin.append b u) one_pos) x) ((A₀.working a).member x))
    (spec : ∀ p ∈ partsOf (M.oldItems J) Q, ∀ j i im,
      (tails.pair p.1 p.2 (M.growthOrder Q) j i im).demandLength ≤ extra ∧
      (tails.pair p.1 p.2 (M.growthOrder Q) j i im).controlBound (g ctx) ≤ level)
    (jet : level ≤ (A₀.working a).controls.jetOrder) (taylor : level ≤ (A₀.working a).controls.taylorOrder)
    (side : (level : ℝ) ≤ (A₀.working a).controls.minimumSideWeight) :
    ∃ (H : RateThreshold m) (κ K p M₀ K₀ p₀ : ℝ) (next : trial.Index → Bool → Fin m → Tag),
      κ ≤ Nat.card (Option (Fin m)) * (Nat.card (Source m q) *
        M.growthSourceTotal J equation ctx (M.paidSymbolSet J) (M.paidSymbolSet_free J) (M.paidSymbolSet_band J) g tails.growthRequest Q) ∧
      ∀ s, WindowAtlasPaid (contextSymbols S) (memberAtlas (old e).core s) (memberClean (X.clean e) s)
        trial ((M.oldItems J).all Q) (M.growthOrder Q) H κ K p M₀ K₀ p₀ next :=
  growth_atlasPaidWithRoot false M J equation ctx tails Q on trial trialReply shape atlasE Dc ctxCore kept spec jet taylor side

end MemberSetting

#print axioms MemberSetting.growth_atlasPaid
#print axioms MemberSetting.growth_atlasPaidWithRoot
#print axioms MemberSetting.growth_atlasPaidAtOldControls

end Hilbert16.CleanRoom.Series
