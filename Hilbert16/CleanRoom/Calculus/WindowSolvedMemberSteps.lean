import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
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
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.FilledAtlas
import Hilbert16.CleanRoom.Calculus.MemberReads
import Hilbert16.CleanRoom.Calculus.NonnegativeOldSteps
import Hilbert16.CleanRoom.Calculus.OldAnswerReads
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SelectedListTrialReply
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedMemberAtlas
import Hilbert16.CleanRoom.Calculus.SolvedMemberSteps
import Hilbert16.CleanRoom.Calculus.SourcePayments
import Hilbert16.CleanRoom.Calculus.SourceSteps
import Hilbert16.CleanRoom.Calculus.SymbolChildren
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialPointSteps
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowFringeReads
import Hilbert16.CleanRoom.Calculus.WindowOldAnswerReads
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.Calculus.WindowSolvedMemberAtlas
import Hilbert16.CleanRoom.Calculus.WindowSourceSteps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.SymbolTransport
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # What an old answer pays for the steps of one member

An old answer pays on the trials through the sheets the transitions of the sources of the atlas of one member and of each of its
backgrounds, where the old members ask them: the main source at the old member of the same index, with the uses of the bands of the
backgrounds at nonzero prefixes, the equations at their members and the owning symbols in tail requests of the context member. Where
the read terms are trimmed the transitions are given. All steps are read at one threshold and one constant.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,223–241,280–313,356–402,494–537,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)
open Hilbert16.OrdinaryPacketPackages (ProductRoom)
open Hilbert16.RetestCompatibility.DerivativePassive (retainedSymbols_sources)
open Hilbert16.ExponentialMonomial (castLeaf)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}

/-- An old answer containing the finite demands also contains their steps. -/
theorem OldStepAsked.mono_demands
    {W W' : Fin v → PacketRequest m (n + q) k (Fin.append b u)} (included : ∀ x, DemandsIn (W x) (W' x))
    {x : Fin v} {equation : Fin q → Fin v} {symbolAsk : Fin m → Fin q → Bool → List (TransitionRequest m)}
    {s : Option (Fin m)} {src : Source m q} {t : TransitionRequest m}
    (asked : OldStepAsked W x equation symbolAsk s src t) :
    OldStepAsked W' x equation symbolAsk s src t := by
  cases src with
  | main =>
      cases s with
      | none => exact (included x).transitions t asked
      | some l => exact ⟨(included x).transitions t asked.1, fun h => (included x).uses _ (asked.2 h)⟩
  | equation r => cases s <;> exact (included (equation r)).transitions t asked
  | symbol j i im => cases s <;> exact asked

namespace WindowSheetService

open SheetService (memberAtlas memberClean)

/-- What an old answer pays for the steps of the atlas of one member and of those of its backgrounds, at one threshold and one
constant, for every next determinations which follow the trials: the steps of every band at every budget whose old transitions the
old members ask. Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,223–241,280–313,356–402,494–537,795–855`. -/
theorem exists_member_steps_of_marked_members
    {W : ListRequest m (n + q) k v (Fin.append b u)}
    (X : WindowSheetService G V mark branch J ρ W.controls A (N + 1))
    {C : PacketCore Tag F (n + q) (Fin.append b u)} {clean : Bool} {x : Fin v} (core : (old x).core = C)
    (backAtlas : ∀ l, C.backgroundAtlas l = S.context.backgroundAtlas l) {d : ℕ}
    (wordsx : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ (W.member x).derivatives)
    {equation : Fin q → Fin v} (atlas : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (wordse : ∀ r, ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ (W.member (equation r)).derivatives)
    {ctx : Fin v} (D : ProductRoom S.context) (ctxCore : (old ctx).core = D.core)
    {symbolAsk : Fin m → Fin q → Bool → List (TransitionRequest m)}
    (tails : ∀ (j : Fin m) (i : Fin q) (im : Bool), ∃ (r : ℕ) (R' Q : Fin r → PacketRequest m (n + q) k (Fin.append b u))
      (hR : ∀ p, TailRequest j (R' p)) (hQ : ∀ p, TailRequest j (Q p)), (∀ p, (Q p).GrowthExtension (R' p) ∧ TailUsesGuarded (R' p) ∧
      ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (R' p) (hR p)).Refines (W.member ctx) ∧
      ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (Q p) (hQ p)).Refines (W.member ctx) ∧
      (contextSymbols S j (unknownDerivativeSlot n k i im)).sideNeed (R' p)
        (g ctx ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (R' p) (hR p))) ≤ (R' p).minimumSideWeight ∧
      (∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ (Q p).derivatives)) ∧
      ∀ τ ∈ symbolAsk j i im, ∃ p, τ ∈ (R' p).transitions)
    {Wask : Fin v → PacketRequest m (n + q) k (Fin.append b u)}
    (into : ∀ e, DemandsIn (Wask e) (W.member e))
    (trimmed : ∃ (H₀ : RateThreshold m) (K₀ : ℝ), CommonFar X.serving.actual H₀ ∧
      ∀ s sign (j : Fin m) (src : Source m q) (ν : FlagExponent m) (β : ℝ),
        TrimmedAt (memberClean clean s) j src (prefixOf j.castSucc ν) →
        (∃ a ∈ (packetAtlas (contextSymbols S) (memberAtlas C s) src).tree.children sign j (prefixOf j.castSucc ν), a < 0) →
        OldStepAsked Wask x equation symbolAsk s src ⟨sign, j, prefixOf j.castSucc ν, β⟩ →
        ∃ next' : X.Index → Bool → Fin m → Tag, (∀ i (h : j.val + 1 < m), next' i sign j = X.old i sign ⟨j.val + 1, h⟩) ∧
          StepsPaidAt X.serving.actual X.trials.point X.trialOwner X.old next' (fun sign j => S.context.logarithm sign j j)
            (packetAtlas (contextSymbols S) (memberAtlas C s) src) true [⟨sign, j, prefixOf j.castSucc ν, β⟩] d H₀ K₀)
    (rooms : ∀ s sign (j : Fin m) (src : Source m q) (ν : FlagExponent m) (β : ℝ),
      OldStepAsked (fun y => W.member y) x equation symbolAsk s src ⟨sign, j, prefixOf j.castSucc ν, β⟩ →
      j.val + 1 = m → ∀ y ∈ Set.range X.trials.input,
      ∀ e ∈ (packetAtlas (contextSymbols S) (memberAtlas C s) src).tree.children sign j (prefixOf j.castSucc ν), e < max 0 β + 1 →
      ∀ h : (PacketLabel.child j (prefixOf j.castSucc ν) e).1.val = m,
        (fun l => y (Fin.castAdd k l)) ∈ coefficientRoom (packetAtlas (contextSymbols S) (memberAtlas C s) src) sign (castLeaf _ h))
    (trialReply : X.MarkedMemberReplies frameCut old g (W := W)) :
    ∃ (H : RateThreshold m) (K : ℝ), CommonFar X.serving.actual H ∧
      ∀ s sign (j : Fin m) (next : X.Index → Bool → Fin m → Tag),
        (∀ i (h : j.val + 1 < m), next i sign j = X.old i sign ⟨j.val + 1, h⟩) →
        ∀ (Z : Finset (Source m q × FlagExponent m)) (β : ℝ),
        (∀ y ∈ Z, Source.At (j.val + 1) y.1 → y.2 ∈ readLabels (contextSymbols S) (memberAtlas C s) (memberClean clean s) sign y.1 j.val →
          OldStepAsked Wask x equation symbolAsk s y.1 ⟨sign, j, prefixOf j.castSucc y.2, β⟩) →
        PointStepsRead (contextSymbols S) (memberAtlas C s) (memberClean clean s) X.serving.actual X.trials.point X.trialOwner X.old next sign j Z β d H K
          (Set.range X.trials.input) := by
  classical
  have refl : (W.member x).Refines (W.member x) := PacketRequest.refines_refl _
  have refle (r : Fin q) : (W.member (equation r)).Refines (W.member (equation r)) :=
    PacketRequest.refines_refl _
  obtain ⟨Hx, Kx, _, _, nxx, commonx, _, _, followsx, _, _, stepsx, backStepsx, _⟩ :=
    X.old_paid_of_marked_member refl wordsx trialReply
  choose He Ke pe Me nxe commone Ke0 pe0 followse rawse backse stepse backStepse flate using fun r : Fin q =>
    X.old_paid_of_marked_member (refle r) (wordse r) trialReply
  have symb (y : Fin m × Fin q × Bool) : ∃ (H : RateThreshold m) (K : ℝ), CommonFar X.serving.actual H ∧
      ∃ next' : X.Index → Bool → Fin m → Tag, (∀ i sign (j : Fin m) (h : j.val + 1 < m), next' i sign j = X.old i sign ⟨j.val + 1, h⟩) ∧
        StepsPaid X.serving.actual X.old next' (fun sign j => S.context.logarithm sign j j)
          (contextSymbols S y.1 (unknownDerivativeSlot n k y.2.1 y.2.2)).atlas false (symbolAsk y.1 y.2.1 y.2.2) d H K := by
    obtain ⟨r, R', Q, hR, hQ, each', asks⟩ := tails y.1 y.2.1 y.2.2
    obtain ⟨nx, follows', paid⟩ :=
      X.symbols_paid_of_marked_member D ctxCore trialReply
    have paidP : ∀ p, ∃ (H : RateThreshold m) (K' : ℝ), CommonFar X.serving.actual H ∧
        StepsPaid X.serving.actual X.old nx (fun sign j => S.context.logarithm sign j j)
          (contextSymbols S y.1 (unknownDerivativeSlot n k y.2.1 y.2.2)).atlas false (R' p).transitions d H K' := by
      intro p
      obtain ⟨extension, guarded, pays, pays₀, side, words⟩ := each' p
      obtain ⟨H, K', p', common, _, _, _, steps⟩ := paid (contextSymbols S y.1 (unknownDerivativeSlot n k y.2.1 y.2.2))
        (retainedSymbols_sources S.context S.contextData y.1 (unknownDerivativeSlot n k y.2.1 y.2.2)).choose_spec.2.2
        (hR p) (hQ p) extension guarded pays pays₀ side words
      exact ⟨H, K', common, steps⟩
    choose Hs Ks commons steps using paidP
    obtain ⟨H, common, ready⟩ := exists_common_threshold_of_finite X.serving.actual Hs commons
    exact ⟨H, ∑ p, |Ks p|, common, nx, follows', StepsPaid.of_cover steps asks (fun p _ _ h => ready h p)
      fun p => (le_abs_self _).trans (Finset.single_le_sum (f := fun p => |Ks p|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p))⟩
  choose Hs Ks commons nxs followss stepss using symb
  obtain ⟨H₀, K₀, common₀, trim⟩ := trimmed
  let Hf : Bool ⊕ (Fin q ⊕ (Fin m × Fin q × Bool)) → RateThreshold m := fun
    | .inl true => Hx
    | .inl false => H₀
    | .inr (.inl r) => He r
    | .inr (.inr y) => Hs y
  obtain ⟨H, common, ready⟩ := exists_common_threshold_of_finite X.serving.actual Hf fun
    | .inl true => commonx
    | .inl false => common₀
    | .inr (.inl r) => commone r
    | .inr (.inr y) => commons y
  let K : ℝ := |Kx| + |K₀| + ∑ r, |Ke r| + ∑ y, |Ks y|
  have boundx : Kx ≤ K := by
    have := Finset.sum_nonneg (fun r (_ : r ∈ Finset.univ) => abs_nonneg (Ke r))
    have := Finset.sum_nonneg (fun y (_ : y ∈ Finset.univ) => abs_nonneg (Ks y))
    have := le_abs_self Kx
    have := abs_nonneg K₀
    simp only [K]
    linarith
  have bound₀ : K₀ ≤ K := by
    have := Finset.sum_nonneg (fun r (_ : r ∈ Finset.univ) => abs_nonneg (Ke r))
    have := Finset.sum_nonneg (fun y (_ : y ∈ Finset.univ) => abs_nonneg (Ks y))
    have := le_abs_self K₀
    have := abs_nonneg Kx
    simp only [K]
    linarith
  have bounde (r : Fin q) : Ke r ≤ K := by
    have := Finset.single_le_sum (f := fun r => |Ke r|) (fun r _ => abs_nonneg _) (Finset.mem_univ r)
    have := Finset.sum_nonneg (fun y (_ : y ∈ Finset.univ) => abs_nonneg (Ks y))
    have := le_abs_self (Ke r)
    have := abs_nonneg Kx
    have := abs_nonneg K₀
    simp only [K]
    linarith
  have bounds (y : Fin m × Fin q × Bool) : Ks y ≤ K := by
    have := Finset.single_le_sum (f := fun y => |Ks y|) (fun y _ => abs_nonneg _) (Finset.mem_univ y)
    have := Finset.sum_nonneg (fun r (_ : r ∈ Finset.univ) => abs_nonneg (Ke r))
    have := le_abs_self (Ks y)
    have := abs_nonneg Kx
    have := abs_nonneg K₀
    simp only [K]
    linarith
  refine ⟨H, K, common, fun s sign j next follows Z β asked => pointStepsRead_of_steps (contextSymbols S) (memberAtlas C s) (memberClean clean s)
    fun y hy at' hν => ?_⟩
  have finiteAsk := asked y hy at' hν
  have ask := finiteAsk.mono_demands into
  have single : ∀ t ∈ [(⟨sign, j, prefixOf j.castSucc y.2, β⟩ : TransitionRequest m)], t = ⟨sign, j, prefixOf j.castSucc y.2, β⟩ :=
    fun t ht => List.mem_singleton.mp ht
  by_cases hT : TrimmedAt (memberClean clean s) j y.1 (prefixOf j.castSucc y.2) ∧
      ∃ a ∈ (packetAtlas (contextSymbols S) (memberAtlas C s) y.1).tree.children sign j (prefixOf j.castSucc y.2), a < 0
  · obtain ⟨nx, fol, steps⟩ := trim s sign j y.1 y.2 β hT.1 hT.2 finiteAsk
    refine ⟨[⟨sign, j, prefixOf j.castSucc y.2, β⟩], nx, List.mem_singleton_self _, ?_,
      fun i h => (fol i h).trans (follows i h).symm, rooms s sign j y.1 y.2 β ask⟩
    rw [decide_eq_true hT.1]
    exact steps.mono (fun t ht => ht) le_rfl (fun i u h => ready h (.inl false)) bound₀
  · have restore {nx : X.Index → Bool → Fin m → Tag}
        (pays : StepsPaid X.serving.actual X.old nx (fun sign j => S.context.logarithm sign j j)
          (packetAtlas (contextSymbols S) (memberAtlas C s) y.1) false [⟨sign, j, prefixOf j.castSucc y.2, β⟩] d H K) :
        StepsPaid X.serving.actual X.old nx (fun sign j => S.context.logarithm sign j j)
          (packetAtlas (contextSymbols S) (memberAtlas C s) y.1)
          (decide (TrimmedAt (memberClean clean s) j y.1 (prefixOf j.castSucc y.2)))
          [⟨sign, j, prefixOf j.castSucc y.2, β⟩] d H K := by
      apply pays.keeps_nonnegative
      intro t ht trim a child
      rw [single t ht] at child
      exact le_of_not_gt fun neg => hT ⟨of_decide_eq_true trim, a, child, neg⟩
    rcases y with ⟨src, ν⟩
    cases src with
    | main =>
      cases s with
      | none =>
        refine ⟨[⟨sign, j, prefixOf j.castSucc ν, β⟩], nxx, List.mem_singleton_self _, ?_,
          fun i h => (followsx i sign j h).trans (follows i h).symm, rooms none sign j .main ν β ask⟩
        apply StepsPaid.at_points
        apply restore
        have steps := stepsx
        rw [core] at steps
        exact steps.mono (fun t ht => by rw [single t ht]; exact ask) le_rfl (fun i u h => ready h (.inl true)) boundx
      | some l =>
        refine ⟨[⟨sign, j, prefixOf j.castSucc ν, β⟩], nxx, List.mem_singleton_self _, ?_,
          fun i h => (followsx i sign j h).trans (follows i h).symm, rooms (some l) sign j .main ν β ask⟩
        apply StepsPaid.at_points
        apply restore
        have steps := backStepsx l [⟨sign, j, prefixOf j.castSucc ν, β⟩] (fun t ht => by rw [single t ht]; exact ask.1)
          (fun t ht hne => by rw [single t ht] at hne ⊢; exact ask.2 hne)
        have e : packetAtlas (contextSymbols S) (memberAtlas C (some l)) Source.main = S.context.backgroundAtlas l := backAtlas l
        rw [e]
        exact steps.mono (fun t ht => ht) le_rfl (fun i u h => ready h (.inl true)) boundx
    | equation r =>
      refine ⟨[⟨sign, j, prefixOf j.castSucc ν, β⟩], nxe r, List.mem_singleton_self _, ?_,
        fun i h => (followse r i sign j h).trans (follows i h).symm, rooms s sign j (.equation r) ν β ask⟩
      apply StepsPaid.at_points
      apply restore
      have steps := stepse r
      rw [atlas r] at steps
      have ask' : (⟨sign, j, prefixOf j.castSucc ν, β⟩ : TransitionRequest m) ∈ (W.member (equation r)).transitions := by
        cases s <;> exact ask
      exact steps.mono (fun t ht => by rw [single t ht]; exact ask') le_rfl (fun i u h => ready h (.inr (.inl r))) (bounde r)
    | symbol j' i im =>
      refine ⟨[⟨sign, j, prefixOf j.castSucc ν, β⟩], nxs (j', i, im), List.mem_singleton_self _, ?_,
        fun i' h => (followss (j', i, im) i' sign j h).trans (follows i' h).symm, rooms s sign j (.symbol j' i im) ν β ask⟩
      apply StepsPaid.at_points
      apply restore
      have ask' : (⟨sign, j, prefixOf j.castSucc ν, β⟩ : TransitionRequest m) ∈ symbolAsk j' i im := by
        cases s <;> exact ask
      exact (stepss (j', i, im)).mono (fun t ht => by rw [single t ht]; exact ask') le_rfl
        (fun i' u h => ready h (.inr (.inr (j', i, im)))) (bounds (j', i, im))

/-- What an old answer pays for the steps of the atlas of one member and of those of its backgrounds, at one threshold and one
constant, for every next determinations which follow the trials: the steps of every band at every budget whose old transitions the
old members ask. Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,223–241,280–313,356–402,494–537,795–855`. -/
theorem exists_member_steps (A₀ : ListAnswers (V.restrict frameCut) old g) {a : A₀.Answer} (onU : A₀.On a univ)
    (X : WindowSheetService G V mark branch J ρ (A₀.working a).controls A (N + 1))
    {C : PacketCore Tag F (n + q) (Fin.append b u)} {clean : Bool} {x : Fin v} (core : (old x).core = C)
    (backAtlas : ∀ l, C.backgroundAtlas l = S.context.backgroundAtlas l) {d : ℕ}
    (wordsx : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ ((A₀.working a).member x).derivatives)
    {equation : Fin q → Fin v} (atlas : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (wordse : ∀ r, ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ ((A₀.working a).member (equation r)).derivatives)
    {ctx : Fin v} (D : ProductRoom S.context) (ctxCore : (old ctx).core = D.core)
    {symbolAsk : Fin m → Fin q → Bool → List (TransitionRequest m)}
    (tails : ∀ (j : Fin m) (i : Fin q) (im : Bool), ∃ (r : ℕ) (R' Q : Fin r → PacketRequest m (n + q) k (Fin.append b u))
      (hR : ∀ p, TailRequest j (R' p)) (hQ : ∀ p, TailRequest j (Q p)), (∀ p, (Q p).GrowthExtension (R' p) ∧ TailUsesGuarded (R' p) ∧
      ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (R' p) (hR p)).Refines ((A₀.working a).member ctx) ∧
      ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (Q p) (hQ p)).Refines ((A₀.working a).member ctx) ∧
      (contextSymbols S j (unknownDerivativeSlot n k i im)).sideNeed (R' p)
        (g ctx ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (R' p) (hR p))) ≤ (R' p).minimumSideWeight ∧
      (∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ (Q p).derivatives)) ∧
      ∀ τ ∈ symbolAsk j i im, ∃ p, τ ∈ (R' p).transitions)
    {Wask : Fin v → PacketRequest m (n + q) k (Fin.append b u)}
    (into : ∀ e, DemandsIn (Wask e) ((A₀.working a).member e))
    (trimmed : ∃ (H₀ : RateThreshold m) (K₀ : ℝ), CommonFar X.serving.actual H₀ ∧
      ∀ s sign (j : Fin m) (src : Source m q) (ν : FlagExponent m) (β : ℝ),
        TrimmedAt (memberClean clean s) j src (prefixOf j.castSucc ν) →
        (∃ a ∈ (packetAtlas (contextSymbols S) (memberAtlas C s) src).tree.children sign j (prefixOf j.castSucc ν), a < 0) →
        OldStepAsked Wask x equation symbolAsk s src ⟨sign, j, prefixOf j.castSucc ν, β⟩ →
        ∃ next' : X.Index → Bool → Fin m → Tag, (∀ i (h : j.val + 1 < m), next' i sign j = X.old i sign ⟨j.val + 1, h⟩) ∧
          StepsPaidAt X.serving.actual X.trials.point X.trialOwner X.old next' (fun sign j => S.context.logarithm sign j j)
            (packetAtlas (contextSymbols S) (memberAtlas C s) src) true [⟨sign, j, prefixOf j.castSucc ν, β⟩] d H₀ K₀)
    (rooms : ∀ s sign (j : Fin m) (src : Source m q) (ν : FlagExponent m) (β : ℝ),
      OldStepAsked (fun y => (A₀.working a).member y) x equation symbolAsk s src ⟨sign, j, prefixOf j.castSucc ν, β⟩ →
      j.val + 1 = m → ∀ y ∈ Set.range X.trials.input,
      ∀ e ∈ (packetAtlas (contextSymbols S) (memberAtlas C s) src).tree.children sign j (prefixOf j.castSucc ν), e < max 0 β + 1 →
      ∀ h : (PacketLabel.child j (prefixOf j.castSucc ν) e).1.val = m,
        (fun l => y (Fin.castAdd k l)) ∈ coefficientRoom (packetAtlas (contextSymbols S) (memberAtlas C s) src) sign (castLeaf _ h))
    (trialReply : A₀.RepliesOnTrials a X.serving.actual) :
    ∃ (H : RateThreshold m) (K : ℝ), CommonFar X.serving.actual H ∧
      ∀ s sign (j : Fin m) (next : X.Index → Bool → Fin m → Tag),
        (∀ i (h : j.val + 1 < m), next i sign j = X.old i sign ⟨j.val + 1, h⟩) →
        ∀ (Z : Finset (Source m q × FlagExponent m)) (β : ℝ),
        (∀ y ∈ Z, Source.At (j.val + 1) y.1 → y.2 ∈ readLabels (contextSymbols S) (memberAtlas C s) (memberClean clean s) sign y.1 j.val →
          OldStepAsked Wask x equation symbolAsk s y.1 ⟨sign, j, prefixOf j.castSucc y.2, β⟩) →
        PointStepsRead (contextSymbols S) (memberAtlas C s) (memberClean clean s) X.serving.actual X.trials.point X.trialOwner X.old next sign j Z β d H K
          (Set.range X.trials.input) :=
  X.exists_member_steps_of_marked_members core backAtlas wordsx atlas wordse D ctxCore tails into trimmed rooms (X.markedMemberReplies_of_trialReply A₀ onU trialReply)

end WindowSheetService

#print axioms WindowSheetService.exists_member_steps_of_marked_members
#print axioms WindowSheetService.exists_member_steps

end Hilbert16.CleanRoom.Series
