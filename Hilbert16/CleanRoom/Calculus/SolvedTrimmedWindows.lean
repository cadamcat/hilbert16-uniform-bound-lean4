import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RootAtlasPayments
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedMemberSteps
import Hilbert16.CleanRoom.Calculus.SourcePayments
import Hilbert16.CleanRoom.Calculus.SourceSteps
import Hilbert16.CleanRoom.Calculus.SymbolChildren
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialPointSteps
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.Retest.PrefixSupport
/-! # The finite cleaned transitions of a solved member

Only a positive main scalar and the equations need a cleaned step
with a negative child. Their finitely many replies are read with one
threshold and one bound on the same served trials.
Source: `04-calculus.tex:223–241,494–537,839–855,1005–1084`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.Retest (FlagExponent)
open SheetService (memberAtlas memberClean)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {Q : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b Q ι}
  {W : PacketRequest m (n + q) k (Fin.append b u)} {N : ℕ}

/-- A cleaned reply on the marked window points reads all zero-prefix
transitions of the finite request. -/
def WindowSheetService.CleanedWindowSteps (Y : WindowSheetService G V mark branch J ρ W A N)
    (K : PacketAtlas Tag F (n + q) (Fin.append b u)) (asked : List (TransitionRequest m)) (d : ℕ) : Prop :=
  ∃ (H : RateThreshold m) (M : ℝ), CommonFar Y.serving.actual H ∧
    ∀ Z : List (TransitionRequest m), (∀ t ∈ Z, t ∈ asked ∧ t.prefixValues = 0) →
      ∃ next : Y.Index → Bool → Fin m → Tag,
        (∀ i sign j (h : j.val + 1 < m), next i sign j = Y.old i sign ⟨j.val + 1, h⟩) ∧
        StepsPaidAt Y.serving.actual Y.trials.point Y.trialOwner Y.old next (fun sign j => S.context.logarithm sign j j)
          K true Z d H M

/-- The window step uses the central germ for the normalized root and
keeps the original children, terms and bound. -/
theorem WindowSheetService.CleanedWindowSteps.rootAtlas
    {Y : WindowSheetService G V mark branch J ρ W A N}
    {K : PacketAtlas Tag F (n + q) (Fin.append b u)} {asked : List (TransitionRequest m)} {d : ℕ}
    (steps : Y.CleanedWindowSteps K asked d) (positive : 0 < m) :
    Y.CleanedWindowSteps (rootAtlas K positive) asked d := by
  obtain ⟨H, M, common, steps⟩ := steps
  refine ⟨H, M, common, fun Z asked => ?_⟩
  obtain ⟨next, lift, steps⟩ := steps Z asked
  refine ⟨next, lift, fun i t ht owned clear high ready => ?_⟩
  obtain ⟨cut, small, read⟩ := steps i t ht owned clear high ready
  exact ⟨cut, small, read.onRootAtlas positive⟩

/-- A zero-prefix step with a negative child belongs to a positive
main scalar or an equation. The backgrounds and the owning symbols
have only nonnegative children at the zero prefixes in question. -/
private theorem trimmed_negative_source {C : PacketCore Tag F (n + q) (Fin.append b u)} {clean sign : Bool}
    {s : Option (Fin m)} {j : Fin m} {src : Source m q} {α : Space j.castSucc.val}
    (trim : TrimmedAt (SheetService.memberClean clean s) j src α)
    (negative : ∃ a ∈ (packetAtlas (contextSymbols S) (SheetService.memberAtlas C s) src).tree.children sign j α, a < 0) :
    (src = .main ∧ s = none ∧ clean = true) ∨ ∃ r, src = .equation r := by
  obtain ⟨rfl, ⟨rfl, positive⟩ | ⟨r, rfl⟩ | ⟨l, im, rfl⟩⟩ := trim
  · cases s with
    | none => exact Or.inl ⟨rfl, rfl, positive⟩
    | some l =>
      obtain ⟨a, child, neg⟩ := negative
      exact (not_lt_of_ge (C.background_nonnegative_children l sign j a child) neg).elim
  · exact Or.inr ⟨r, rfl⟩
  · obtain ⟨a, child, neg⟩ := negative
    have nonnegative := Hilbert16.RetestCompatibility.DerivativePassive.retainedSymbols_children_nonneg
      S.context S.contextData j (unknownDerivativeSlot n k l im) sign child
    exact (not_lt_of_ge nonnegative neg).elim

/-- The union of the old replies pays precisely the trimmed steps whose
starting zero prefix has a negative child. -/
theorem WindowSheetService.exists_trimmed_steps_of_cleaned (Y : WindowSheetService G V mark branch J ρ W A N)
    {C : PacketCore Tag F (n + q) (Fin.append b u)} {clean : Bool}
    (old : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (e : Fin v) (eq : Fin q → Fin v)
    (symbols : Fin m → Fin q → Bool → List (TransitionRequest m)) (d : ℕ)
    (main : clean = true → Y.CleanedWindowSteps C.toPacketAtlas (old e).transitions d)
    (equations : ∀ r, Y.CleanedWindowSteps (P.equation r).toPacketAtlas (old (eq r)).transitions d) :
    ∃ (H : RateThreshold m) (K : ℝ), CommonFar Y.serving.actual H ∧
      ∀ s sign (j : Fin m) (src : Source m q) (ν : FlagExponent m) (β : ℝ),
        TrimmedAt (memberClean clean s) j src (prefixOf j.castSucc ν) →
        (∃ a ∈ (packetAtlas (contextSymbols S) (memberAtlas C s) src).tree.children sign j (prefixOf j.castSucc ν), a < 0) →
        OldStepAsked old e eq symbols s src ⟨sign, j, prefixOf j.castSucc ν, β⟩ →
        ∃ next : Y.Index → Bool → Fin m → Tag, (∀ i (h : j.val + 1 < m), next i sign j = Y.old i sign ⟨j.val + 1, h⟩) ∧
          StepsPaidAt Y.serving.actual Y.trials.point Y.trialOwner Y.old next (fun sign j => S.context.logarithm sign j j)
            (packetAtlas (contextSymbols S) (memberAtlas C s) src) true [⟨sign, j, prefixOf j.castSucc ν, β⟩] d H K := by
  classical
  let atlas : Option (Fin q) → PacketAtlas Tag F (n + q) (Fin.append b u)
    | none => C.toPacketAtlas
    | some r => (P.equation r).toPacketAtlas
  let demands : Option (Fin q) → List (TransitionRequest m)
    | none => (old e).transitions
    | some r => (old (eq r)).transitions
  let enabled (p : Option (Fin q)) : Prop := p = none → clean = true
  have pay (p : Option (Fin q)) : ∃ (H : RateThreshold m) (K : ℝ), CommonFar Y.serving.actual H ∧
      (enabled p → ∀ Z : List (TransitionRequest m), (∀ t ∈ Z, t ∈ demands p ∧ t.prefixValues = 0) →
        ∃ next : Y.Index → Bool → Fin m → Tag,
          (∀ i sign j (h : j.val + 1 < m), next i sign j = Y.old i sign ⟨j.val + 1, h⟩) ∧
          StepsPaidAt Y.serving.actual Y.trials.point Y.trialOwner Y.old next (fun sign j => S.context.logarithm sign j j)
            (atlas p) true Z d H K) := by
    by_cases active : enabled p
    · have h : Y.CleanedWindowSteps (atlas p) (demands p) d := by
        cases p with
        | none => exact main (active rfl)
        | some r => exact equations r
      obtain ⟨H, K, common, read⟩ := h
      exact ⟨H, K, common, fun _ => read⟩
    · exact ⟨⟨[]⟩, 0, CommonFar.nil, fun h => (active h).elim⟩
  choose Hs Ks common read using pay
  obtain ⟨H, readyH, ready⟩ := exists_common_threshold_of_finite Y.serving.actual Hs common
  let K : ℝ := ∑ p, |Ks p|
  have bound (p : Option (Fin q)) : Ks p ≤ K :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun p => |Ks p|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p))
  refine ⟨H, K, readyH, fun s sign j src ν β trim negative asked => ?_⟩
  let τ : TransitionRequest m := ⟨sign, j, prefixOf j.castSucc ν, β⟩
  have one (p : Option (Fin q)) (active : enabled p) (asked : τ ∈ demands p) :
      ∃ next : Y.Index → Bool → Fin m → Tag, (∀ i (h : j.val + 1 < m), next i sign j = Y.old i sign ⟨j.val + 1, h⟩) ∧
        StepsPaidAt Y.serving.actual Y.trials.point Y.trialOwner Y.old next (fun sign j => S.context.logarithm sign j j)
          (atlas p) true [τ] d H K := by
    obtain ⟨next, lift, steps⟩ := read p active [τ] (fun t ht => by
      obtain rfl := List.mem_singleton.mp ht
      exact ⟨asked, trim.1⟩)
    exact ⟨next, fun i h => lift i sign j h, steps.mono (fun _ ht => ht) le_rfl (fun _ _ h => ready h p) (bound p)⟩
  rcases trimmed_negative_source trim negative with ⟨rfl, rfl, positive⟩ | ⟨r, rfl⟩
  · exact one none (fun _ => positive) asked
  · exact one (some r) (fun h => nomatch h) (by cases s <;> exact asked)

#print axioms WindowSheetService.CleanedWindowSteps.rootAtlas
#print axioms WindowSheetService.exists_trimmed_steps_of_cleaned

end Hilbert16.CleanRoom.Series
