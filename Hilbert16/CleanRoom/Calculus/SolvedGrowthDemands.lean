import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.SolvedMemberTails
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
import Hilbert16.CleanRoom.Calculus.SymbolCeilingRequests
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-! # The old demands of a smaller solved request

The items of a smaller request use parts and demands already kept for the
larger request. The growth estimate can use the smaller request's own
old demand, with just the derivative order needed there.
Source: `03-separation.tex:91–112`; `04-calculus.tex:95–109,288–304`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {m n k v n₀ : ℕ} {b : Space n} {b₀ : Space n₀}
  {Q W : PacketRequest m n k b}

private theorem map_mem_of_subset {α β : Type*} {l l' : List α} (subset : l ⊆ l')
    (f : α → β) : l.map f ⊆ l'.map f := by
  intro y h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨x, subset hx, rfl⟩

private theorem flatMap_mem_of_subset {α β : Type*} {l l' : List α} (subset : l ⊆ l')
    (f : α → List β) : l.flatMap f ⊆ l'.flatMap f := by
  intro y h
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨x, subset hx, hy⟩

private theorem append_mem_of_subset {α : Type*} {l₁ l₂ l₁' l₂' : List α}
    (h₁ : l₁ ⊆ l₁') (h₂ : l₂ ⊆ l₂') : l₁ ++ l₂ ⊆ l₁' ++ l₂' := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact List.mem_append_left _ (h₁ hx)
  · exact List.mem_append_right _ (h₂ hx)

/-- Every part read for the smaller request is among the parts of the larger one. -/
theorem partsOf_subset {q : ℕ} (O : OldItemsOf m q) (paid : DemandsIn Q W) : partsOf O Q ⊆ partsOf O W := by
  classical
  have labels : Q.labels.toList ⊆ W.labels.toList := fun _ h => Finset.mem_toList.mpr (paid.labels (Finset.mem_toList.mp h))
  have trans : Q.transitions ⊆ W.transitions := fun _ h => paid.transitions _ h
  have uses : Q.domainUses ⊆ W.domainUses := fun _ h => paid.uses _ h
  intro part h
  rw [partsOf, List.mem_cons] at h ⊢
  exact h.imp_right (fun hs => (append_mem_of_subset
    (append_mem_of_subset (map_mem_of_subset trans _) (map_mem_of_subset labels _)) (map_mem_of_subset uses _)) hs)

/-- The kept requests are monotone in the items and in the required word length. -/
theorem MemberKept.request_demandsIn (K : MemberKept m v) (paid : DemandsIn Q W) (x : Fin v)
    {d d' : ℕ} (order : d ≤ d') (room room' : OrdinaryRoom n₀ b₀) :
    DemandsIn (K.request Q d room x) (K.request W d' room' x) := by
  classical
  have labels : Q.labels.toList ⊆ W.labels.toList := fun _ h => Finset.mem_toList.mpr (paid.labels (Finset.mem_toList.mp h))
  have trans : Q.transitions ⊆ W.transitions := fun _ h => paid.transitions _ h
  have uses : Q.domainUses ⊆ W.domainUses := fun _ h => paid.uses _ h
  have transSet : Q.transitions.toFinset ⊆ W.transitions.toFinset := fun _ h =>
    List.mem_toFinset.mpr (trans (List.mem_toFinset.mp h))
  have useSet : Q.domainUses.toFinset ⊆ W.domainUses.toFinset := fun _ h =>
    List.mem_toFinset.mpr (uses (List.mem_toFinset.mp h))
  have items {α : Type} (base : List α) (transition : TransitionRequest m → List α)
      (label : Bool × PacketLabel m → List α) (use : PacketDomainUse m → List α) :
      base ++ Q.transitions.flatMap transition ++ Q.labels.toList.flatMap label ++ Q.domainUses.flatMap use ⊆
        base ++ W.transitions.flatMap transition ++ W.labels.toList.flatMap label ++ W.domainUses.flatMap use :=
    append_mem_of_subset (append_mem_of_subset (append_mem_of_subset (by intro y hy; exact hy) (flatMap_mem_of_subset trans _))
      (flatMap_mem_of_subset labels _)) (flatMap_mem_of_subset uses _)
  refine ⟨?_, ?_, ?_, ?_, Finset.Subset.rfl, ?_⟩
  · exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union Finset.Subset.rfl
      (Finset.biUnion_subset_biUnion_of_subset_left _ transSet)) (Finset.biUnion_subset_biUnion_of_subset_left _ paid.labels))
      (Finset.biUnion_subset_biUnion_of_subset_left _ useSet)
  · intro w hw
    exact Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr
      ((Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mp hw).trans order)
  · intro y hy
    exact items (K.base x).uses (fun t => (K.transition x t).uses)
      (fun z => (K.label x z).uses) (fun w => (K.use x w).uses) hy
  · intro t ht
    exact items (K.base x).transitions (fun t => (K.transition x t).transitions)
      (fun z => (K.label x z).transitions) (fun w => (K.use x w).transitions) ht
  · intro U hU
    exact map_mem_of_subset (items (K.base x).radii (fun t => (K.transition x t).radii)
      (fun z => (K.label x z).radii) (fun w => (K.use x w).radii)) (Metric.ball (fun j => (b₀ j : ℂ))) hU

/-- The kept preparation of a growth demand uses only the requested
items and the derivative words. Its ordinary room contributes no item to
the growth shape. -/
theorem MemberKept.request_sameGrowthShape (K : MemberKept m v) (shape : Q.SameGrowthShape W)
    (x : Fin v) (room room' : OrdinaryRoom n₀ b₀) :
    (K.request Q (Q.derivatives.sup List.length) room x).SameGrowthShape
      (K.request W (W.derivatives.sup List.length) room' x) := by
  obtain ⟨labels, uses, transitions, words⟩ := shape
  simp [PacketRequest.SameGrowthShape, MemberKept.request, labels, uses, transitions, words]

/-- At the controls of a working request the growth price of an old
demand is the price at its original controls. -/
theorem price_at_working_controls {L U : PacketRequest m n₀ k b₀} (g : PacketRequest m n₀ k b₀ → ℝ)
    (shape : ∀ A B, A.SameGrowthShape B → g A = g B) :
    g (U.withItems L) = g L :=
  shape _ _ ⟨rfl, rfl, rfl, rfl⟩

/-- Moving a symbol growth request to the controls of a working member
preserves both prices in the composite growth bound. -/
theorem symbol_price_at_working_controls {Tag : Type} {F : FlagSignature m k} {C : PacketCore Tag F n b}
    {j : Fin m} {slot : ComplexDerivativeSlot (n + k)} (s : OwningDerivativeSymbol C j slot)
    {Q W : PacketRequest m n k b} (tail : TailRequest j Q)
    (g : PacketRequest m n k b → ℝ) (shape : ∀ A B, A.SameGrowthShape B → g A = g B) :
    s.growth (withCeilingOf Q W) (g (s.demand (withCeilingOf Q W) (tailRequest_withCeilingOf W tail))) =
      s.growth Q (g (s.demand Q tail)) := by
  have same : (withCeilingOf Q W).SameGrowthShape Q := ⟨rfl, rfl, rfl, rfl⟩
  rw [s.growth_sameShape _ _ same, shape _ _ (s.demand_sameShape _ _ _ _ same)]

/-- Putting a finite old demand at the working controls makes it a refining
request whenever the working request contains those demands. -/
theorem refines_with_working_controls {L U : PacketRequest m n₀ k b₀} (paid : DemandsIn L U) :
    (U.withItems L).Refines U :=
  refines_iff.mpr ⟨controls_withItems.mpr (refines_iff.mp U.refines_refl).1,
    demands_withItems.mpr paid⟩

section Service

open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {q : ℕ} {F : FlagSignature m k} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {ι : Type} {c : PacketRequest m n k b} {A : ControlledPacketTests F b c ι} {N N' : ℕ}

/-- The same trials and sheets supply any smaller bound on the number of derivatives. -/
def SheetService.limitJets (X : SheetService G V mark branch J ρ O A N) (order : N' ≤ N) :
    SheetService G V mark branch J ρ O A N' where
  Index := X.Index
  member := X.member
  near := X.near
  order := X.order
  order_large := X.order_large
  trials := X.trials
  box := X.box
  serving := X.serving
  column := X.column
  far := X.far
  common := X.common
  size := X.size
  sheet i sign j z below height ready := by
    obtain ⟨sheet, jets, close, trial⟩ := X.sheet i sign j z below height ready
    exact ⟨sheet, fun w hw => jets w (hw.trans order), close, trial⟩
  segment := X.segment

/-- The same trials and sheets supply any smaller bound on the number of derivatives. -/
def WindowSheetService.limitJets (X : WindowSheetService G V mark branch J ρ O A N) (order : N' ≤ N) :
    WindowSheetService G V mark branch J ρ O A N' where
  Index := X.Index
  member := X.member
  near := X.near
  order := X.order
  order_large := X.order_large
  trials := X.trials
  box := X.box
  serving := X.serving
  column := X.column
  far := X.far
  common := X.common
  size := X.size
  sheet i sign j z below height ready := by
    obtain ⟨sheet, jets, close, trial⟩ := X.sheet i sign j z below height ready
    exact ⟨sheet, fun w hw => jets w (hw.trans order), close, trial⟩
  segment := X.segment

end Service

#print axioms partsOf_subset
#print axioms MemberKept.request_demandsIn
#print axioms MemberKept.request_sameGrowthShape
#print axioms price_at_working_controls
#print axioms symbol_price_at_working_controls
#print axioms refines_with_working_controls
#print axioms SheetService.limitJets
#print axioms WindowSheetService.limitJets

end Hilbert16.CleanRoom.Series
