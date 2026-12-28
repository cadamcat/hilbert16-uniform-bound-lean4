import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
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
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldEstimates
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedMemberAsks
import Hilbert16.CleanRoom.Calculus.SolvedMemberAssembly
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedMemberTails
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
import Hilbert16.CleanRoom.Calculus.SolvedSymbolRadius
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTailItems
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolItems
/-! # The tail requests of the parts of the old items of a solved member

For a part of the old items of a member and an owning symbol of the context, one tail request asks the labels which the raw symbol
items of the part read, the transitions of the symbol which the part asks, and all words up to a length. It has no other items, no
named domains and the room of the unit ball. The demand of the symbol there reads only the items of the request, so its items and
its room do not depend on the length, and it names no domain. The item set of a part collects the items of these demands over the
symbols, with one radius for each demand whose ball lies in its smaller room. Together they are the tail requests which a solved
member asks of the symbols, and the item sets keep their demands; a part without bands has no transitions, and a part at one band
has transitions at that band only.
Source: `03-separation.tex:91–112,132–147,1107–1115`; `04-calculus.tex:34–77,95–127,291–313,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.OwningSymbols
open Hilbert16.Retest (FlagExponent)

section Request

variable {m N k : ℕ} {c : Space N}

/-- A tail request with given labels and transitions, all words up to a length, no other items and the room of the unit ball. -/
def partTailRequest (labels : Finset (Bool × PacketLabel m)) (transitions : List (TransitionRequest m)) (d : ℕ) :
    PacketRequest m N k c :=
  { (PacketRequest.empty (concentricRoom c one_pos) : PacketRequest m N k c) with
    labels := labels
    transitions := transitions
    derivatives := Hilbert16.PacketCalculus.jetWords (N + k) d
    derivatives_sublist := fun _ hw _ hv =>
      Hilbert16.PacketCalculus.mem_jetWords.mpr ((hv.length_le).trans (Hilbert16.PacketCalculus.mem_jetWords.mp hw)) }

variable (labels : Finset (Bool × PacketLabel m)) (transitions : List (TransitionRequest m))

/-- The tail requests of one part at two lengths have the same items. -/
theorem partTailRequest_agree (d d' : ℕ) :
    (partTailRequest (c := c) (k := k) labels transitions d).AgreeOnItems (partTailRequest labels transitions d') :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem partTailRequest_growthExtension (d : ℕ) :
    (partTailRequest (c := c) (k := k) labels transitions d).GrowthExtension (partTailRequest labels transitions d) :=
  ⟨PacketRequest.refines_refl _, rfl, Subset.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem partTailRequest_tail {j : Fin m} (hl : ∀ x ∈ labels, j.val ≤ x.2.1.val)
    (ht : ∀ τ ∈ transitions, j ≤ τ.band ∧ ∀ l : Fin τ.band.val, l.val < j.val → τ.prefixValues l = 0) (d : ℕ) :
    TailRequest j (partTailRequest (c := c) (k := k) labels transitions d) :=
  ⟨fun sign α h => hl (sign, α) h, ht⟩

theorem partTailRequest_guarded (d : ℕ) : TailUsesGuarded (partTailRequest (c := c) (k := k) labels transitions d) :=
  fun _ h => (List.not_mem_nil h).elim

theorem partTailRequest_words {d : ℕ} {w : List (ComplexDerivativeSlot (N + k))} (hw : w.length ≤ d) :
    w ∈ (partTailRequest (c := c) (k := k) labels transitions d).derivatives :=
  Hilbert16.PacketCalculus.mem_jetWords.mpr hw

end Request

section Kept

variable {Tag : Type} {m N k : ℕ} {F : FlagSignature m k} {c : Space N}

/-- A radius whose ball about the germ lies in the smaller room of a request. -/
def smallerRadius (D : PacketRequest m N k c) : ℝ :=
  Classical.choose (Metric.isOpen_iff.mp D.ordinary.smaller_open _ D.ordinary.contains_germ)

theorem smallerRadius_spec (D : PacketRequest m N k c) :
    0 < smallerRadius D ∧ Metric.ball (fun j => (c j : ℂ)) (smallerRadius D) ⊆ D.ordinary.smaller :=
  Classical.choose_spec (Metric.isOpen_iff.mp D.ordinary.smaller_open _ D.ordinary.contains_germ)

open Classical in
/-- The item set of finitely many requests: their labels, uses and transitions, with a radius for each whose ball lies in its smaller
room. -/
def demandsItemSet {ι : Type} [Fintype ι] (D : ι → PacketRequest m N k c) : ItemSet m where
  labels := Finset.univ.biUnion fun x => (D x).labels
  uses := (Finset.univ : Finset ι).toList.flatMap fun x => (D x).domainUses
  transitions := (Finset.univ : Finset ι).toList.flatMap fun x => (D x).transitions
  radii := (Finset.univ : Finset ι).toList.map fun x => smallerRadius (D x)
  radii_pos := fun ρ h => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp h
    exact (smallerRadius_spec (D x)).1

/-- The demand of an owning symbol which reads only items and names only the domains of its requests, at a request with the items of
a fixed one, no normalizations and no named domains, is kept by an item set holding the items of the demand at the fixed request with
a radius whose ball lies in its smaller room. -/
theorem demandKept_of_reads {C : PacketCore Tag F N c} {j : Fin m} {slot : ComplexDerivativeSlot (N + k)}
    (s : OwningDerivativeSymbol C j slot) (items : s.ReadsItems) (named : s.KeepsNamed) {R R₀ : PacketRequest m N k c}
    (hR : TailRequest j R) (hR₀ : TailRequest j R₀) (agree : R₀.AgreeOnItems R) (norms : R.normalizations = ∅)
    (reqs : R.ordinaryDomainRequirements = []) {I : ItemSet m} (labels : (s.demand R₀ hR₀).labels ⊆ I.labels)
    (uses : ∀ y ∈ (s.demand R₀ hR₀).domainUses, y ∈ I.uses) (transitions : ∀ t ∈ (s.demand R₀ hR₀).transitions, t ∈ I.transitions)
    (room : ∃ ρ ∈ I.radii, Metric.ball (fun l => (c l : ℂ)) ρ ⊆ (s.demand R₀ hR₀).ordinary.smaller) :
    DemandKept I (s.demand R hR) := by
  have a := items R₀ R hR₀ hR agree
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a.labels]; exact labels
  · intro y hy; rw [a.domainUses] at hy; exact uses y hy
  · intro t ht; rw [a.transitions] at ht; exact transitions t ht
  · rw [(s.demand_loose R hR).normalizations, norms]
  · refine List.eq_nil_iff_forall_not_mem.mpr fun U hU => ?_
    have h := named R hR U hU
    rw [reqs] at h
    exact List.not_mem_nil h
  · rw [a.ordinary]; exact room

/-- An index of a demand among finitely many is kept by their item set. -/
theorem demandsItemSet_kept {ι : Type} [Fintype ι] (D : ι → PacketRequest m N k c) (x : ι) :
    (D x).labels ⊆ (demandsItemSet D).labels ∧ (∀ y ∈ (D x).domainUses, y ∈ (demandsItemSet D).uses) ∧
      (∀ t ∈ (D x).transitions, t ∈ (demandsItemSet D).transitions) ∧
      ∃ ρ ∈ (demandsItemSet D).radii, Metric.ball (fun l => (c l : ℂ)) ρ ⊆ (D x).ordinary.smaller := by
  classical
  have hx : x ∈ (Finset.univ : Finset ι).toList := Finset.mem_toList.mpr (Finset.mem_univ x)
  refine ⟨fun y hy => Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, hy⟩, fun y hy => List.mem_flatMap.mpr ⟨x, hx, hy⟩,
    fun t ht => List.mem_flatMap.mpr ⟨x, hx, ht⟩, smallerRadius (D x), List.mem_map.mpr ⟨x, hx, rfl⟩, (smallerRadius_spec (D x)).2⟩

end Kept

section Bands

variable {m q : ℕ}

/-- The transitions of a symbol which one part asks lie at the bands of the part. -/
theorem band_of_mem_symbolTransitions {β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ} {T : Finset (OldItem m q)}
    {j : Fin m} {i : Fin q} {im : Bool} {bands : List (Bool × Fin m)} {τ : TransitionRequest m}
    (h : τ ∈ symbolTransitions β T j i im bands) : ∃ y ∈ bands, τ.sign = y.1 ∧ τ.band = y.2 := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨y, hy, e⟩ := band_of_mem_sourceTransitions h
    exact ⟨y, (List.mem_filter.mp hy).1, e⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact ⟨y, (List.mem_filter.mp hy).1, rfl, rfl⟩

theorem symbolTransitions_nil (β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ) (T : Finset (OldItem m q)) (j : Fin m)
    (i : Fin q) (im : Bool) : symbolTransitions β T j i im [] = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ h => by
    obtain ⟨y, hy, -⟩ := band_of_mem_symbolTransitions h
    exact List.not_mem_nil hy

end Bands

section Member

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool)
  (β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ)

/-- The labels of a symbol source lie after the band of the symbol. -/
theorem band_lt_of_mem_itemLabels {A : PacketAtlas Tag F (n + q) (Fin.append b u)} {cl : Bool} {T : Finset (OldItem m q)}
    {j : Fin m} {i : Fin q} {im : Bool} {x : Bool × PacketLabel m} (h : x ∈ itemLabels symbols A cl T (.symbol j i im)) :
    j.val < x.2.1.val := by
  classical
  obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.mp h
  split_ifs at hy
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hat : j.val < z.2.val := (Finset.mem_filter.mp hz).2.1
    exact hat
  · exact absurd hy (Finset.notMem_empty _)

/-- The labels which the raw items of a part read of a symbol at all atlases of a member. -/
def partSymbolLabels (T : Finset (OldItem m q)) (j : Fin m) (i : Fin q) (im : Bool) : Finset (Bool × PacketLabel m) :=
  Finset.univ.biUnion fun s : Option (Fin m) =>
    itemLabels symbols (SheetService.memberAtlas C s) (SheetService.memberClean clean s) T (.symbol j i im)

/-- The tail request of a symbol at a part. -/
abbrev symbolTailRequest (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)) (d : ℕ) (j : Fin m) (i : Fin q) (im : Bool) :
    PacketRequest m (n + q) k (Fin.append b u) :=
  partTailRequest (partSymbolLabels symbols C clean T j i im) (symbolTransitions β T j i im bands) d

theorem symbolTailRequest_tail (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)) (d : ℕ) (j : Fin m) (i : Fin q)
    (im : Bool) : TailRequest j (symbolTailRequest symbols C clean β T bands d j i im) :=
  partTailRequest_tail _ _ (fun x hx => by
      obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.mp hx
      exact (band_lt_of_mem_itemLabels symbols hs).le)
    (fun _ h => symbolTransitions_tail h) d

/-- The demand of a symbol at its tail request of a part at length zero. -/
def symbolTailDemand (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)) (x : Fin m × Fin q × Bool) :
    PacketRequest m (n + q) k (Fin.append b u) :=
  (symbols x.1 (unknownDerivativeSlot n k x.2.1 x.2.2)).demand (symbolTailRequest symbols C clean β T bands 0 x.1 x.2.1 x.2.2)
    (symbolTailRequest_tail symbols C clean β T bands 0 x.1 x.2.1 x.2.2)

/-- The item set of the symbols at a part: the items of their demands at its tail requests, with a radius for each. -/
def tailSymbolSet (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)) : ItemSet m :=
  demandsItemSet (symbolTailDemand symbols C clean β T bands)

variable {symbols}

/-- The symbols of a part without bands have no transitions. -/
theorem tailSymbolSet_free (T : Finset (OldItem m q)) : (tailSymbolSet symbols C clean β T []).transitions = [] := by
  classical
  refine List.eq_nil_iff_forall_not_mem.mpr fun t ht => ?_
  obtain ⟨x, -, ht⟩ := List.mem_flatMap.mp ht
  have o := (symbols x.1 (unknownDerivativeSlot n k x.2.1 x.2.2)).demand_transitions _ _
    (symbolTailRequest_tail symbols C clean β T [] 0 x.1 x.2.1 x.2.2) (symbolTailRequest_tail symbols C clean β T [] 0 x.1 x.2.1 x.2.2)
    t ht
  obtain ⟨τ, hτ, -⟩ := o
  change τ ∈ symbolTransitions β T x.1 x.2.1 x.2.2 [] at hτ
  rw [symbolTransitions_nil] at hτ
  exact List.not_mem_nil hτ

/-- The symbols of a part at one band have transitions at that band only. -/
theorem tailSymbolSet_band (T : Finset (OldItem m q)) (t : TransitionRequest m) :
    ∀ t' ∈ (tailSymbolSet symbols C clean β T [(t.sign, t.band)]).transitions, t'.band = t.band := by
  classical
  intro t' ht'
  obtain ⟨x, -, ht'⟩ := List.mem_flatMap.mp ht'
  obtain ⟨τ, hτ, e, -⟩ := (symbols x.1 (unknownDerivativeSlot n k x.2.1 x.2.2)).demand_transitions _ _
    (symbolTailRequest_tail symbols C clean β T [(t.sign, t.band)] 0 x.1 x.2.1 x.2.2)
    (symbolTailRequest_tail symbols C clean β T [(t.sign, t.band)] 0 x.1 x.2.1 x.2.2) t' ht'
  obtain ⟨y, hy, -, hb⟩ := band_of_mem_symbolTransitions hτ
  obtain rfl := List.mem_singleton.mp hy
  exact e.symm.trans hb

/-- The tail requests of the symbols at the parts of the old items of a member, with the item sets of the parts keeping their demands:
each asks the labels which the raw symbol items of the part read and the transitions of the symbol which the part asks, all words up
to the length, no uses and no retained joins.
Source: `03-separation.tex:91–112,132–147,1107–1115`; `04-calculus.tex:34–77,95–127,291–313,356–402`. -/
theorem symbolTails_paid (items : ∀ j slot, (symbols j slot).ReadsItems) (named : ∀ j slot, (symbols j slot).KeepsNamed)
    (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)) (d : ℕ) (j : Fin m) (i : Fin q) (im : Bool) :
    ∃ (R₀ Q₀ : PacketRequest m (n + q) k (Fin.append b u)) (hR : TailRequest j R₀) (hQ : TailRequest j Q₀),
      Q₀.GrowthExtension R₀ ∧ TailUsesGuarded R₀ ∧ R₀.retainedJoins = ∅ ∧
      (∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Q₀.derivatives) ∧
      (∀ s, itemLabels symbols (SheetService.memberAtlas C s) (SheetService.memberClean clean s) T (.symbol j i im) ⊆ Q₀.labels) ∧
      (∀ τ ∈ symbolTransitions β T j i im bands, τ ∈ R₀.transitions) ∧
      DemandKept (tailSymbolSet symbols C clean β T bands) ((symbols j (unknownDerivativeSlot n k i im)).demand R₀ hR) ∧
      DemandKept (tailSymbolSet symbols C clean β T bands) ((symbols j (unknownDerivativeSlot n k i im)).demand Q₀ hQ) := by
  have hR := symbolTailRequest_tail symbols C clean β T bands d j i im
  have kept : DemandKept (tailSymbolSet symbols C clean β T bands)
      ((symbols j (unknownDerivativeSlot n k i im)).demand (symbolTailRequest symbols C clean β T bands d j i im) hR) := by
    obtain ⟨hl, hu, ht, hr⟩ := demandsItemSet_kept (symbolTailDemand symbols C clean β T bands) (j, i, im)
    exact demandKept_of_reads _ (items _ _) (named _ _) hR (symbolTailRequest_tail symbols C clean β T bands 0 j i im)
      (partTailRequest_agree _ _ 0 d) rfl rfl hl hu ht hr
  refine ⟨_, _, hR, hR, partTailRequest_growthExtension _ _ d, partTailRequest_guarded _ _ d, rfl,
    fun w hw => partTailRequest_words _ _ hw, fun s x hx => Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hx⟩, fun τ hτ => hτ,
    kept, kept⟩

#print axioms symbolTails_paid
#print axioms tailSymbolSet_free
#print axioms tailSymbolSet_band

end Member

section Paid

open SheetService (memberAtlas memberClean)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {old : Fin v → FrameAtom Ko} {C' : PacketCore G.Lift F n b} {X : SolvedMembers G old C'} {e : Fin v}

namespace MemberSetting

variable (M : MemberSetting X e) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q)

/-- The item sets of the symbols at the parts of the old items of a solved member: the items of the demands of the symbols at the
tail requests of the parts, with a radius in each smaller room, and the radius of the symbol rooms. -/
abbrev paidSymbolSet : Finset (OldItem m q) → List (Bool × Fin m) → ItemSet m :=
  withSymbolRadius (contextSymbols S) (old e).core (nodeBudgets (M.β J))
    (tailSymbolSet (contextSymbols S) (old e).core (X.clean e) (nodeBudgets (M.β J)))

theorem paidSymbolSet_free (T : Finset (OldItem m q)) : (M.paidSymbolSet J T []).transitions = [] :=
  tailSymbolSet_free (old e).core (X.clean e) (nodeBudgets (M.β J)) T

theorem paidSymbolSet_band (T : Finset (OldItem m q)) (t : TransitionRequest m) :
    ∀ t' ∈ (M.paidSymbolSet J T [(t.sign, t.band)]).transitions, t'.band = t.band :=
  tailSymbolSet_band (old e).core (X.clean e) (nodeBudgets (M.β J)) T t

/-- The tail requests of the owning symbols of the context for each part of the old items of a solved member, whose demands the paid
item sets keep: the premise `tails` of `memberPays` at these item sets.
Source: `03-separation.tex:91–112,132–147,1107–1115`; `04-calculus.tex:34–77,95–127,291–313,356–402`. -/
theorem paidTails : ∀ (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)) (d : ℕ) (j : Fin m) (i : Fin q) (im : Bool),
    ∃ (R₀ Q₀ : PacketRequest m (n + q) k (Fin.append b u)) (hR : TailRequest j R₀) (hQ : TailRequest j Q₀),
      Q₀.GrowthExtension R₀ ∧ TailUsesGuarded R₀ ∧ R₀.retainedJoins = ∅ ∧
      (∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Q₀.derivatives) ∧
      (∀ s, itemLabels (contextSymbols S) (memberAtlas (old e).core s) (memberClean (X.clean e) s) T (.symbol j i im) ⊆ Q₀.labels) ∧
      (∀ τ ∈ symbolTransitions (nodeBudgets (M.β J)) T j i im bands, τ ∈ R₀.transitions) ∧
      DemandKept (M.paidSymbolSet J T bands) ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand R₀ hR) ∧
      DemandKept (M.paidSymbolSet J T bands) ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand Q₀ hQ) := by
  intro T bands d j i im
  obtain ⟨R₀, Q₀, hR, hQ, ext, guarded, joins, words, labels, asks, keptR, keptQ⟩ :=
    symbolTails_paid (C := (old e).core) (clean := X.clean e) (β := nodeBudgets (M.β J))
      (fun j slot => Hilbert16.RetestCompatibility.DerivativePassive.retainedSymbols_readsItems S.context S.contextData j slot)
      (fun j slot => Hilbert16.RetestCompatibility.DerivativePassive.retainedSymbols_keepsNamed S.context S.contextData j slot)
      T bands d j i im
  exact ⟨R₀, Q₀, hR, hQ, ext, guarded, joins, words, labels, asks,
    DemandKept.withSymbolRadius (contextSymbols S) (old e).core (nodeBudgets (M.β J)) _ keptR,
    DemandKept.withSymbolRadius (contextSymbols S) (old e).core (nodeBudgets (M.β J)) _ keptQ⟩

#print axioms paidTails

end MemberSetting

end Paid

end Hilbert16.CleanRoom.Series
