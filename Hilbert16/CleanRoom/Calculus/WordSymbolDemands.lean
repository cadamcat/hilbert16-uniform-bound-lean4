import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.CleanRoom.Calculus.DerivativeKept
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsRead
import Hilbert16.CleanRoom.Calculus.SymbolCeilingRequests
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.RetainedTailHeld
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The symbol demands of the words, fixed by the words

The jets of the owning symbols of the packets of the words are read on the response of the packet. The symbol of band `l` at a
slot of the packet of a word `w` is evaluated along `w`: the packet of `slot :: w` is the kept derivative of the packet of `w`,
whose evaluation on a test needs the test to contain its preparation of the request. So the symbol is evaluated on a test of
the packet once the test contains the symbol demand prepared along the word.

The family `E` of requests fixed by the words: for every word shorter than a bound, slot and band, the demand of the symbol at
one tail request (the labels read at or beyond the band, all jets up to a length, nothing else, the unit ball as room), prepared
along the word (`wordSymbolDemand`). Since the symbols and the preparations read only the part of a request before the ceiling
(side weight, angles and backstep), the same demand at the tail request with the ceiling of a request `W`, prepared along the
word, refines `W` as soon as `W` contains the items of the member of `E` (labels, words, uses, transitions), has its orders,
and has its rooms inside (`wordSymbolDemand_refines`). The orders and the rooms of the finitely many members of `E` are bounded
by one order and one open neighbourhood of the germ (`exists_wordSymbolDemands_thresholds`), so only the items are a condition
on the working request.
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–77,95–127,245–313,356–402,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A request which agrees before the ceiling with one whose items `W` contains, whose orders `W` has and whose rooms contain
those of `W`, refines `W` when its side weight, angles and backstep are within those of `W`. -/
theorem refines_of_sameBeforeCeiling {X Y W : PacketRequest m n k b} (same : X.SameBeforeCeiling Y)
    (inW : DemandsIn X W) (joins : X.retainedJoins ⊆ W.retainedJoins) (jet : X.jetOrder ≤ W.jetOrder)
    (taylor : X.taylorOrder ≤ W.taylorOrder) (smaller : W.ordinary.smaller ⊆ X.ordinary.smaller)
    (larger : W.ordinary.larger ⊆ X.ordinary.larger) (side : Y.minimumSideWeight ≤ W.minimumSideWeight)
    (angles : ∀ j, W.maximumJoinEpsilon j ≤ Y.maximumJoinEpsilon j) (back : Y.backstep ≤ W.backstep) :
    Y.Refines W := by
  refine ⟨?_, ?_, ?_, ?_, side, angles, ?_, ?_, ?_, ?_, back, ?_, ?_, ?_⟩
  · rw [same.labels]; exact inW.labels
  · rw [same.retainedJoins]; exact joins
  · rw [same.derivatives]; exact inW.words
  · intro u hu; rw [same.domainUses] at hu; exact inW.uses u hu
  · intro t ht; rw [same.transitions] at ht; exact inW.transitions t ht
  · rw [same.normalizations]; exact inW.normalizations
  · rw [same.jetOrder]; exact jet
  · rw [same.taylorOrder]; exact taylor
  · rw [same.ordinary]; exact smaller
  · rw [same.ordinary]; exact larger
  · intro U hU; rw [same.ordinaryDomainRequirements] at hU; exact inW.named U hU

/-- The tail request of the symbols of band `l`: the labels of a finite set at or beyond the band, all words up to a length,
no other items, and the room of the unit ball. -/
def symbolTailRequest (l : Fin m) (Λ : Finset (Bool × PacketLabel m)) (d : ℕ) : PacketRequest m n k b :=
  { (PacketRequest.empty (concentricRoom b one_pos) : PacketRequest m n k b) with
    labels := Λ.filter fun x => l.val ≤ x.2.1.val
    derivatives := Hilbert16.PacketCalculus.jetWords (n + k) d
    derivatives_sublist := fun _ hw _ hv =>
      Hilbert16.PacketCalculus.mem_jetWords.mpr ((hv.length_le).trans (Hilbert16.PacketCalculus.mem_jetWords.mp hw)) }

theorem symbolTailRequest_tail (l : Fin m) (Λ : Finset (Bool × PacketLabel m)) (d : ℕ) :
    TailRequest l (symbolTailRequest (n := n) (k := k) (b := b) l Λ d) :=
  ⟨fun _ _ h => (Finset.mem_filter.mp h).2, fun _ h => (List.not_mem_nil h).elim⟩

theorem symbolTailRequest_joins (l : Fin m) (Λ : Finset (Bool × PacketLabel m)) (d : ℕ) :
    (symbolTailRequest (n := n) (k := k) (b := b) l Λ d).retainedJoins = ∅ :=
  rfl

/-- The labels of the tail request at or beyond its band are the labels of the set. -/
theorem mem_symbolTailRequest_labels {l : Fin m} {Λ : Finset (Bool × PacketLabel m)} {d : ℕ} {x : Bool × PacketLabel m}
    (hx : x ∈ Λ) (hl : l.val ≤ x.2.1.val) : x ∈ (symbolTailRequest (n := n) (k := k) (b := b) l Λ d).labels :=
  Finset.mem_filter.mpr ⟨hx, hl⟩

/-- The jets up to the length are words of the tail request. -/
theorem mem_symbolTailRequest_words {l : Fin m} {Λ : Finset (Bool × PacketLabel m)} {d : ℕ}
    {u : List (ComplexDerivativeSlot (n + k))} (hu : u.length ≤ d) :
    u ∈ (symbolTailRequest (b := b) l Λ d).derivatives :=
  Hilbert16.PacketCalculus.mem_jetWords.mpr hu

variable (hm : 0 < m)

/-- The preparations of the kept derivatives along a word: from a request of the packet of the word, the request of the packet
at which the packet is asked. -/
def wordPrepared (C : PacketCore Tag F n b) (D : PacketData C) :
    List (ComplexDerivativeSlot (n + k)) → PacketRequest m n k b → PacketRequest m n k b
  | [], r => r
  | slot :: w, r => wordPrepared C D w ((wordKept hm C D w slot).evaluationMap.prepare r)

/-- The preparations along a word read only the part of a request before the ceiling. -/
theorem wordPrepared_sameBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C) :
    ∀ (w : List (ComplexDerivativeSlot (n + k))) (r r' : PacketRequest m n k b), r.SameBeforeCeiling r' →
      (wordPrepared hm C D w r).SameBeforeCeiling (wordPrepared hm C D w r')
  | [], _, _, h => h
  | slot :: w, r, r', h =>
    wordPrepared_sameBeforeCeiling C D w _ _
      ((exists_derivativeConstruction_items (retainedWordPacket hm C D w).1 (retainedWordPacket hm C D w).2 hm
        (RetestCompatibility.DerivativePassive.retainedSymbols (retainedWordPacket hm C D w).1
          (retainedWordPacket hm C D w).2) slot
        (retainedSymbolSources (retainedWordPacket hm C D w).1 (retainedWordPacket hm C D w).2 slot)
        (IndependentDerivatives.retainedSymbols_derivativeTailHeld (retainedWordPacket hm C D w).1
          (retainedWordPacket hm C D w).2 slot)
        (fun q => retainedSymbols_itemsRead _ _ q slot) (fun q => retainedSymbols_ceilingRead _ _ q slot)).2 r r' h)

/-- The preparations along a word keep the side weight, the angles, the backstep and the retained joins. -/
theorem wordPrepared_controls (C : PacketCore Tag F n b) (D : PacketData C) :
    ∀ (w : List (ComplexDerivativeSlot (n + k))) (r : PacketRequest m n k b),
      (wordPrepared hm C D w r).minimumSideWeight = r.minimumSideWeight ∧
      (wordPrepared hm C D w r).maximumJoinEpsilon = r.maximumJoinEpsilon ∧
      (wordPrepared hm C D w r).backstep = r.backstep ∧
      (wordPrepared hm C D w r).retainedJoins = r.retainedJoins
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | slot :: w, r => by
    obtain ⟨side, angles, back, joins⟩ := wordPrepared_controls C D w ((wordKept hm C D w slot).evaluationMap.prepare r)
    have loose := (wordKept hm C D w slot).evaluationMap.controlsLoose r
    exact ⟨side.trans loose.minimumSideWeight, angles.trans loose.maximumJoinEpsilon, back.trans loose.backstep,
      joins.trans loose.retainedJoins⟩

/-- The owning symbol of band `l` at a slot of the packet of a word. -/
abbrev wordSymbol (C : PacketCore Tag F n b) (D : PacketData C) (w : List (ComplexDerivativeSlot (n + k)))
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin m) :=
  RetestCompatibility.DerivativePassive.retainedSymbols (retainedWordPacket hm C D w).1 (retainedWordPacket hm C D w).2 l
    slot

/-- A member of the family `E` fixed by the words: the demand of the symbol of band `l` at a slot of the packet of `w`, at the
tail request of the labels `Λ` and the jets up to `d`, prepared along `w`. -/
def wordSymbolDemand (C : PacketCore Tag F n b) (D : PacketData C) (Λ : Finset (Bool × PacketLabel m)) (d : ℕ)
    (w : List (ComplexDerivativeSlot (n + k))) (slot : ComplexDerivativeSlot (n + k)) (l : Fin m) :
    PacketRequest m n k b :=
  wordPrepared hm C D w ((wordSymbol hm C D w slot l).demand (symbolTailRequest l Λ d) (symbolTailRequest_tail l Λ d))

/-- The same demand at the tail request with the ceiling of `W`, prepared along the word: the request at which the symbol is
evaluated on a test of `W`. -/
def wordSymbolDemandAt (C : PacketCore Tag F n b) (D : PacketData C) (Λ : Finset (Bool × PacketLabel m)) (d : ℕ)
    (w : List (ComplexDerivativeSlot (n + k))) (slot : ComplexDerivativeSlot (n + k)) (l : Fin m)
    (W : PacketRequest m n k b) : PacketRequest m n k b :=
  wordPrepared hm C D w ((wordSymbol hm C D w slot l).demand (withCeilingOf (symbolTailRequest l Λ d) W)
    (tailRequest_withCeilingOf W (symbolTailRequest_tail l Λ d)))

theorem wordSymbolDemand_joins (C : PacketCore Tag F n b) (D : PacketData C) (Λ : Finset (Bool × PacketLabel m)) (d : ℕ)
    (w : List (ComplexDerivativeSlot (n + k))) (slot : ComplexDerivativeSlot (n + k)) (l : Fin m) :
    (wordSymbolDemand hm C D Λ d w slot l).retainedJoins = ∅ :=
  (wordPrepared_controls hm C D w _).2.2.2.trans
    (((wordSymbol hm C D w slot l).demand_loose _ (symbolTailRequest_tail l Λ d)).retainedJoins.trans
      (symbolTailRequest_joins l Λ d))

/-- The symbol demand prepared along the word, at the ceiling of `W`, refines `W` when `W` contains the items of the member of
`E`, has its orders and has its rooms inside.
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–77,95–127,245–313,356–402`. -/
theorem wordSymbolDemand_refines (C : PacketCore Tag F n b) (D : PacketData C) (Λ : Finset (Bool × PacketLabel m)) (d : ℕ)
    (w : List (ComplexDerivativeSlot (n + k))) (slot : ComplexDerivativeSlot (n + k)) (l : Fin m)
    {W : PacketRequest m n k b} (inW : DemandsIn (wordSymbolDemand hm C D Λ d w slot l) W)
    (jet : (wordSymbolDemand hm C D Λ d w slot l).jetOrder ≤ W.jetOrder)
    (taylor : (wordSymbolDemand hm C D Λ d w slot l).taylorOrder ≤ W.taylorOrder)
    (smaller : W.ordinary.smaller ⊆ (wordSymbolDemand hm C D Λ d w slot l).ordinary.smaller)
    (larger : W.ordinary.larger ⊆ (wordSymbolDemand hm C D Λ d w slot l).ordinary.larger) :
    (wordSymbolDemandAt hm C D Λ d w slot l W).Refines W := by
  have same0 := retainedSymbols_ceilingRead (retainedWordPacket hm C D w).1 (retainedWordPacket hm C D w).2 l slot
    (symbolTailRequest l Λ d) (withCeilingOf (symbolTailRequest l Λ d) W) (symbolTailRequest_tail l Λ d)
    (tailRequest_withCeilingOf W (symbolTailRequest_tail l Λ d)) (sameBeforeCeiling_withCeilingOf _ W)
  have same := wordPrepared_sameBeforeCeiling hm C D w _ _ same0
  obtain ⟨side, angles, back, -⟩ := wordPrepared_controls hm C D w ((wordSymbol hm C D w slot l).demand
    (withCeilingOf (symbolTailRequest l Λ d) W) (tailRequest_withCeilingOf W (symbolTailRequest_tail l Λ d)))
  have loose := (wordSymbol hm C D w slot l).demand_loose (withCeilingOf (symbolTailRequest l Λ d) W)
    (tailRequest_withCeilingOf W (symbolTailRequest_tail l Λ d))
  refine refines_of_sameBeforeCeiling same inW ?_ jet taylor smaller larger ?_ ?_ ?_
  · intro x hx
    have hx' : x ∈ (wordSymbolDemand hm C D Λ d w slot l).retainedJoins := hx
    rw [wordSymbolDemand_joins hm C D Λ d w slot l] at hx'
    exact absurd hx' (Finset.notMem_empty x)
  · show (wordSymbolDemandAt hm C D Λ d w slot l W).minimumSideWeight ≤ W.minimumSideWeight
    unfold wordSymbolDemandAt
    rw [side, loose.minimumSideWeight]
    exact le_rfl
  · intro j
    show W.maximumJoinEpsilon j ≤ (wordSymbolDemandAt hm C D Λ d w slot l W).maximumJoinEpsilon j
    unfold wordSymbolDemandAt
    rw [angles, loose.maximumJoinEpsilon]
    exact le_rfl
  · show (wordSymbolDemandAt hm C D Λ d w slot l W).backstep ≤ W.backstep
    unfold wordSymbolDemandAt
    rw [back, loose.backstep]
    exact le_rfl

/-- The orders and the rooms of the members of `E` for the words shorter than `L`: one order and one open neighbourhood of the
germ inside all their smaller rooms. -/
theorem exists_wordSymbolDemands_thresholds (C : PacketCore Tag F n b) (D : PacketData C)
    (Λ : List (ComplexDerivativeSlot (n + k)) → ComplexDerivativeSlot (n + k) → Fin m → Finset (Bool × PacketLabel m))
    (d L : ℕ) :
    ∃ (J : ℕ) (U : Set (ComplexSpace n)), IsOpen U ∧ (fun j => (b j : ℂ)) ∈ U ∧
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length < L → ∀ (slot : ComplexDerivativeSlot (n + k)) (l : Fin m),
        (wordSymbolDemand hm C D (Λ w slot l) d w slot l).jetOrder ≤ J ∧
        (wordSymbolDemand hm C D (Λ w slot l) d w slot l).taylorOrder ≤ J ∧
        U ⊆ (wordSymbolDemand hm C D (Λ w slot l) d w slot l).ordinary.smaller := by
  classical
  set I : Set (List (ComplexDerivativeSlot (n + k)) × ComplexDerivativeSlot (n + k) × Fin m) :=
    {x | x.1.length < L} with hI
  have wordsFin : {w : List (ComplexDerivativeSlot (n + k)) | w.length < L}.Finite :=
    (List.finite_length_le (ComplexDerivativeSlot (n + k)) L).subset fun w hw => Nat.le_of_lt hw
  have IFin : I.Finite := by
    have h := wordsFin.prod (Set.finite_univ (α := ComplexDerivativeSlot (n + k) × Fin m))
    exact h.subset fun x hx => ⟨hx, Set.mem_univ _⟩
  let E : List (ComplexDerivativeSlot (n + k)) × ComplexDerivativeSlot (n + k) × Fin m → PacketRequest m n k b :=
    fun x => wordSymbolDemand hm C D (Λ x.1 x.2.1 x.2.2) d x.1 x.2.1 x.2.2
  obtain ⟨J, hJ⟩ := (IFin.image fun x => max (E x).jetOrder (E x).taylorOrder).bddAbove
  refine ⟨J, ⋂ x ∈ I, (E x).ordinary.smaller, IFin.isOpen_biInter fun x _ => (E x).ordinary.smaller_open,
    Set.mem_iInter₂.mpr fun x _ => (E x).ordinary.contains_germ, fun w hw slot l => ?_⟩
  have hx : (w, slot, l) ∈ I := hw
  have hle := hJ ⟨(w, slot, l), hx, rfl⟩
  exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle,
    fun y hy => Set.mem_iInter₂.mp hy _ hx⟩

/-- With the order and the neighbourhood of the members of `E`, a request with at least that order, its larger room inside the
neighbourhood and the items of a member contains the evaluation of the symbol along the word: the symbol demand prepared along
the word at its ceiling refines it. -/
theorem wordSymbolDemand_refines_of_thresholds (C : PacketCore Tag F n b) (D : PacketData C)
    (Λ : Finset (Bool × PacketLabel m)) (d J : ℕ) (U : Set (ComplexSpace n))
    (w : List (ComplexDerivativeSlot (n + k))) (slot : ComplexDerivativeSlot (n + k)) (l : Fin m)
    (hJ : (wordSymbolDemand hm C D Λ d w slot l).jetOrder ≤ J ∧ (wordSymbolDemand hm C D Λ d w slot l).taylorOrder ≤ J ∧
      U ⊆ (wordSymbolDemand hm C D Λ d w slot l).ordinary.smaller)
    {W : PacketRequest m n k b} (inW : DemandsIn (wordSymbolDemand hm C D Λ d w slot l) W) (jet : J ≤ W.jetOrder)
    (taylor : J ≤ W.taylorOrder) (room : W.ordinary.larger ⊆ U) :
    (wordSymbolDemandAt hm C D Λ d w slot l W).Refines W := by
  have inside : W.ordinary.larger ⊆ (wordSymbolDemand hm C D Λ d w slot l).ordinary.smaller := room.trans hJ.2.2
  exact wordSymbolDemand_refines hm C D Λ d w slot l inW (hJ.1.trans jet) (hJ.2.1.trans taylor)
    ((subset_closure.trans W.ordinary.closure_inside).trans inside)
    (inside.trans (subset_closure.trans (wordSymbolDemand hm C D Λ d w slot l).ordinary.closure_inside))

#print axioms refines_of_sameBeforeCeiling
#print axioms wordPrepared_sameBeforeCeiling
#print axioms wordSymbolDemand_refines
#print axioms exists_wordSymbolDemands_thresholds
#print axioms wordSymbolDemand_refines_of_thresholds

end Hilbert16.CleanRoom.JointGrowth
