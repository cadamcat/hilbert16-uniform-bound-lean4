import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveJointWiring
import Hilbert16.CleanRoom.Calculus.PositiveReadCases
import Hilbert16.CleanRoom.Calculus.PositiveReadFixed
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.SymbolCeilingRequests
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WordSymbolDemands
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The representatives of the packets of the words, fixed by the words

A family of the packet whose request contains the preparation along a word of a request `r` carries an evaluation of the
packet of the word on the same tests, with the same lifts, at a request refined by `r`; the coverage of the evaluations
passes along every letter, so the evaluation of the word covers the points which the evaluation of the packet covers
(`exists_wordEvaluation_cover`). An evaluation which covers a point of the band of a label it asks has a representative
of the raw of that label at the lift of the band containing the input of the point
(`nonempty_representativeAt_of_cover`).

The list `E` of requests fixed by the bound `L` of the words: for every word `w` shorter than `L` and every slot, the
request of the labels read at the packet of `w` (reachable in its tree and read at some bound `L' ≤ L`), prepared along
the word `slot :: w`. The orders and the rooms of its finitely many members are bounded by one order and one open
neighbourhood of the germ. On a configuration whose working request asks the demands of the members of `E`, has that
order and its larger room in the neighbourhood, the same request at the ceiling of the working request, prepared along
the word, refines it, and the representatives read by the decay are those of the evaluations of the words at the points
which the response covers (`retainedChain_repsFixedByWords`).
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–77,95–127,245–313,356–402,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Filter Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus
  Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- An evaluation which covers a point of the band of a label it asks has a representative of the raw of the label at
the lift of the band containing the input of the point. -/
theorem nonempty_representativeAt_of_cover {P : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation P T) {sign : Bool} {j : Fin m} {α : Space j.val} {z : ℂ}
    (hl : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ R.labels) (hz : z ∈ T.ownerRegion sign j .band)
    (cover : T.CoverAt E.domain E.backgroundRawDomain z) :
    Nonempty (RepresentativeAt (P.raw sign ⟨j.castSucc, α⟩) (E.lift sign j) (T.input z)) := by
  have hd : z ∈ E.domain sign ⟨j.castSucc, α⟩ := cover.1 sign _ (Or.inl ⟨j, α, rfl, hl, hz⟩)
  obtain ⟨V, r, -, hzV, htag, hrep⟩ := (E.raw sign ⟨j.castSucc, α⟩).locally_represented z hd
  exact ⟨⟨r, (hrep z ⟨hzV, hd⟩).1, htag.trans (E.raw_lift sign j α)⟩⟩

variable (hm : 0 < m)

/-- A family of the packet whose request contains the preparation along a word of a request `r` carries an evaluation of
the packet of the word on the same tests at a request refined by `r`, with the same lifts, which covers every point that
the evaluation of the packet covers. Source: `04-calculus.tex:95–127,245–313,356–402`. -/
theorem exists_wordEvaluation_cover (C : PacketCore Tag F n b) (D : PacketData C) {W : PacketRequest m n k b}
    {ι : Type} (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i)) :
    ∀ (w : List (ComplexDerivativeSlot (n + k))) (r : PacketRequest m n k b), (wordPrepared hm C D w r).Refines W →
      ∃ (O : PacketRequest m n k b) (_ : r.Refines O) (A' : ControlledPacketTests F b O ι)
        (E' : ∀ i, PacketEvaluation (retainedWordPacket hm C D w).1 (A'.test i)),
        (∀ i, SameTests (A'.test i) (A.test i)) ∧ (∀ i, (E' i).lift = (E i).lift) ∧
        ∀ i z, (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z →
          (A'.test i).CoverAt (E' i).domain (E' i).backgroundRawDomain z
  | [], r, hr => ⟨W, hr, A, E, fun _ => ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ _ h => h⟩
  | slot :: w, r, hr => by
    obtain ⟨O, hO, A', E', same, lifts, cov⟩ :=
      exists_wordEvaluation_cover C D A E w ((wordKept hm C D w slot).evaluationMap.prepare r) hr
    have hOv := PacketRequest.overlay_refines_right (((wordKept hm C D w slot).evaluationMap.refines r).trans hO)
    refine ⟨r.overlay O,
      PacketRequest.overlay_refines_left r.refines_refl (((wordKept hm C D w slot).evaluationMap.refines r).trans hO),
      A'.weaken hOv rfl, fun i => (wordKept hm C D w slot).evaluationMap.evaluateOverlay hO (E' i), fun i => ?_,
      fun i => ?_, fun i z hz => ?_⟩
    · exact SameTests.trans (show SameTests ((A'.weaken hOv rfl).test i) (A'.test i) from
        ⟨rfl, rfl, rfl, rfl, fun sign j => (A'.test i).weaken_room_of_backstep hOv rfl sign j⟩) (same i)
    · exact ((wordKept hm C D w slot).evaluationMap.evaluateOverlay_lift hO (E' i)).trans (lifts i)
    · exact (wordKept hm C D w slot).evaluationMap.coverage r O hO (A'.test i) (E' i) z (cov i z hz)

/-- The request of a finite set of labels: these labels, no other items, and the room of the unit ball. -/
def labelsRequest (Λ : Finset (Bool × PacketLabel m)) : PacketRequest m n k b :=
  { (PacketRequest.empty (concentricRoom b one_pos) : PacketRequest m n k b) with labels := Λ }

variable {hm}

/-- The labels read at the packet of a word up to a bound `L`: at every side and band, the labels reachable in the tree
of the packet of the word and read at some bound `L' ≤ L`. -/
def wordReadLabels {C : PacketCore Tag F n b} (Dc : DerivativeChain C hm) (L : ℕ)
    (w : List (ComplexDerivativeSlot (n + k))) : Set (Bool × PacketLabel m) :=
  ⋃ sign : Bool, ⋃ j : Fin m, ⋃ L' ∈ Set.Iic L,
    (fun α : Space j.val => (sign, (⟨j.castSucc, α⟩ : PacketLabel m))) ''
      {α | reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp j.castSucc.isLt) α ∧ Dc.ReadLabel L' α}

/-- The labels read at the packet of a word up to a bound are finitely many. -/
theorem wordReadLabels_finite {C : PacketCore Tag F n b} (Dc : DerivativeChain C hm) (L : ℕ)
    (w : List (ComplexDerivativeSlot (n + k))) : (wordReadLabels Dc L w).Finite :=
  Set.finite_iUnion fun sign => Set.finite_iUnion fun j => (Set.finite_Iic L).biUnion fun L' _ =>
    (Dc.finite_readLabel_reachable L' (Dc.packet w).tree sign (Nat.lt_succ_iff.mp j.castSucc.isLt)).image _

/-- The representatives of the chain of the words are fixed by the words: the list of the label requests of the words,
prepared along the words, with one order and one neighbourhood of the germ for its members.
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–77,95–127,245–313,356–402,494–537`. -/
theorem retainedChain_repsFixedByWords (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) (positive : C.tree.array.IsPositive) :
    RepsFixedByWords D continuation (retainedChain hm C D positive) := by
  classical
  intro L
  set Dc := retainedChain hm C D positive with hDc
  set I : Set (List (ComplexDerivativeSlot (n + k)) × ComplexDerivativeSlot (n + k)) := {x | x.1.length < L} with hI
  have wordsFin : {w : List (ComplexDerivativeSlot (n + k)) | w.length < L}.Finite :=
    (List.finite_length_le (ComplexDerivativeSlot (n + k)) L).subset fun w hw => Nat.le_of_lt hw
  have IFin : I.Finite := by
    have h := wordsFin.prod (Set.finite_univ (α := ComplexDerivativeSlot (n + k)))
    exact h.subset fun x hx => ⟨hx, Set.mem_univ _⟩
  let Λ : List (ComplexDerivativeSlot (n + k)) → Finset (Bool × PacketLabel m) :=
    fun w => (wordReadLabels_finite Dc L w).toFinset
  let e : List (ComplexDerivativeSlot (n + k)) × ComplexDerivativeSlot (n + k) → PacketRequest m n k b :=
    fun x => wordPrepared hm C D (x.2 :: x.1) (labelsRequest (Λ x.1))
  obtain ⟨J, hJ⟩ := (IFin.image fun x => max (e x).jetOrder (e x).taylorOrder).bddAbove
  refine ⟨IFin.toFinset.toList.map e, J, ⋂ x ∈ I, (e x).ordinary.smaller,
    IFin.isOpen_biInter fun x _ => (e x).ordinary.smaller_open,
    Set.mem_iInter₂.mpr fun x _ => (e x).ordinary.contains_germ, ?_⟩
  intro room words c far hL demands jetW taylorW largerW _common cover sign bnd i z points _levels w slot α hw _ hread
    hreach
  refine Filter.Eventually.of_forall fun q => ?_
  set W := (D.plan c.Q).working with hW
  have hx : (w, slot) ∈ I := lt_of_lt_of_le hw hL
  have inW : DemandsIn (e (w, slot)) W :=
    demands _ (List.mem_map.mpr ⟨(w, slot), Finset.mem_toList.mpr (IFin.mem_toFinset.mpr hx), rfl⟩)
  have hle := hJ ⟨(w, slot), hx, rfl⟩
  -- the label request at the ceiling of the working request, prepared along the word, refines it
  set r : PacketRequest m n k b := withCeilingOf (labelsRequest (Λ w)) W with hr
  have refW : (wordPrepared hm C D (slot :: w) r).Refines W := by
    have same := wordPrepared_sameBeforeCeiling hm C D (slot :: w) _ _
      (sameBeforeCeiling_withCeilingOf (labelsRequest (Λ w)) W)
    obtain ⟨side, angles, back, -⟩ := wordPrepared_controls hm C D (slot :: w) r
    obtain ⟨-, -, -, joins⟩ := wordPrepared_controls hm C D (slot :: w) (labelsRequest (Λ w))
    have inside : W.ordinary.larger ⊆ (e (w, slot)).ordinary.smaller :=
      largerW.trans (Set.biInter_subset_of_mem hx)
    refine refines_of_sameBeforeCeiling same inW ?_ (((le_max_left _ _).trans hle).trans jetW)
      (((le_max_right _ _).trans hle).trans taylorW)
      ((subset_closure.trans W.ordinary.closure_inside).trans inside)
      (inside.trans (subset_closure.trans (e (w, slot)).ordinary.closure_inside)) ?_ ?_ ?_
    · intro x hx'
      have hx'' : x ∈ (e (w, slot)).retainedJoins := hx'
      rw [joins] at hx''
      exact absurd hx'' (Finset.notMem_empty x)
    · rw [side]
      exact le_rfl
    · intro j
      rw [angles]
      exact le_rfl
    · rw [back]
      exact le_rfl
  obtain ⟨O', hO', A', E', same, lifts, cov⟩ :=
    exists_wordEvaluation_cover hm C D c.O.family c.O.evaluation (slot :: w) r refW
  have hlab : (sign, (⟨bnd.castSucc, α⟩ : PacketLabel m)) ∈ O'.labels := by
    refine hO'.1 ?_
    show (sign, (⟨bnd.castSucc, α⟩ : PacketLabel m)) ∈ (wordReadLabels_finite Dc L w).toFinset
    rw [Set.Finite.mem_toFinset]
    exact Set.mem_iUnion.mpr ⟨sign, Set.mem_iUnion.mpr ⟨bnd, Set.mem_iUnion₂.mpr
      ⟨wordBound c.request', Set.mem_Iic.mpr hL, α, ⟨hreach, hread⟩, rfl⟩⟩⟩
  have hzband : z q ∈ (A'.test (i q)).ownerRegion sign bnd .band := by
    show z q ∈ ((A'.test (i q)).geometry.room sign bnd).belowSide
    rw [(same (i q)).2.2.2.2 sign bnd]
    exact (points q).1
  have target : ForwardTarget c.A far (i q) (z q) := (points q).2
  obtain ⟨rep⟩ := nonempty_representativeAt_of_cover (E' (i q)) hlab hzband (cov (i q) (z q) (cover (i q) (z q) target))
  have hinput : (A'.test (i q)).input (z q) = (c.O.family.test (i q)).input (z q) := by
    simp only [PacketTest.input, (same (i q)).2.2.1, (same (i q)).1]
  rw [lifts (i q), hinput] at rep
  exact ⟨rep⟩

#print axioms nonempty_representativeAt_of_cover
#print axioms exists_wordEvaluation_cover
#print axioms labelsRequest
#print axioms wordReadLabels
#print axioms wordReadLabels_finite
#print axioms retainedChain_repsFixedByWords

end Hilbert16.CleanRoom.JointGrowth
