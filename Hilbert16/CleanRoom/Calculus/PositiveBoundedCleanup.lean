import Hilbert16.CleanRoom.Calculus.PositiveNegativeAfter
import Hilbert16.CleanRoom.Calculus.PositiveBoundedReplies
/-! # Bounded angular replies from a common lead for cleanup and interior reads

Source: `03-separation.tex:91–147,1335–1427`; `04-calculus.tex:46–77,494–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The same deleted-child bound holds at a larger lead. -/
private theorem NegativeChildrenSmallAfter.later {Q : PacketRequest m n k b} {ι : Type}
    {P : PlannedPacketRequest C Q} {A : ControlledPacketTests F b P.working ι}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {O : FlagPacketResponse A seed}
    {asked : PacketRequest m n k b} {selected : TransitionRequest m → Prop} {L L' : ℝ}
    (small : NegativeChildrenSmallAfter P asked selected O L) (enough : L ≤ L') :
    NegativeChildrenSmallAfter P asked selected O L' := by
  obtain ⟨K, H, K0, common, read⟩ := small
  exact ⟨K, H, K0, common, fun i t ht sel hz word hw z fringe target after =>
    read i t ht sel hz word hw z fringe target (enough.trans after)⟩

/-- The inside estimates are read at a lead at least that of the deleted children. -/
theorem positiveAnalyticCoreMark_of_partsFrom {earlier later : ℝ → ℝ}
    (ordered : ∀ x y, later x ≤ y → x ≤ earlier y)
    {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (negative : NegativeCoreAskedAfter D continuation mark)
    (inside : ∀ L, InsideCoreMarkWithStart earlier .bounded (some (later L)) D continuation mark) :
    PositiveAnalyticCoreMarkWithStart earlier .bounded true D continuation mark := by
  intro through rebase positive branches request germ asked
  obtain ⟨JN, EN, roomN, leadN, openN, germN, _, wordsN⟩ := negative positive branches request germ asked
  obtain ⟨JI, EI, roomI, leadI, openI, germI, wordsI⟩ := inside leadN through rebase positive branches request germ asked
  refine ⟨max JN JI, EN ++ EI, roomN ∩ roomI, leadI.val, openN.inter openI, ⟨germN, germI⟩,
    fun words keeps inside jet taylor => ?_⟩
  obtain ⟨lowerN, boundN⟩ :=
    wordsN words keeps inside ((le_max_left _ _).trans jet) ((le_max_left _ _).trans taylor)
  obtain ⟨lowerI, boundI⟩ :=
    wordsI words keeps inside ((le_max_right _ _).trans jet) ((le_max_right _ _).trans taylor)
  refine ⟨max lowerN lowerI, fun bound => ?_⟩
  obtain ⟨ceilN, posN, laterN⟩ := boundN bound
  obtain ⟨ceilI, posI, laterI⟩ := boundI bound
  refine ⟨fun j => min (ceilN j) (ceilI j), fun j => lt_min (posN j) (posI j),
    fun request' before retained joinGaps => ?_⟩
  obtain ⟨angleN, gapN, angleNpos, gapNpos, serveN⟩ :=
    laterN request' before (fun j hj => (retained j hj).trans (min_le_left _ _)) joinGaps
  obtain ⟨angleI, angleIpos, serveI⟩ :=
    laterI request' before (fun j hj => (retained j hj).trans (min_le_right _ _)) joinGaps
  refine ⟨min angleN angleI, gapN, lt_min angleNpos angleIpos,
    gapNpos, ?_⟩
  intro demand Q W refines ready working jetBound taylorBound closed side angles coefficients agree labels demands ι A
    seed covers angular carried within marks cap rooms taylor rateGap O keepsO accepts roomsO taylorO cuts atTargets
    growthO askedO
  exact ⟨(serveN demand Q refines ready working jetBound taylorBound (closed.trans inter_subset_left)
      ((le_max_left _ _).trans side) (fun j hj => (angles j hj).trans (min_le_left _ _))
      coefficients agree labels (fun e he => demands e (List.mem_append_left _ he)) ι A seed covers angular carried
      within marks cap rooms taylor rateGap O keepsO accepts roomsO taylorO cuts atTargets askedO).later ((ordered _ _ leadI.property).trans (le_max_right _ _)),
    serveI demand Q refines ready working jetBound taylorBound (closed.trans inter_subset_right)
      ((le_max_right _ _).trans side) (fun j hj => (angles j hj).trans (min_le_right _ _))
      coefficients agree labels (fun e he => demands e (List.mem_append_right _ he)) ι A seed covers angular carried
      within marks cap rooms taylor rateGap O keepsO accepts roomsO taylorO cuts atTargets growthO askedO⟩

end Hilbert16.CleanRoom
