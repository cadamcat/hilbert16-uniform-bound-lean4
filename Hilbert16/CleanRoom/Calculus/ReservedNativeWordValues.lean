import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.CleanRoom.Calculus.ExactZeroPrefix
import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PreparedWindowHistories
import Hilbert16.CleanRoom.Calculus.PreparedWindowRebase
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.ReservedPairedLabelValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.ReservedWordValues
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.SymbolCeilingRequests
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowWorkingWordFrames
import Hilbert16.CleanRoom.Calculus.WordSymbolDemands
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelRoomChoice
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelValues
import Hilbert16.CleanRoom.Calculus.ZeroLeafPreparedWordTests
import Hilbert16.CleanRoom.Calculus.ZeroLeafWordEvaluation
import Hilbert16.CleanRoom.Calculus.ZeroLeafWordLabelRequest
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
/-! # Prepared word values from the reserved native frames -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus JointGrowth
open scoped Topology
open private finite_readNegativeChild from Hilbert16.CleanRoom.Calculus.ZeroLeafLabelRoomChoice

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Finite controls and the family level of the prepared word values
at the literal working cut of the selected response. -/
def ReservedWordResponseValues (hm : 0 < m) (D : PacketData C)
    (positive : C.tree.array.IsPositive) (N : ℕ) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
    let Dc := retainedChain hm C D positive
    let Words := {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N}
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ),
      IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      ∀ W : PacketRequest m n k b,
        jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
        (∀ j, W.maximumJoinEpsilon j ≤ ceil j) → W.ordinary.larger ⊆ U →
        (∀ w : Words, DemandsIn (wordPrepared hm C D w.val (wordLabelRequest Dc N w.val)) W) →
      ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation C (A.test i))
        (controls : FamilyControls m), A.WithinWindowControls controls → D.carrier.Carries A →
        (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
      ∀ (O : FlagPacketResponse A seed) (d : ℕ), d ≤ N →
        ∀ (sign : Bool) (j : Fin m) (hp : j.val + 1 < m), ∃ Q : ℕ, ∀ (i : ℕ → ι) (z : ℕ → ℂ),
          (∀ q, z q ∈ (O.family.test (i q)).admittedRegion (leafThreshold O.bounds.threshold q) sign j .fringe ∧
            (A.test (i q)).workingAnchor - W.backstep + (Q : ℝ) ≤ (z q).re ∧
            InnerVerticalAt (O.family.test (i q)) (1 / ((Q : ℝ) + 1)) ((Q : ℝ) + 1) 2 sign j (z q)) →
          WordValuesAlong Dc O.family O.evaluation d sign j hp (1 / ((Q : ℝ) + 1)) i z

set_option maxHeartbeats 6500000 in
/-- Combine the paired values for the finitely many read labels of the
requested words. Their closed ordinary boxes and numerical controls are
chosen before reading the actual word evaluations.
Source: `03-separation.tex:91–112,1236–1287`; `04-calculus.tex:46–77,223–241,494–557`. -/
theorem exists_reservedWordValues_of_pairedLabels (hm : 0 < m) (D : PacketData C)
    (positive : C.tree.array.IsPositive) (N : ℕ) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (charts : ∀ w : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N},
      ServedChart ((retainedChain hm C D positive).packet w.val))
    (marks : ∀ w, (charts w).mark = mark)
    (carried : ∀ w {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι},
      D.carrier.Carries A → (charts w).carrier.Carries A)
    (paired : ∀ (w : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N})
      (key : ReadNegativeChild (retainedChain hm C D positive) N w.val),
      ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ),
        IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
        ReservedPairedLabelValues (charts w) U jets side ceil key.sign key.band
          ⟨⟨key.band.val + 1, Nat.succ_lt_succ key.band.isLt⟩, key.coefficients⟩) :
    ReservedWordResponseValues hm D positive N mark := by
  classical
  unfold ReservedWordResponseValues
  let Dc := retainedChain hm C D positive
  let Words := {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N}
  let _ : Finite Words := (List.finite_length_le (ComplexDerivativeSlot (n + k)) N).to_subtype
  let _ : Fintype Words := Fintype.ofFinite Words
  let _ : ∀ w : Words, Finite (ReadNegativeChild Dc N w.val) := fun w => finite_readNegativeChild Dc N w.val
  let Key := Σ w : Words, ReadNegativeChild Dc N w.val
  let reserve (w : Words) := wordPrepared hm C D w.val (wordLabelRequest Dc N w.val)
  have prepared (key : Key) : ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ),
      IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      ReservedPairedLabelValues (charts key.1) U jets side ceil key.2.sign key.2.band
        ⟨⟨key.2.band.val + 1, Nat.succ_lt_succ key.2.band.isLt⟩, key.2.coefficients⟩ := by
    exact paired key.1 key.2
  choose room order side ceil opened center ceil0 reads using prepared
  let _ : Fintype Key := Fintype.ofFinite Key
  let U := ⋂ t : Key, room t
  let jets := Finset.univ.sup order
  obtain ⟨weight, sideLe⟩ := (Set.finite_range side).bddAbove
  have common (j : Fin m) := exists_pos_le_on Set.finite_univ (fun t => ceil t j) (fun t _ => ceil0 t j)
  choose angles angles0 fitAngles using common
  let commonOrder := Finset.univ.sup fun w : Words => max (reserve w).jetOrder (reserve w).taylorOrder
  let commonRoom := ⋂ w : Words, (reserve w).ordinary.smaller
  have roomOpen : IsOpen commonRoom := isOpen_iInter_of_finite fun w => (reserve w).ordinary.smaller_open
  have roomGerm : (fun j => (b j : ℂ)) ∈ commonRoom :=
    Set.mem_iInter.mpr fun w => (reserve w).ordinary.contains_germ
  refine ⟨U ∩ commonRoom, max jets commonOrder, weight, angles, (isOpen_iInter_of_finite opened).inter roomOpen,
    ⟨Set.mem_iInter.mpr center, roomGerm⟩, angles0, ?_⟩
  intro W hjet htaylor hside hangles hbox demands ι A seed controls within carries lifts O d hN sign j hp
  have prepares (w : Words) : (wordPrepared hm C D w.val (withCeilingOf (wordLabelRequest Dc N w.val) W)).Refines W := by
    let r := wordLabelRequest Dc N w.val
    let r' := withCeilingOf r W
    have same := wordPrepared_sameBeforeCeiling hm C D w.val r r' (sameBeforeCeiling_withCeilingOf r W)
    obtain ⟨sideEq, anglesEq, backstep, -⟩ := wordPrepared_controls hm C D w.val r'
    have joined : (reserve w).retainedJoins = ∅ := (wordPrepared_controls hm C D w.val r).2.2.2
    have order : max (reserve w).jetOrder (reserve w).taylorOrder ≤ commonOrder :=
      Finset.le_sup (f := fun w => max (reserve w).jetOrder (reserve w).taylorOrder) (Finset.mem_univ w)
    have roomFit : W.ordinary.larger ⊆ (reserve w).ordinary.smaller :=
      fun x hx => Set.mem_iInter.mp (hbox hx).2 w
    refine refines_of_sameBeforeCeiling same (demands w) (by rw [joined]; exact Finset.empty_subset _)
      (((le_max_left _ _).trans order).trans ((le_max_right _ _).trans hjet))
      (((le_max_right _ _).trans order).trans ((le_max_right _ _).trans htaylor))
      ((subset_closure.trans W.ordinary.closure_inside).trans roomFit)
      (roomFit.trans (subset_closure.trans (reserve w).ordinary.closure_inside))
      (le_of_eq sideEq) (fun l => (congrFun anglesEq l).ge) (le_of_eq backstep)
  let Word := {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ d}
  let toWords (w : Word) : Words := ⟨w.val, w.property.trans hN⟩
  let S (w : Word) := withCeilingOf (wordLabelRequest Dc N w.val) W
  let Aw (w : Word) := O.family.withItems ((S w).overlay W)
  have pay (w : Word) := exists_wordEvaluation_at_controls hm D O.family O.evaluation w.val (S w) (prepares (toWords w))
  choose Ew hEw covers using pay
  have same (w : Word) (i : ι) : SameTests ((Aw w).test i) (O.family.test i) :=
    ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have childCover (w : Word) (α : Space (j.val + 1))
      (reach : reachableRawPrefix (Dc.packet w.val).tree sign (Nat.succ_le_of_lt j.isLt) α)
      (read : Dc.ReadLabel d α) (i : ι)
      (z : ℂ) (hz : z ∈ (O.family.test i).admittedRegion O.bounds.threshold sign j .fringe) :
      z ∈ (Ew w i).domain sign ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, α⟩ := by
    have lab := mem_wordLabelRequest Dc hN w.val sign ⟨j.val + 1, hp⟩ α reach read
    exact word_label_covered_on_fringe (Ew w i) hp lab hz.1 (covers w i z (O.bounds.coverage i z hz.2))
  refine wordValuesAlong_of_reserved_words_from Dc O.family O.evaluation O.bounds d sign j hp
    (fun w => W.withItems ((S w).overlay W)) Aw Ew same hEw (fun _ => le_rfl)
    (fun i => (A.test i).workingAnchor - W.backstep) (fun w α _ read reach i z hz => childCover w α reach read i z hz) ?_
  intro w α reach neg read
  let entry : ReadNegativeChild Dc N (toWords w).val := ⟨sign, j, hp, α, reach, neg, ⟨d, hN, read⟩⟩
  let key : Key := ⟨toWords w, entry⟩
  have selected (i : ι) : (seed i).lift = (charts (toWords w)).mark (A.test i).path.freeLog := by
    rw [marks (toWords w)]
    exact lifts i
  have markReads (i : ι) : (seed i).lift = (Ew w i).lift := by
    rw [hEw w i]
    exact funext fun s => funext fun l => (O.lifts i s l).symm
  have orderLe : order key ≤ jets := Finset.le_sup (f := order) (Finset.mem_univ key)
  exact reads key W (orderLe.trans ((le_max_left _ _).trans hjet))
    (orderLe.trans ((le_max_left _ _).trans htaylor)) ((sideLe (Set.mem_range_self key)).trans hside)
    (fun l => (hangles l).trans (fitAngles l key (Set.mem_univ _))) (hbox.trans (Set.inter_subset_left.trans (iInter_subset room key)))
    ι A (fun i => (seed i).lift) controls within (carried (toWords w) carries) selected
    (Aw w) (Ew w) O.same_inputs markReads (fun i => O.domain_subset i sign j) (fun i => O.side_eq i sign j)
    O.bounds.threshold (fun i z hz => childCover w α reach read i z hz)

set_option maxHeartbeats 6500000 in
/-- The selected native word frames reserve the controls of all read
labels before the family. Once a response is chosen, its prepared word
evaluations have a common value level on the original physical tests.
Source: `03-separation.tex:91–112,1236–1287`; `04-calculus.tex:46–77,223–241,494–557`. -/
theorem exists_reservedNativeWordValues_at_response (hm : 0 < m) (D : PacketData C)
    (positive : C.tree.array.IsPositive) (N : ℕ) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (growth : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N} → PacketRequest m n k b → ℝ)
    (frames : ∀ w : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ N},
      WindowWorkingWordFrame ((retainedChain hm C D positive).packet w.val) (growth w))
    (marks : ∀ w, (frames w).chart.mark = mark)
    (carried : ∀ w {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι},
      D.carrier.Carries A → (frames w).chart.carrier.Carries A) :
    ReservedWordResponseValues hm D positive N mark := by
  let Dc := retainedChain hm C D positive
  refine exists_reservedWordValues_of_pairedLabels hm D positive N mark (fun w => (frames w).chart) marks carried ?_
  intro w key
  let P := frames w
  let req : PacketRequest m n k b := PacketRequest.empty (concentricRoom b one_pos)
  obtain ⟨ν, L₀, _, joins, labels⟩ := exists_labelExponents_room Dc N w.val req
  have joinless : L₀.retainedJoins = ∅ := by rw [joins]; rfl
  obtain ⟨negative, pre, child, fit⟩ := labels key
  have later := OwnAnswers.windowHistories_later (regime := P.regime) (within := P.roomFits) P.window P.backgrounds
  obtain ⟨U, jets, side, ceil, opened, center, ceil0, reads⟩ :=
    OwnAnswers.exists_reservedPairedLabelValues (within := P.roomFits) later
      OwnAnswers.trackedHistories_targets OwnAnswers.windowHistories_probesAndAims P.order P.coherence
      (Dc.positive w.val) (ν key) negative L₀ (fit L₀ L₀.refines_refl) joinless key.sign
      key.band key.nonterminal (key.coefficients (Fin.last key.band.val)) child P.window P.backgrounds P.orderTen
  rw [pre, child_init_last] at reads
  exact ⟨U, jets, side, ceil, opened, center, ceil0, reads⟩

#print axioms exists_reservedWordValues_of_pairedLabels
#print axioms exists_reservedNativeWordValues_at_response

end Hilbert16.CleanRoom.Cleanup
