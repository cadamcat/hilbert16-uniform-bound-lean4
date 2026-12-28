import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveDecayAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveNegativeJetsParts
import Hilbert16.CleanRoom.Calculus.PositiveNegativeReduction
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveWordRepresentatives
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsRead
import Hilbert16.CleanRoom.Calculus.SymbolCeilingRequests
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WordSymbolBounds
import Hilbert16.CleanRoom.Calculus.WordSymbolDemands
import Hilbert16.CleanRoom.Calculus.WordSymbolGrowth
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSide
/-! # Finite symbol demands for the preceding fringe

The finitely many labels of the mixed products of the retained derivative words
give finite requests for their symbol jets. Their orders, ordinary domains and
side weights are chosen from those requests. At the forward targets on the
preceding fringes the symbol jets grow at any prescribed positive exponent of the preceding scale.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:245–313,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Filter Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
  Hilbert16.InversePackets.DatumEstimates
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {hm : 0 < m}

/-- The right factors of the mixed fibers of the read labels of a word. -/
def fringeSymbolLabels (Dc : DerivativeChain C hm) (d : ℕ)
    (w : List (ComplexDerivativeSlot (n + k))) (slot : ComplexDerivativeSlot (n + k)) (l : Fin m) :
    Finset (Bool × PacketLabel m) := by
  classical
  exact (wordReadLabels_finite Dc d w).toFinset.biUnion fun x =>
    (rawProductFiberFinset (weightFamily (Dc.packet w).toPacketAtlas ⟨0, hm⟩ 0 l)
      (prefixFamily (Dc.symbols w slot l) l 0) x.1 x.2.1 x.2.2).image
      fun pr => (x.1, ⟨x.2.1, pr.2⟩)

theorem mem_fringeSymbolLabels (Dc : DerivativeChain C hm) {d d' : ℕ} (depth : d' ≤ d)
    {w : List (ComplexDerivativeSlot (n + k))} {slot : ComplexDerivativeSlot (n + k)} {l : Fin m}
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (reach : reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp j.castSucc.isLt) α)
    (read : Dc.ReadLabel d' α)
    (pr : RawProductIndex (weightFamily (Dc.packet w).toPacketAtlas ⟨0, hm⟩ 0 l)
      (prefixFamily (Dc.symbols w slot l) l 0) sign j.castSucc α) :
    (sign, (⟨j.castSucc, pr.val.2⟩ : PacketLabel m)) ∈ fringeSymbolLabels Dc d w slot l := by
  classical
  unfold fringeSymbolLabels
  refine Finset.mem_biUnion.mpr ⟨(sign, ⟨j.castSucc, α⟩), ?_, Finset.mem_image_of_mem _ pr.property⟩
  rw [Set.Finite.mem_toFinset]
  exact Set.mem_iUnion.mpr ⟨sign, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion₂.mpr
    ⟨d', Set.mem_Iic.mpr depth, α, ⟨reach, read⟩, rfl⟩⟩⟩

/-- At the selected symbol labels, an arbitrary positive exponent of
the preceding scale is paid by a finite preparation and its side floor. -/
theorem exists_fringeSymbolReads_at_rate (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C)
    (continuation : RoomComplexPathSupply C D)
    (Λ : List (ComplexDerivativeSlot (n + k)) → ComplexDerivativeSlot (n + k) → Fin m →
      Finset (Bool × PacketLabel m)) (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (E : List (PacketRequest m n k b)) (J : ℕ) (U : Set (ComplexSpace n)) (sideFloor : ℝ),
      IsOpen U ∧ complexify b ∈ U ∧
      ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b)
        (c : CoreConfiguration D continuation room words),
        J ≤ (D.plan c.Q).working.jetOrder → J ≤ (D.plan c.Q).working.taylorOrder →
        (D.plan c.Q).working.ordinary.larger ⊆ U → sideFloor ≤ (D.plan c.Q).working.minimumSideWeight →
        c.Asked → c.Demands E → CommonFar c.A c.A.threshold →
        ∀ (p : ℕ → c.Point) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m),
          (∀ q, (p q).t.sign = sign ∧ (p q).t.band = j) →
          (∀ q : ℕ, ForwardTarget c.A (rateGapLevelThreshold m (q : ℝ)) (p q).i (p q).z) →
          ∀ w slot (l : Fin m), w.length < d → l ∈ mixedBands hm ⟨j.val + 1, by omega⟩ →
            ∀ β : Space (j.val + 1),
              (sign, (⟨(⟨j.val + 1, hj⟩ : Fin m).castSucc, β⟩ : PacketLabel m)) ∈ Λ w slot l →
              ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ d →
                ExpGrowthAt η (fun q => germJet ((wordSymbol hm C D w slot l).atlas.raw sign
                    ⟨⟨j.val + 1, by omega⟩, β⟩)
                  ((c.O.evaluation (p q).i).lift sign ⟨j.val + 1, hj⟩)
                  ((c.O.family.test (p q).i).input (p q).z) u)
                  (fun q => c.scaleAt (p q)) := by
  classical
  let I : Finset (List (ComplexDerivativeSlot (n + k)) × ComplexDerivativeSlot (n + k) × Fin m) :=
    jetWords (n + k) d ×ˢ Finset.univ
  let demands (x : List (ComplexDerivativeSlot (n + k)) × ComplexDerivativeSlot (n + k) × Fin m) := wordSymbolDemand hm C D (Λ x.1 x.2.1 x.2.2) d x.1 x.2.1 x.2.2
  obtain ⟨J, U, openU, germU, thresholds⟩ := exists_wordSymbolDemands_thresholds hm C D Λ d d
  let need (x : List (ComplexDerivativeSlot (n + k)) × ComplexDerivativeSlot (n + k) × Fin m) : ℝ :=
    let s := wordSymbol hm C D x.1 x.2.1 x.2.2
    let R₀ : PacketRequest m n k b := symbolTailRequest x.2.2 (Λ x.1 x.2.1 x.2.2) d
    let r := s.demand R₀ (symbolTailRequest_tail x.2.2 (Λ x.1 x.2.1 x.2.2) d)
    let K := D.uniform_forward_anchors.growthBound (demands x)
    let K' := wordGrowth hm C D x.1 r K
    max ((wordEvaluationMap hm C D x.1).sideNeed r K) (max (s.sideNeed R₀ K') (2 * (s.growth R₀ K' + 1) / η))
  obtain ⟨sideFloor, sideBound⟩ := (I.finite_toSet.image need).bddAbove
  refine ⟨I.toList.map demands, J, U, sideFloor, openU, germU, ?_⟩
  intro room words c jet taylor inside side asked pays common
  intro p sign j hj band targets w slot l short hl β readLabel u hu
  let W := (D.plan c.Q).working
  let x := (w, slot, l)
  have hx : x ∈ I := Finset.mem_product.mpr ⟨mem_jetWords.mpr short.le, Finset.mem_univ _⟩
  have has := pays (demands x) (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩)
  have refines := wordSymbolDemand_refines_of_thresholds hm C D (Λ w slot l) d J U w slot l
    (thresholds w short slot l) has jet taylor inside
  let s := wordSymbol hm C D w slot l
  let R₀ : PacketRequest m n k b := symbolTailRequest l (Λ w slot l) d
  let R := withCeilingOf R₀ W
  let h₀ : TailRequest l R₀ := symbolTailRequest_tail l (Λ w slot l) d
  let tail : TailRequest l R := tailRequest_withCeilingOf W h₀
  let r := s.demand R tail
  let r₀ := s.demand R₀ h₀
  have sameR := sameBeforeCeiling_withCeilingOf R₀ W
  have same := retainedSymbols_ceilingRead (retainedWordPacket hm C D w).1 (retainedWordPacket hm C D w).2 l slot
    R₀ R h₀ tail sameR
  have prepSame := wordPrepared_sameBeforeCeiling hm C D w r₀ r same
  have growShape : (wordPrepared hm C D w r₀).SameGrowthShape (wordPrepared hm C D w r) :=
    prepSame.sameGrowthShape
  obtain ⟨Hg, hg, growth⟩ := asked (wordPrepared hm C D w r) refines.1
    refines.2.2.2.1 refines.2.2.1 refines.2.2.2.2.2.2.1
  let K := D.uniform_forward_anchors.growthBound (demands x)
  have hK : D.uniform_forward_anchors.growthBound (wordPrepared hm C D w r) = K :=
    (D.uniform_forward_anchors.growthBound_sameShape _ _ growShape).symm
  have grows : PacketLabelGrowth c.O.family c.O.evaluation (wordPrepared hm C D w r) K := by
    refine ⟨Hg, fun e he => (hg e he).mem_threshold _, ?_⟩
    rwa [hK] at growth
  have rates : CommonFar c.O.family c.O.family.threshold := by
    intro e he
    obtain ⟨t, ht, same⟩ := c.O.family_threshold_expressions e he
    rw [same]
    exact common t ht
  have growEq := wordGrowth_sameShape hm C D w r₀ r
    same.sameGrowthShape K
  have sideMap := wordEvaluationMap_sideBeforeCeiling hm C D w r₀ r same K
  have sideTail := retainedSymbols_sideBeforeCeiling (retainedWordPacket hm C D w).1
    (retainedWordPacket hm C D w).2 l slot R₀ R sameR (wordGrowth hm C D w r K)
  have tailGrow := s.growth_sameShape R₀ R sameR.sameGrowthShape
    (wordGrowth hm C D w r K)
  have needs : need x ≤ W.minimumSideWeight := (sideBound ⟨x, hx, rfl⟩).trans side
  have payMap : (wordEvaluationMap hm C D w).sideNeed r K ≤ W.minimumSideWeight := by
    rw [← sideMap]
    exact (le_max_left _ _).trans needs
  have payTail : s.sideNeed R (wordGrowth hm C D w r K) ≤ W.minimumSideWeight := by
    rw [← sideTail, ← growEq]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans needs
  have payFringe : 2 * (s.growth R (wordGrowth hm C D w r K) + 1) / η ≤ W.minimumSideWeight := by
    rw [← tailGrow, ← growEq]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans needs
  obtain ⟨H, M, _, cH, estimate⟩ := wordSymbol_germ_bound_on_preceding_fringe_at_rate hm C D w slot l c.O.family c.O.evaluation
    c.O.bounds rates R tail (fun _ hu => (List.not_mem_nil hu).elim) rfl rfl refines grows payMap payTail hη payFringe
  obtain ⟨H₁, cH₁, ready⟩ := c.atTargets
  obtain ⟨H₂, cH₂, _, window⟩ := exists_response_window c.O cH₁ ready
  obtain ⟨q₀, hq₀⟩ := exists_level_ready (F := F) (H := H₂) cH₂
  obtain ⟨q₁, hq₁⟩ := exists_level_ready (F := F) (H := H) (show CommonFar c.A H from cH)
  let j' : Fin m := ⟨j.val + 1, hj⟩
  have symbolLabel : (sign, (⟨j'.castSucc, β⟩ : PacketLabel m)) ∈ R.labels := by
    have depth : l.val ≤ j'.val := by
      have h := (List.mem_filter.mp hl).2
      simp only [decide_eq_true_eq] at h
      exact h.le
    exact mem_symbolTailRequest_labels (n := n) (k := k) (b := b) (d := d) readLabel depth
  have word : u ∈ R.derivatives :=
    mem_symbolTailRequest_words (n := n) (k := k) (b := b) (l := l) (Λ := Λ w slot l) hu
  refine ⟨M, (eventually_ge_atTop ⌈max q₀ q₁⌉₊).mono fun q hq => ?_⟩
  have qle : max q₀ q₁ ≤ (q : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hq)
  have target := targets q
  have start := window (p q).i (p q).z
    ⟨target.1, target.2.1, hq₀ q (le_of_max_le_left qle) _ _ target.2.2⟩
  have readyH := (c.O.ready_iff (p q).i H (p q).z.re).mpr (hq₁ q (le_of_max_le_right qle) _ _ target.2.2)
  obtain ⟨hSign, hBand⟩ := band q
  have fringe : (p q).z ∈ ((c.O.family.test (p q).i).geometry.room sign j).fringe := by
    rw [← hSign, ← hBand]
    exact (p q).hz
  have bound := estimate (p q).i sign j hj β symbolLabel u word (p q).z fringe ⟨start, readyH⟩
  simpa only [Fin.castSucc_mk, CoreConfiguration.scaleAt, hSign, hBand] using bound

/-- The order, neighbourhood and side floor of the finite symbol demands for a given word length.
They serve every grown configuration whose working request contains these demands.
The requested positive growth exponent is paid by the side floor. -/
theorem fringeSymbolGrowth_of_retained_at_rate (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) (positive : C.tree.array.IsPositive) (d : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ (E : List (PacketRequest m n k b)) (J : ℕ) (U : Set (ComplexSpace n)) (sideFloor : ℝ),
      IsOpen U ∧ complexify b ∈ U ∧
      ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b)
        (c : CoreConfiguration D continuation room words),
        OwningSymbols.wordBound c.request' ≤ d → J ≤ (D.plan c.Q).working.jetOrder → J ≤ (D.plan c.Q).working.taylorOrder →
        (D.plan c.Q).working.ordinary.larger ⊆ U → sideFloor ≤ (D.plan c.Q).working.minimumSideWeight →
        c.Asked → c.Demands E → CommonFar c.A c.A.threshold →
          c.FringeSymbolGrowth (retainedChain hm C D positive) η := by
  let Dc := retainedChain hm C D positive
  obtain ⟨E, J, U, sideFloor, opened, centre, read⟩ :=
    exists_fringeSymbolReads_at_rate hm C D continuation (fringeSymbolLabels Dc d) d hη
  refine ⟨E, J, U, sideFloor, opened, centre, ?_⟩
  intro room words c hd jet taylor inside side asked pays common
  intro p sign j hj band targets _ w slot l hw hl α _ hread hreach pr u hu
  let next : Fin m := ⟨j.val + 1, hj⟩
  exact read room words c jet taylor inside side asked pays common p sign j hj band targets
    w slot l (hw.trans_le hd) hl pr.val.2 (mem_fringeSymbolLabels Dc hd (j := next) hreach hread pr) u (hu.trans hd)

/-- The unit exponent specializes the same finite symbol preparation. -/
theorem fringeSymbolGrowth_of_retained (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) (positive : C.tree.array.IsPositive) (d : ℕ) :
    ∃ (E : List (PacketRequest m n k b)) (J : ℕ) (U : Set (ComplexSpace n)) (sideFloor : ℝ),
      IsOpen U ∧ complexify b ∈ U ∧
      ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b)
        (c : CoreConfiguration D continuation room words),
        OwningSymbols.wordBound c.request' ≤ d → J ≤ (D.plan c.Q).working.jetOrder → J ≤ (D.plan c.Q).working.taylorOrder →
        (D.plan c.Q).working.ordinary.larger ⊆ U → sideFloor ≤ (D.plan c.Q).working.minimumSideWeight →
        c.Asked → c.Demands E → CommonFar c.A c.A.threshold →
          c.FringeSymbolGrowth (retainedChain hm C D positive) 1 :=
  fringeSymbolGrowth_of_retained_at_rate hm C D continuation positive d one_pos

#print axioms exists_fringeSymbolReads_at_rate
#print axioms fringeSymbolGrowth_of_retained_at_rate
#print axioms mem_fringeSymbolLabels
#print axioms fringeSymbolGrowth_of_retained

end Hilbert16.CleanRoom.JointGrowth
