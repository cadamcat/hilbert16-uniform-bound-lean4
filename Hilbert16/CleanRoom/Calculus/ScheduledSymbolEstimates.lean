import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveFringeSymbolDemands
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PreparedWordBandGrowth
import Hilbert16.CleanRoom.Calculus.PreparedWordOwningFringeGrowth
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsRead
import Hilbert16.CleanRoom.Calculus.ScheduledFringeEdge
import Hilbert16.CleanRoom.Calculus.SymbolCeilingRequests
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WordSymbolBounds
import Hilbert16.CleanRoom.Calculus.WordSymbolDemands
import Hilbert16.CleanRoom.Calculus.WordSymbolGrowth
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSide
/-! # The finite symbol demands at the selected targets

The inventory is fixed by the derivative length. It determines
the required ordinary room, jet order and side floor. The owning
fringe uses its side estimate. At other points the estimate retains
the entering cost of the same path.
Source: `03-separation.tex:91–112,149–172`,
`04-calculus.tex:34–77,223–241,356–402,505–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
  Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} (D : PacketData C) (hm : 0 < m)
  (positive : C.tree.array.IsPositive)

set_option maxHeartbeats 5500000 in
theorem scheduledSymbolEstimates (continuation : RoomComplexPathSupply C D) (d : ℕ) :
    let Dc := retainedChain hm C D positive
    ∃ (G : ℝ) (demands : List (PacketRequest m n k b)) (J : ℕ) (U : Set (ComplexSpace n)) (sideFloor : ℝ),
      0 ≤ G ∧ IsOpen U ∧ Blueprint.complexify b ∈ U ∧
      ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b)
        (c : CoreConfiguration D continuation room words),
        J ≤ (D.plan c.Q).working.jetOrder → J ≤ (D.plan c.Q).working.taylorOrder →
        (D.plan c.Q).working.ordinary.larger ⊆ U → sideFloor ≤ (D.plan c.Q).working.minimumSideWeight →
        c.Asked → c.Demands demands →
        ∀ (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
          (∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign j) →
          (∀ q : ℕ, ForwardTarget c.A (rateGapLevelThreshold m (q : ℝ)) (i q) (z q)) →
          ∀ w slot (l : Fin m), w.length < d → l ∈ mixedBands hm j.castSucc →
            ∀ β : Space j.val,
              (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) ∈ fringeSymbolLabels Dc d w slot l →
              ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ d →
                ∀ᶠ q in atTop,
                  let T := c.O.family.test (i q)
                  let Z := ((T.geometry.determination sign j).scale j (z q)).re
                  let f := germJet ((Dc.symbols w slot l).raw sign ⟨j.castSucc, β⟩)
                    ((c.O.evaluation (i q)).lift sign j) (T.input (z q)) u
                  ‖f‖ ≤ Real.exp (G * (Z + T.path.enteringExceptional j)) ∧
                    (AtFringeEdge (T.geometry.room sign j) (z q) → ‖f‖ ≤ Real.exp (G * Z)) := by
  classical
  intro Dc
  let Λ := fringeSymbolLabels (retainedChain hm C D positive) d
  let I : Finset (List (ComplexDerivativeSlot (n + k)) × ComplexDerivativeSlot (n + k) × Fin m) :=
    jetWords (n + k) d ×ˢ Finset.univ
  let demands (x : List (ComplexDerivativeSlot (n + k)) × ComplexDerivativeSlot (n + k) × Fin m) :=
    wordSymbolDemand hm C D (Λ x.1 x.2.1 x.2.2) d x.1 x.2.1 x.2.2
  obtain ⟨J, U, openU, germU, thresholds⟩ := exists_wordSymbolDemands_thresholds hm C D Λ d d
  let need (x : List (ComplexDerivativeSlot (n + k)) × ComplexDerivativeSlot (n + k) × Fin m) : ℝ :=
    let s := wordSymbol hm C D x.1 x.2.1 x.2.2
    let R₀ : PacketRequest m n k b := symbolTailRequest x.2.2 (Λ x.1 x.2.1 x.2.2) d
    let r := s.demand R₀ (symbolTailRequest_tail x.2.2 (Λ x.1 x.2.1 x.2.2) d)
    let K := D.uniform_forward_anchors.growthBound (demands x)
    max ((wordEvaluationMap hm C D x.1).sideNeed r K) (s.sideNeed R₀ (wordGrowth hm C D x.1 r K))
  obtain ⟨sideFloor, sideBound⟩ := (I.finite_toSet.image need).bddAbove
  let exponent (x : List (ComplexDerivativeSlot (n + k)) × ComplexDerivativeSlot (n + k) × Fin m) :=
    let s := wordSymbol hm C D x.1 x.2.1 x.2.2
    let R₀ : PacketRequest m n k b := symbolTailRequest x.2.2 (Λ x.1 x.2.1 x.2.2) d
    let r := s.demand R₀ (symbolTailRequest_tail x.2.2 (Λ x.1 x.2.1 x.2.2) d)
    s.growth R₀ (wordGrowth hm C D x.1 r (D.uniform_forward_anchors.growthBound (demands x)))
  obtain ⟨G, above⟩ := (I.finite_toSet.image exponent).bddAbove
  refine ⟨max 0 G, I.toList.map demands, J, U, sideFloor, le_max_left _ _, openU, germU, ?_⟩
  intro room words c jet taylor inside side asked pays
  intro sign j i z usable targets w slot l short hl β readLabel u hu
  let W := (D.plan c.Q).working
  let x := (w, slot, l)
  have hx : x ∈ I := Finset.mem_product.mpr ⟨mem_jetWords.mpr short.le, Finset.mem_univ _⟩
  have has := pays (demands x) (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩)
  have refines := wordSymbolDemand_refines_of_thresholds hm C D (Λ w slot l) d J U w slot l
    (thresholds w short slot l) has jet taylor inside
  let s := wordSymbol hm C D w slot l
  let M := wordEvaluationMap hm C D w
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
  obtain ⟨Hg, hg, growth⟩ := asked (wordPrepared hm C D w r) refines.1
    refines.2.2.2.1 refines.2.2.1 refines.2.2.2.2.2.2.1
  let K := D.uniform_forward_anchors.growthBound (demands x)
  have hK : D.uniform_forward_anchors.growthBound (wordPrepared hm C D w r) = K :=
    (D.uniform_forward_anchors.growthBound_sameShape _ _ prepSame.sameGrowthShape).symm
  have grows : PacketLabelGrowth c.O.family c.O.evaluation (M.prepare r) K := by
    rw [wordEvaluationMap_prepare]
    refine ⟨Hg, fun e he => (hg e he).mem_threshold _, ?_⟩
    rwa [hK] at growth
  have prepares : (M.prepare r).Refines W := by
    rw [wordEvaluationMap_prepare]
    exact refines
  have rates : CommonFar c.O.family c.O.family.threshold := by
    intro e he
    obtain ⟨t, ht, same⟩ := c.O.family_threshold_expressions e he
    rw [same]
    exact c.rateGap t ht
  have growEq := wordGrowth_sameShape hm C D w r₀ r same.sameGrowthShape K
  have sideMap := wordEvaluationMap_sideBeforeCeiling hm C D w r₀ r same K
  have sideTail := retainedSymbols_sideBeforeCeiling (retainedWordPacket hm C D w).1
    (retainedWordPacket hm C D w).2 l slot R₀ R sameR (wordGrowth hm C D w r K)
  have tailGrow := s.growth_sameShape R₀ R sameR.sameGrowthShape (wordGrowth hm C D w r K)
  have needs : need x ≤ W.minimumSideWeight := (sideBound ⟨x, hx, rfl⟩).trans side
  have payMap : M.sideNeed r K ≤ W.minimumSideWeight := by
    rw [← sideMap]
    exact (le_max_left _ _).trans needs
  have payTail : s.sideNeed R (M.growthTransport r K) ≤ W.minimumSideWeight := by
    rw [wordEvaluationMap_growth, ← sideTail, ← growEq]
    exact (le_max_right _ _).trans needs
  have upper : s.growth R (M.growthTransport r K) ≤ max 0 G := by
    rw [wordEvaluationMap_growth, ← tailGrow, ← growEq]
    exact (above (show exponent x ∈ exponent '' I from ⟨x, hx, rfl⟩)).trans (le_max_right _ _)
  obtain ⟨H, cH, estimate⟩ := M.owningSymbol_germ_bound_belowSide s c.O.family c.O.evaluation
    c.O.bounds rates R tail (fun _ hu => (List.not_mem_nil hu).elim) rfl rfl prepares grows payMap payTail
  obtain ⟨Hf, cHf, fringe⟩ := M.owningSymbol_germ_bound_on_owning_fringe s c.O.family c.O.evaluation
    c.O.bounds rates R tail (fun _ hu => (List.not_mem_nil hu).elim) rfl rfl prepares grows payMap payTail
  obtain ⟨H₁, cH₁, ready⟩ := c.atTargets
  obtain ⟨H₂, cH₂, _, window⟩ := exists_response_window c.O cH₁ ready
  obtain ⟨q₀, hq₀⟩ := exists_level_ready (F := F) (H := H₂) cH₂
  obtain ⟨q₁, hq₁⟩ := exists_level_ready (F := F) (H := H) (show CommonFar c.A H from cH)
  have symbolLabel : (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) ∈ R.labels := by
    have depth : l.val ≤ j.val := by
      have h := (List.mem_filter.mp hl).2
      simp only [decide_eq_true_eq, Fin.val_castSucc] at h
      exact h.le
    exact mem_symbolTailRequest_labels (n := n) (k := k) (b := b) (d := d) readLabel depth
  have word : u ∈ R.derivatives :=
    mem_symbolTailRequest_words (n := n) (k := k) (b := b) (l := l) (Λ := Λ w slot l) hu
  obtain ⟨q₂, hq₂⟩ := exists_level_ready (F := F) (H := Hf) (show CommonFar c.A Hf from cHf)
  refine (eventually_ge_atTop ⌈max (max q₀ q₁) q₂⌉₊).mono fun q hq => ?_
  have enough : max (max q₀ q₁) q₂ ≤ (q : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hq)
  have qle := le_of_max_le_left enough
  have target := targets q
  have start := window (i q) (z q) ⟨target.1, target.2.1, hq₀ q (le_of_max_le_left qle) _ _ target.2.2⟩
  have readyH := (c.O.ready_iff (i q) H (z q).re).mpr (hq₁ q (le_of_max_le_right qle) _ _ target.2.2)
  have readyF := (c.O.ready_iff (i q) Hf (z q).re).mpr (hq₂ q (le_of_max_le_right enough) _ _ target.2.2)
  have Z0 := ((c.O.family.test (i q)).geometry.scale_re_positive le_rfl (usable q).1).le
  constructor
  · refine (estimate (i q) sign j β symbolLabel u word (z q) (usable q) ⟨start, readyH⟩).trans ?_
    rw [← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right upper
      (add_nonneg Z0 ((c.O.family.test (i q)).path.enteringExceptional_nonnegative j)))
  · intro onSide
    apply (onSide.germBound (c.O.family.test (i q)) (usable q) _ _ _ _ _).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right upper Z0))
    intro y member re
    exact fringe (i q) sign j β symbolLabel u word y member
      (by rw [re]; exact ⟨start, readyF⟩)

#print axioms scheduledSymbolEstimates

end Hilbert16.CleanRoom.Route
