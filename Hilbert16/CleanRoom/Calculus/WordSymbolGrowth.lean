import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsRead
import Hilbert16.CleanRoom.Calculus.SymbolCeilingRequests
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WordSymbolDemands
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The symbols of the words evaluated on a family of the packet, with their growth

A family of the packet whose request contains the preparation along a word of a request `r` of the packet of the word, and
whose labels of that preparation grow, carries an evaluation of the packet of the word on the same tests, with the same lifts,
whose labels of `r` grow: each letter is one kept derivative, evaluated on the overlay of its request and transported in growth
(`exists_wordEvaluation`). The growth constant along the word reads only the shape of `r` (`wordGrowth_sameShape`).

At the end of the word the symbol of a band is evaluated, and the tail labels of its tail request grow
(`exists_wordSymbolTailGrowth`). On a response whose labels asked by its working request grow at the growth bound of the datum
with a threshold of rates and gaps (the growth clause of the continuation), with the working request containing the items of the
member of `E` and its orders and rooms, the constant is fixed by the member: the growth bound of the datum at the member, carried
along the word, and the symbol's growth constant at the fixed tail request (`exists_wordSymbolTailGrowth_of_asked`).
Source: `03-separation.tex:93–103,149–156`; `04-calculus.tex:95–127,245–313,356–402,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

variable (hm : 0 < m)

/-- The growth constant of a request of the packet of a word, from a growth constant of its preparation along the word. -/
def wordGrowth (C : PacketCore Tag F n b) (D : PacketData C) :
    List (ComplexDerivativeSlot (n + k)) → PacketRequest m n k b → ℝ → ℝ
  | [], _, K => K
  | slot :: w, r, K => (wordKept hm C D w slot).evaluationMap.growthTransport r
      (wordGrowth C D w ((wordKept hm C D w slot).evaluationMap.prepare r) K)

/-- The growth constant along a word reads only the shape of the request. -/
theorem wordGrowth_sameShape (C : PacketCore Tag F n b) (D : PacketData C) :
    ∀ (w : List (ComplexDerivativeSlot (n + k))) (r r' : PacketRequest m n k b), r.SameGrowthShape r' → ∀ K : ℝ,
      wordGrowth hm C D w r K = wordGrowth hm C D w r' K
  | [], _, _, _, _ => rfl
  | slot :: w, r, r', h, K => by
    have inv := (wordKept hm C D w slot).evaluationMap.growthControlInvariant r r' h
    change (wordKept hm C D w slot).evaluationMap.growthTransport r
        (wordGrowth hm C D w ((wordKept hm C D w slot).evaluationMap.prepare r) K) =
      (wordKept hm C D w slot).evaluationMap.growthTransport r'
        (wordGrowth hm C D w ((wordKept hm C D w slot).evaluationMap.prepare r') K)
    rw [wordGrowth_sameShape C D w _ _ inv.2 K]
    exact inv.1 _

/-- A family of the packet whose request contains the preparation along a word of a request `r`, and whose labels of that
preparation grow, carries an evaluation of the packet of the word on the same tests at a request refined by `r`, with the same
lifts, whose labels of `r` grow with the constant carried along the word.
Source: `04-calculus.tex:95–127,245–313,356–402`. -/
theorem exists_wordEvaluation (C : PacketCore Tag F n b) (D : PacketData C) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i)) :
    ∀ (w : List (ComplexDerivativeSlot (n + k))) (r : PacketRequest m n k b), (wordPrepared hm C D w r).Refines W →
      ∀ K : ℝ, PacketLabelGrowth A E (wordPrepared hm C D w r) K →
      ∃ (O : PacketRequest m n k b) (_ : r.Refines O) (A' : ControlledPacketTests F b O ι)
        (E' : ∀ i, PacketEvaluation (retainedWordPacket hm C D w).1 (A'.test i)),
        (∀ i, SameTests (A'.test i) (A.test i)) ∧ (∀ i, (E' i).lift = (E i).lift) ∧
        PacketLabelGrowth A' E' r (wordGrowth hm C D w r K)
  | [], r, hr, K, g => ⟨W, hr, A, E, fun _ => ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, fun _ => rfl, g⟩
  | slot :: w, r, hr, K, g => by
    obtain ⟨O, hO, A', E', same, lifts, g'⟩ :=
      exists_wordEvaluation C D A E w ((wordKept hm C D w slot).evaluationMap.prepare r) hr K g
    have hOv := PacketRequest.overlay_refines_right (((wordKept hm C D w slot).evaluationMap.refines r).trans hO)
    refine ⟨r.overlay O,
      PacketRequest.overlay_refines_left r.refines_refl (((wordKept hm C D w slot).evaluationMap.refines r).trans hO),
      A'.weaken hOv rfl, fun i => (wordKept hm C D w slot).evaluationMap.evaluateOverlay hO (E' i), fun i => ?_,
      fun i => ?_, ?_⟩
    · exact SameTests.trans (show SameTests ((A'.weaken hOv rfl).test i) (A'.test i) from
        ⟨rfl, rfl, rfl, rfl, fun sign j => (A'.test i).weaken_room_of_backstep hOv rfl sign j⟩) (same i)
    · exact ((wordKept hm C D w slot).evaluationMap.evaluateOverlay_lift hO (E' i)).trans (lifts i)
    · exact (wordKept hm C D w slot).evaluationMap.growthOfBase ι r O hO A' E' r _ (PacketRequest.GrowthExtension.refl r) g'

/-- The symbol of band `l` at a slot of the packet of a word, evaluated along the word on a family of the packet whose request
contains its demand at a tail request `R` prepared along the word and whose labels of that preparation grow: its tail labels of
`R` grow on the same tests, with the same lifts.
Source: `04-calculus.tex:95–127,245–313,356–402`. -/
theorem exists_wordSymbolTailGrowth (C : PacketCore Tag F n b) (D : PacketData C) (w : List (ComplexDerivativeSlot (n + k)))
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin m) (R : PacketRequest m n k b) (hR : TailRequest l R)
    {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (hW : (wordPrepared hm C D w ((wordSymbol hm C D w slot l).demand R hR)).Refines W) (K : ℝ)
    (g : PacketLabelGrowth A E (wordPrepared hm C D w ((wordSymbol hm C D w slot l).demand R hR)) K) :
    ∃ (O : PacketRequest m n k b) (hO : ((wordSymbol hm C D w slot l).demand R hR).Refines O)
      (A' : ControlledPacketTests F b O ι) (E' : ∀ i, PacketEvaluation (retainedWordPacket hm C D w).1 (A'.test i)),
      (∀ i, SameTests (A'.test i) (A.test i)) ∧ (∀ i, (E' i).lift = (E i).lift) ∧
      TailLabelGrowth R (requestedTailRequest l R) (wordSymbol hm C D w slot l).atlas A'
        (fun i => (wordSymbol hm C D w slot l).evaluate R hR O hO (A'.test i) (E' i))
        ((wordSymbol hm C D w slot l).growth R
          (wordGrowth hm C D w ((wordSymbol hm C D w slot l).demand R hR) K)) := by
  obtain ⟨O, hO, A', E', same, lifts, g'⟩ :=
    exists_wordEvaluation hm C D A E w ((wordSymbol hm C D w slot l).demand R hR) hW K g
  exact ⟨O, hO, A', E', same, lifts,
    (wordSymbol hm C D w slot l).growthOfBase R hR O hO ι A' E' R hR _ (PacketRequest.GrowthExtension.refl R) g'⟩

/-- The growth clause of the continuation on a family: every request whose labels and uses its working request contains has
its labels grow at the growth bound of the datum, beyond a threshold of rates and gaps. -/
def AskedGrowth {C' : PacketCore Tag F n b} (D : PacketData C') {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C' (A.test i)) : Prop :=
  ∀ L : PacketRequest m n k b, L.labels ⊆ W.labels → (∀ u ∈ L.domainUses, u ∈ W.domainUses) →
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, Hilbert16.CleanRoom.RateGapExpression e.1) ∧
      PacketLabelGrowthAt A E L H (D.uniform_forward_anchors.growthBound L)

/-- On a family of the packet with the growth clause of the continuation, whose request contains the items of a member of `E`,
its orders and its rooms (through the thresholds of the members), the symbol of the member evaluated along the word has the
growth of its tail labels with the constant fixed by the member: the symbol's growth constant at the fixed tail request, of the
growth bound of the datum at the member carried along the word.
Source: `03-separation.tex:93–103,149–156`; `04-calculus.tex:95–127,245–313,356–402,494–537`. -/
theorem exists_wordSymbolTailGrowth_of_asked (C : PacketCore Tag F n b) (D : PacketData C)
    (Λ : Finset (Bool × PacketLabel m)) (d : ℕ) (w : List (ComplexDerivativeSlot (n + k)))
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin m) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i)) (asked : AskedGrowth D A E)
    (inW : DemandsIn (wordSymbolDemand hm C D Λ d w slot l) W)
    (hW : (wordSymbolDemandAt hm C D Λ d w slot l W).Refines W) :
    ∃ (O : PacketRequest m n k b)
      (hO : ((wordSymbol hm C D w slot l).demand (withCeilingOf (symbolTailRequest l Λ d) W)
        (tailRequest_withCeilingOf W (symbolTailRequest_tail l Λ d))).Refines O)
      (A' : ControlledPacketTests F b O ι) (E' : ∀ i, PacketEvaluation (retainedWordPacket hm C D w).1 (A'.test i)),
      (∀ i, SameTests (A'.test i) (A.test i)) ∧ (∀ i, (E' i).lift = (E i).lift) ∧
      TailLabelGrowth (withCeilingOf (symbolTailRequest l Λ d) W)
        (requestedTailRequest l (withCeilingOf (symbolTailRequest l Λ d) W)) (wordSymbol hm C D w slot l).atlas A'
        (fun i => (wordSymbol hm C D w slot l).evaluate _ (tailRequest_withCeilingOf W (symbolTailRequest_tail l Λ d)) O hO
          (A'.test i) (E' i))
        ((wordSymbol hm C D w slot l).growth (symbolTailRequest l Λ d)
          (wordGrowth hm C D w ((wordSymbol hm C D w slot l).demand (symbolTailRequest l Λ d) (symbolTailRequest_tail l Λ d))
            (D.uniform_forward_anchors.growthBound (wordSymbolDemand hm C D Λ d w slot l)))) := by
  set s := wordSymbol hm C D w slot l with hs
  set R₀ : PacketRequest m n k b := symbolTailRequest l Λ d with hR₀
  have hR₀t : TailRequest l R₀ := symbolTailRequest_tail l Λ d
  have hRt : TailRequest l (withCeilingOf R₀ W) := tailRequest_withCeilingOf W hR₀t
  -- the demand at the ceiling of `W` agrees before the ceiling with the demand at the fixed request
  have same0 : (s.demand R₀ hR₀t).SameBeforeCeiling (s.demand (withCeilingOf R₀ W) hRt) :=
    retainedSymbols_ceilingRead (retainedWordPacket hm C D w).1 (retainedWordPacket hm C D w).2 l slot R₀
      (withCeilingOf R₀ W) hR₀t hRt (sameBeforeCeiling_withCeilingOf R₀ W)
  have same : (wordSymbolDemand hm C D Λ d w slot l).SameBeforeCeiling (wordSymbolDemandAt hm C D Λ d w slot l W) :=
    wordPrepared_sameBeforeCeiling hm C D w _ _ same0
  have shape : (wordSymbolDemandAt hm C D Λ d w slot l W).SameGrowthShape (wordSymbolDemand hm C D Λ d w slot l) :=
    ⟨same.labels, same.domainUses, same.transitions, same.derivatives⟩
  -- the growth clause at the fixed member, read at the member at the ceiling of `W`
  obtain ⟨H, gap, growth⟩ := asked (wordSymbolDemand hm C D Λ d w slot l) inW.labels inW.uses
  have g : PacketLabelGrowth A E (wordSymbolDemandAt hm C D Λ d w slot l W)
      (D.uniform_forward_anchors.growthBound (wordSymbolDemand hm C D Λ d w slot l)) :=
    PacketLabelGrowth.of_sameShape shape
      ⟨H, fun e he => by
        obtain ⟨t, ht, et⟩ := Hilbert16.CleanRoom.RateGapExpression.mem_threshold A (gap e he)
        exact ⟨t, ht, et⟩, growth⟩
  obtain ⟨O, hO, A', E', sameT, lifts, tail⟩ :=
    exists_wordSymbolTailGrowth hm C D w slot l (withCeilingOf R₀ W) hRt A E hW _ g
  refine ⟨O, hO, A', E', sameT, lifts, ?_⟩
  have shape0 : (s.demand (withCeilingOf R₀ W) hRt).SameGrowthShape (s.demand R₀ hR₀t) :=
    ⟨same0.labels, same0.domainUses, same0.transitions, same0.derivatives⟩
  have shapeR : (withCeilingOf R₀ W).SameGrowthShape R₀ := ⟨rfl, rfl, rfl, rfl⟩
  rw [s.growth_sameShape _ _ shapeR, wordGrowth_sameShape hm C D w _ _ shape0] at tail
  exact tail

#print axioms wordGrowth_sameShape
#print axioms exists_wordEvaluation
#print axioms exists_wordSymbolTailGrowth
#print axioms exists_wordSymbolTailGrowth_of_asked

end Hilbert16.CleanRoom.JointGrowth
