import Hilbert16.OwningSymbols.Pending.DerivItemFits
import Hilbert16.OwningSymbols.Pending.DerivLabelBounds
import Hilbert16.OwningSymbols.Pending.DerivTransitions
import Hilbert16.OwningSymbols.Pending.DerivDemandMono
import Hilbert16.OwningSymbols.Pending.DerivEvaluation
import Hilbert16.OwningSymbols.Pending.DerivDemandShape
import Hilbert16.OwningSymbols.Pending.DerivDemandSpec
import Hilbert16.OwningSymbols.Pending.DerivEvalWeaken
import Hilbert16.OwningSymbols.Pending.DerivFormula
import Hilbert16.OwningSymbols.Pending.DerivGrowth
import Hilbert16.OwningSymbols.Pending.OpenDerivDemandFloor
/-!
# Independent derivatives of tails

The independent derivative of a tail beginning at band `p` is a tail: its atlas is the
derivative atlas (slot derivatives of the raws plus the mixed fiber products with the owning
symbols), its tree the formal monomial rule. A request is answered by the tail at the
slot-extended tail request and by every symbol at its request.
Source: 04-calculus.tex:245–313,356–402.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A tail whose bounds are available with every transition at the source truncation of its
tree, the truncation a plan fixes before any family. Source: 04-calculus.tex:101–127,356–402. -/
def PacketTailCore.SourceTruncated {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {root : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π root) : Prop :=
  ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (hG : TailUsesGuarded R)
    (W : PacketRequest m n k b) (hW : (T.demand R hR).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
    PacketLabelGrowth A E (T.demand R hR) K → T.sideNeed R K ≤ R.minimumSideWeight →
      ∃ TB : TailBoundsOn (tailRequested p π R) T.atlas A E B
        (fun a => T.evaluate R hR W hW (A.test a) (E a)),
        ∀ t ht, (TB.transition t ht).truncation =
          sourcePrefixTruncation T.atlas.tree t.sign t.band t.prefixValues t.budget

section

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
  (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)

theorem symSideNeed_le (R : PacketRequest m n k b) (K : ℝ) (q : Fin m) (h : p ≤ q) :
    (σ q h).sideNeed (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R) K ≤
      ∑ q' : Fin m, |symSideNeed T slot σ R K q'| := by
  have h1 : (σ q h).sideNeed (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R) K =
      symSideNeed T slot σ R K q := by
    unfold symSideNeed
    rw [dif_pos h]
  rw [h1]
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun q' => |symSideNeed T slot σ R K q'|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ q))

/-- The selected tail and symbol bounds pay for the two factors on
each actual mixed derivative term. The finite requests precede the family.
Source: 03-separation.tex:91–147,174–205 and 04-calculus.tex:245–313,356–402,407–429. -/
def DerivativeProductControl : Prop :=
  ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R), TailUsesGuarded R →
    ∀ (W : PacketRequest m n k b) (hW : (derivLeafDemand T slot σ R hR).Refines W)
      (ι : Type) (A : ControlledPacketTests F b W ι)
      (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
      PacketLabelGrowth A E (derivLeafDemand T slot σ R hR) K →
      max (T.sideNeed (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R) K)
        (∑ q : Fin m, |symSideNeed T slot σ R K q|) ≤ R.minimumSideWeight →
      ∃ (TB : TailBoundsOn
            (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
            T.atlas A E B (fun a => T.evaluate _
              ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).tail R hR) W
              ((derivTailLeafDemand_refines T slot σ R hR).trans hW) (A.test a) (E a)))
        (TBs : ∀ q (h : p ≤ q), Blueprint.TailBoundsOn
          (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
          (σ q h).atlas A E B (fun a => (σ q h).evaluate _
            ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).symbol q h R) W
            (((derivDemand_spec T slot σ).symbol_refines R hR q h).trans
              ((derivDemand_refines_leaf T slot σ R hR).trans hW)) (A.test a) (E a))),
        ∀ q hq, Hilbert16.IndependentDerivatives.DerivativeMultiplierControl
          (symAtlas T.atlas σ) p π q (tailRequested p π R) TB.toTailLabelBoundsOn (TBs q hq)

end

end Hilbert16.OwningSymbols
