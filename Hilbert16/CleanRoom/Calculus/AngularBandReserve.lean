import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularReservedSourceFactors
import Hilbert16.CleanRoom.Calculus.AngularTailReserveTransport
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.Pending.BandBoundsFactors
import Hilbert16.IndependentDerivatives.SourceControls.Pending.TailFactorMonotone
import Hilbert16.IndependentDerivatives.SourceControls.SymbolBandRoot
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolEstimates
import Hilbert16.OwningSymbols.SymbolSourceOrigins
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.BandBounds
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.BandRootTransport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.BandTransitions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The common reserve of a finite band request

The installed band assembly reads the root and exactly the requested
child tails. A single finite depth controls their original source terms.
Source: 03-separation.tex:91–112,174–205; 04-calculus.tex:356–402,407–452.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
  {hi : i.val + 1 < m} {π : Space i.val} {g : Bool → LiftedFunction Tag (n + k)}

/-- The full root estimates keep a power of the original source reserve. -/
def BandRootReserveTransport {BD : BandData C D i hi π g} {BA : BandAtlas BD}
    (RE : BandRootEstimates BA) (depth : PacketRequest m n k b → ℕ) : Prop :=
  ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (hG : TailUsesGuarded R)
    (W : PacketRequest m n k b) (hW : (RE.demand R hR).Refines W) (ι : Type)
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E) (K : ℝ),
    PacketLabelGrowth A E (RE.demand R hR) K → RE.sideNeed R K ≤ R.minimumSideWeight →
      ∃ TB : Hilbert16.OwningSymbols.TailBoundsOn (bandPart i π R) BA.atlas A E B
          (fun a => RE.evaluate R hR W hW (A.test a) (E a)),
        TailSourceFactorOutput B TB.toTailLabelBoundsOn (B.joinReserve ^ depth R)

/-- Add the depths of the root and all requested children. -/
def bandReserveDepth (i : Fin m) (π : Space i.val) (depth : PacketRequest m n k b → ℕ)
    (childDepth : ℝ → PacketRequest m n k b → ℕ) (R : PacketRequest m n k b) : ℕ :=
  depth R + ∑ a ∈ (bandChildKeys i R).toFinset, childDepth a (childReq i π a R)

/-- Use the same selected full bounds for the root and each child in the
literal graft, and decrease only the certificate fraction to the common one. -/
theorem bandTail_reserveTransport {BD : BandData C D i hi π g}
    (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (depth : PacketRequest m n k b → ℕ) (childDepth : ℝ → PacketRequest m n k b → ℕ)
    (root : BandRootReserveTransport RE depth)
    (children : ∀ a, TailReserveTransport (BD.tail a) (childDepth a)) :
    TailReserveTransport (bandTailCoreOf BA RE) (bandReserveDepth i π depth childDepth) := by
  classical
  intro R hR hG W hW ι A E B K growth side
  let total := bandReserveDepth i π depth childDepth R
  have shrink {d : ℕ} (le : d ≤ total) : B.joinReserve ^ total ≤ B.joinReserve ^ d := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le le
    rw [hj, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg B.joinReserve_positive.le _)
      (pow_le_one₀ B.joinReserve_positive.le B.joinReserve_lt_one.le)
  have hrootDemand := bandRootDemand_refines BA RE R hR
  obtain ⟨Bre, hBre⟩ := root R hR hG W (hrootDemand.trans hW) ι A E B K
    (PacketLabelGrowth.of_refines hrootDemand growth) ((bandRootSideNeed_le BA RE R K).trans side)
  have child (a : ℝ) (ha : a ∈ bandChildKeys i R) :
      ∃ TB : Hilbert16.OwningSymbols.TailBoundsOn
        (tailRequested ⟨i.val + 1, hi⟩ (Fin.snoc π a) (childReq i π a R))
        (BD.tail a).atlas A E B
        (fun t => childEval BA RE R hR a ha W hW (A.test t) (E t)),
        TailSourceFactorOutput B TB.toTailLabelBoundsOn (B.joinReserve ^ childDepth a (childReq i π a R)) := by
    have hdemand := bandChildDemand_refines BA RE R hR a ha
    exact children a (childReq i π a R) (bandChildRequest_prefix i hi π a R)
      (bandChildRequest_guarded hG a) W (hdemand.trans hW) ι A E B K
      (PacketLabelGrowth.of_refines hdemand growth) ((bandChildSideNeed_le BA RE R K a ha).trans side)
  let Bch := fun a ha => (child a ha).choose
  have hrootLe : depth R ≤ total := Nat.le_add_right ..
  have hchildLe (a : ℝ) (ha : a ∈ bandChildKeys i R) :
      childDepth a (childReq i π a R) ≤ total := by
    have hmem : a ∈ (bandChildKeys i R).toFinset := List.mem_toFinset.mpr ha
    exact (Finset.single_le_sum (f := fun a => childDepth a (childReq i π a R))
      (fun a _ => Nat.zero_le _) hmem).trans (Nat.le_add_left _ _)
  have h0 := pow_nonneg B.joinReserve_positive.le total
  refine ⟨bandBoundsFromInputs BA RE R hR W hW ι A E B Bre Bch, ?_⟩
  exact bandBoundsFromInputs_factor_output BA RE R hR W hW ι A E B Bre Bch
    (B.joinReserve ^ total) (hBre.mono h0 (shrink hrootLe))
    (fun a ha => (child a ha).choose_spec.mono h0 (shrink (hchildLe a ha)))

section

variable {BD₀ BD₁ : BandData C D i hi π g} {BA₀ : BandAtlas BD₀} {BA₁ : BandAtlas BD₁}

/-- The first child levels have the same raw functions. The original source
certificate transfers with the selected root bounds and cuts. -/
theorem bandRootEstimatesTransport_reserve (Q : BandRootEstimates BA₀)
    (hraw : ∀ sign (α : PacketLabel m), α.1.val ≤ i.val + 1 →
      BA₁.atlas.raw sign α = BA₀.atlas.raw sign α)
    (hchildren : ∀ sign (j : Fin m) (α : Space j.val), j = i →
      BA₁.atlas.tree.children sign j α = BA₀.atlas.tree.children sign j α)
    {depth : PacketRequest m n k b → ℕ} (source : BandRootReserveTransport Q depth) :
    BandRootReserveTransport (bandRootEstimatesTransport Q hraw hchildren) depth := by
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨T, retained⟩ := source R hR hG W hW ι A E B K hK hside
  let L := fun a => Q.evaluate R hR W hW (A.test a) (E a)
  refine ⟨bandBoundsTransport A E B L (i.val + 1) hraw
    (bandPart_label_le R) (bandPart_use_le R) T ?_, ?_⟩
  · intro t ht
    have hb := bandPart_transition_band R t ht
    exact bandTransitionTransport A E L (i.val + 1) hraw
      (bandPart_label_le R) (bandPart_use_le R) t T.transitionThreshold T.transitionConstant
      (by rw [hb]) (hchildren t.sign t.band t.prefixValues hb) (T.transition t ht)
  · exact ⟨retained.factor_nonnegative, retained.common_precision,
      retained.reserve_dominates, retained.sources_retained⟩

end

/-- The selected dependent symbol's root consumes one original source
reserve on its exact supported terms. -/
theorem symbolBandRoot_reserveTransport
    (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
    (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ slot' : ComplexDerivativeSlot (n + k),
      SymbolTail C D q slot')
    (hsource : LaterSlotSources C D i hi slot σ) (hdep : i ∉ Set.range F.freeNode)
    (BA : BandAtlas (symbolBandData C D i hi slot σ hsource)) :
    BandRootReserveTransport (symbolBandRootEstimatesOf C D i hi slot σ hsource hdep BA)
      (fun _ => 1) := by
  intro R hR hG W hW ι A E B K hK hside
  let selected := symbolBandRootBoundsOf C D i hi slot σ hsource hdep BA
    R hR hG W hW ι A E B K hK hside
  have h := retainedOrigins_reserve_factors B selected.val.toTailLabelBoundsOn selected.property
  rw [← pow_one B.joinReserve] at h
  exact ⟨selected.val, h⟩

#print axioms bandTail_reserveTransport
#print axioms bandRootEstimatesTransport_reserve
#print axioms symbolBandRoot_reserveTransport

end Hilbert16.CleanRoom
