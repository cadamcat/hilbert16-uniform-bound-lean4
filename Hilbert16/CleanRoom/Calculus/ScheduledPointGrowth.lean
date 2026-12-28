import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NestedContours
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveFringeSymbolDemands
import Hilbert16.CleanRoom.Calculus.PositiveGrowthFixed
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.ScheduledFreeSymbol
import Hilbert16.CleanRoom.Calculus.ScheduledFringeEdge
import Hilbert16.CleanRoom.Calculus.ScheduledMixedGrowth
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolEstimates
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The mixed comparison on points with a paid entering cost

At the inner edge the fringe estimate applies by continuity. In
the band it suffices to absorb the exceptional cost in one copy
of the owning scale and a constant. Only a dependent symbol with
an earlier owner can require this comparison.
Source: `03-separation.tex:149–172`, `04-calculus.tex:356–402,494–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
  Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {hm : 0 < m} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {room : Set (ComplexSpace n)} {words : PacketRequest m n k b}

def PaidSymbolPoint (T : PacketTest F n b R) (sign : Bool) (j : Fin m) (z : ℂ) : Prop :=
  AtFringeEdge (T.geometry.room sign j) z ∨
    T.path.enteringExceptional j ≤ ((T.geometry.determination sign j).scale j z).re + 1 ∨
    ∀ l < j, l ∈ range F.freeNode

theorem paidSymbolPoint_of_fringe {T : PacketTest F n b R} {sign : Bool} {j : Fin m} {z : ℂ}
    (fr : z ∈ (T.geometry.room sign j).fringe) : PaidSymbolPoint T sign j z := Or.inl fr.2.1.le

def PaidBandGrowth (c : CoreConfiguration D S room words) (Dc : DerivativeChain C hm)
    (far : RateThreshold m) (G : ℝ) : Prop :=
  ∀ (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
    (∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign j ∧
      ForwardTarget c.A far (i q) (z q)) →
    (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) →
    (∀ q, PaidSymbolPoint (c.O.family.test (i q)) sign j (z q)) →
    BandFiberGrowthWith c Dc G sign j j i z

set_option maxHeartbeats 3700000 in
theorem scheduledPaidBandGrowth (D : PacketData C) (S : RoomComplexPathSupply C D)
    (hm : 0 < m) (positive : C.tree.array.IsPositive) (L : ℕ) :
    ∃ (G : ℝ) (asks : List (PacketRequest m n k b)) (J : ℕ) (U : Set (ComplexSpace n)) (floor : ℝ),
      0 ≤ G ∧ IsOpen U ∧ Blueprint.complexify b ∈ U ∧
      ∀ room words (c : CoreConfiguration D S room words), c.Asked → c.Demands asks →
        wordBound c.request' ≤ L →
        J ≤ (D.plan c.Q).working.jetOrder → J ≤ (D.plan c.Q).working.taylorOrder →
        (D.plan c.Q).working.ordinary.larger ⊆ U → floor ≤ (D.plan c.Q).working.minimumSideWeight →
        ∀ far, PaidBandGrowth c (retainedChain hm C D positive) far G := by
  let Dc := retainedChain hm C D positive
  obtain ⟨G, asks, J, U, sideFloor, G0, openU, centreU, estimate⟩ :=
    scheduledSymbolEstimates D hm positive S L
  refine ⟨2 * G, asks, J, U, sideFloor, mul_nonneg zero_le_two G0, openU, centreU, ?_⟩
  intro room words c asked pays len jet taylor inside side far sign j i z band levels paid
  intro w slot l short read α _ known reached pr u hu
  have earlier : l < j := by
    have hl := (List.mem_filter.mp read).2
    simpa only [decide_eq_true_eq, Fin.val_castSucc, Fin.lt_def] using hl
  have bound := estimate room words c jet taylor inside side asked pays sign j i z
    (fun q => (band q).1) (fun q => ⟨(band q).2.1, (band q).2.2.1, levels q⟩)
    w slot l (short.trans_le len) read pr.val.2 (mem_fringeSymbolLabels Dc len reached known pr) u (hu.trans len)
  refine ⟨Real.exp G, bound.mono fun q hq => ?_⟩
  rw [← Real.exp_add]
  have Z0 := ((c.O.family.test (i q)).geometry.scale_re_positive le_rfl (band q).1.1).le
  rcases paid q with fringe | cheap | free
  · exact (hq.2 fringe).trans (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg G0 Z0]))
  · exact hq.1.trans (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left cheap G0]))
  · exact (freeSymbol_after (retainedWordPacket hm C D w).2 slot (free l earlier) earlier sign pr.val.2
      _ _ u).trans (Real.one_le_exp (add_nonneg G0 (mul_nonneg (mul_nonneg zero_le_two G0) Z0)))

#print axioms scheduledPaidBandGrowth

end Hilbert16.CleanRoom.Route
