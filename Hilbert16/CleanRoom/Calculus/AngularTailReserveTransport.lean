import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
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
import Hilbert16.CleanRoom.Calculus.AngularSourceReserve
import Hilbert16.IndependentDerivatives.Pending.FringeTail
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.SourceControls.Pending.FringeTailFactors
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SharedTailFactors
import Hilbert16.IndependentDerivatives.SourceControls.Pending.TailFactorMonotone
import Hilbert16.IndependentDerivatives.SourceControls.SharedTailBounds
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
/-! # Source factors from the numerical reserve of the original reply

Each finite tail calculation can read the original reply's reserve.
The depth counts multiplicative steps in its finite calculation. Its
original source losses still permit every positive numerical loss level.
Source: 03-separation.tex:91–112,174–205; 04-calculus.tex:407–429,513–527.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}

/-- The selected full tail bounds retain the source fraction determined
by the original reply's reserve and the finite construction depth. -/
def TailReserveTransport (T : PacketTailCore C D p π g) (depth : PacketRequest m n k b → ℕ) : Prop :=
  ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (hG : TailUsesGuarded R)
    (W : PacketRequest m n k b) (hW : (T.demand R hR).Refines W) (ι : Type)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (K : ℝ),
    PacketLabelGrowth A E (T.demand R hR) K → T.sideNeed R K ≤ R.minimumSideWeight →
      ∃ TB : Hilbert16.OwningSymbols.TailBoundsOn (tailRequested p π R) T.atlas A E B
          (fun i => T.evaluate R hR W hW (A.test i) (E i)),
        TailSourceFactorOutput B TB.toTailLabelBoundsOn (B.joinReserve ^ depth R)

/-- The selected source truncations accompany the bounds chosen at the
original reply's reserve. -/
def TruncatedTailReserveTransport (T : PacketTailCore C D p π g)
    (depth : PacketRequest m n k b → ℕ) : Prop :=
  ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (hG : TailUsesGuarded R)
    (W : PacketRequest m n k b) (hW : (T.demand R hR).Refines W) (ι : Type)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (K : ℝ),
    PacketLabelGrowth A E (T.demand R hR) K → T.sideNeed R K ≤ R.minimumSideWeight →
      ∃ TB : Hilbert16.OwningSymbols.TailBoundsOn (tailRequested p π R) T.atlas A E B
          (fun i => T.evaluate R hR W hW (A.test i) (E i)),
        TailSourceFactorOutput B TB.toTailLabelBoundsOn (B.joinReserve ^ depth R) ∧
          ∀ t ht, (TB.transition t ht).truncation =
            sourcePrefixTruncation T.atlas.tree t.sign t.band t.prefixValues t.budget

/-- The actual owning symbol reads its source depth on the same full
shared tail bounds. -/
def SymbolReserveTransport {slot : ComplexDerivativeSlot (n + k)} (S : OwningDerivativeSymbol C p slot)
    (depth : PacketRequest m n k b → ℕ) : Prop :=
  ∀ (R : PacketRequest m n k b) (hR : TailRequest p R) (hG : TailUsesGuarded R)
    (W : PacketRequest m n k b) (hW : (S.demand R hR).Refines W) (ι : Type)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (K : ℝ),
    PacketLabelGrowth A E (S.demand R hR) K → S.sideNeed R K ≤ R.minimumSideWeight →
      ∃ TB : Blueprint.TailBoundsOn (requestedTailRequest p R) S.atlas A E B
          (fun i => S.evaluate R hR W hW (A.test i) (E i)),
        SharedTailSourceFactorOutput B TB (B.joinReserve ^ depth R)

/-- The literal conversion from a tail to its owning symbol keeps the
stronger certificate, as well as the original labels and source terms. -/
theorem SymbolReserveTransport.of_tail {slot : ComplexDerivativeSlot (n + k)} (S : SymbolTail C D p slot)
    {depth : PacketRequest m n k b → ℕ} (source : TailReserveTransport S.toPacketTailCore depth) :
    SymbolReserveTransport S.toSymbol depth := by
  intro R hR hG W hW ι A E B K growth side
  obtain ⟨TB, certificate⟩ := source R (TailRequest.toPrefix hR) hG W hW ι A E B K growth side
  exact ⟨sharedTailBoundsOf TB, (sharedTailBoundsOf_factor_output TB certificate).1⟩

/-- Retain the canonical truncations and the stronger source fraction on
the literal fringe restriction of the selected tail. -/
theorem fringeTail_truncatedReserveTransport {hm : 0 < m} {g : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D ⟨0, hm⟩ 0 g) {depth : PacketRequest m n k b → ℕ}
    (hT : TruncatedTailReserveTransport T depth) :
    TruncatedTailReserveTransport (fringeTailCoreOf hm T)
      (fun R => depth (fringeTailSourceRequest T.atlas R)) := by
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨TB, hTB, htr⟩ := hT (fringeTailSourceRequest T.atlas R) (rootTailRequest hm _)
    (fringeTailSourceRequest_guarded T.atlas hG) W hW ι A E B K hK hside
  let hl := (fringeTailSourceRequest_refines hm T.atlas R).1
  have hu : ∀ u ∈ (tailRequested (⟨0, hm⟩ : Fin m) 0 R).domainUses,
      u ∈ (tailRequested ⟨0, hm⟩ 0 (fringeTailSourceRequest T.atlas R)).domainUses := by
    intro u h
    change u ∈ R.domainUses at h
    exact List.mem_append_left _ h
  exact ⟨fringeTailBoundsRestrict hl hu le_rfl (fun _ h => h) (fun _ h => h) TB,
    (fringeTailBoundsRestrict_factor_output (S' := tailRequested ⟨0, hm⟩ 0 R)
      hl hu le_rfl (fun _ h => h) (fun _ h => h) TB hTB).1, htr⟩

/-- Increasing the depth only weakens the fraction retained by a source.
The selected tail bounds and source identities remain the same. -/
theorem TailReserveTransport.monoDepth {T : PacketTailCore C D p π g}
    {d d' : PacketRequest m n k b → ℕ} (h : TailReserveTransport T d) (larger : ∀ R, d R ≤ d' R) :
    TailReserveTransport T d' := by
  intro R hR hG W hW ι A E B K growth side
  obtain ⟨TB, certificate⟩ := h R hR hG W hW ι A E B K growth side
  have le : B.joinReserve ^ d' R ≤ B.joinReserve ^ d R := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (larger R)
    rw [hj, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg B.joinReserve_positive.le _) (pow_le_one₀
      B.joinReserve_positive.le B.joinReserve_lt_one.le)
  exact ⟨TB, certificate.mono (pow_nonneg B.joinReserve_positive.le _) le⟩

/-- A tail formed by a direct copying of its original sources has depth
zero. This also applies to the free and zero tails. -/
theorem tailReserveTransport_of_unit {T : PacketTailCore C D p π g}
    (unit : TailFactorTransport T (fun _ => 1)) : TailReserveTransport T (fun _ => 0) := by
  intro R hR hG W hW ι A E B K growth side
  obtain ⟨bounds, source⟩ := unit R hR hG W hW ι A E B K growth side
  exact ⟨bounds, by simpa only [pow_zero] using source⟩

/-- For any finite bound on the number of multiplication estimates,
raising the original reserve budgets the same fixed fraction of its
precision for each length within that bound. -/
theorem exists_raisedSourceReserve (N : ℕ) {θ : ℝ} (hθ : θ < 1)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : DifferentiatedPacketBounds A E) :
    ∃ (r : ℝ) (r1 : r < 1), ∀ d : ℕ, d ≤ N → θ ≤ (B.raiseReserve r r1).joinReserve ^ d := by
  obtain ⟨r, r0, r1, retained⟩ := exists_source_retention N hθ
  refine ⟨r, r1, fun d le => retained.trans ?_⟩
  have exactBound : r ^ N ≤ r ^ d := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le le
    rw [hj, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg r0.le _) (pow_le_one₀ r0.le r1.le)
  exact exactBound.trans (pow_le_pow_left₀ r0.le (B.le_raiseReserve r r1) _)

#print axioms SymbolReserveTransport.of_tail
#print axioms fringeTail_truncatedReserveTransport
#print axioms TailReserveTransport.monoDepth
#print axioms tailReserveTransport_of_unit
#print axioms exists_raisedSourceReserve

end Hilbert16.CleanRoom
