import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.BandBackstep
import Hilbert16.IndependentDerivatives.SourceControls.BandSourceFactors
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.ElementaryBackstep
import Hilbert16.IndependentDerivatives.SourceControls.FreeTail
import Hilbert16.IndependentDerivatives.SourceControls.FreeTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.BandFactorMinimum
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesFactorChoices
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SymbolSeriesSources
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.SymbolBandRoot
import Hilbert16.IndependentDerivatives.SourceControls.SymbolTransport
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.Pending.BandAtlas
import Hilbert16.OwningSymbols.Pending.BandNonneg
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.FreeSymbolAtlas
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
/-! # Owning derivative symbols with retained source suppliers

Source: 03-separation.tex:174–204; 04-calculus.tex:315–354,356–402,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Construct one symbol tail from the same certified later tails. The root
and actual coefficient suppliers are joined at the positive factor of each
finite request, before its controlled family is chosen. The original finite formulas are retained on longer
backward intervals, 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,315–354,356–402. -/
theorem symbolTail_step_with_source_controls
    (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (slot : ComplexDerivativeSlot (n + k))
    (later : ∀ (q : Fin m), i < q → ∀ s : ComplexDerivativeSlot (n + k),
      ∃ T : SymbolTail C D q s, ∃ theta : PacketRequest m n k b → ℝ,
        (∀ R, 0 < theta R) ∧ TailFactorTransport T.toPacketTailCore theta ∧ TailBackstepStable T.toPacketTailCore) :
    ∃ T : SymbolTail C D i slot, ∃ theta : PacketRequest m n k b → ℝ,
      (∀ R, 0 < theta R) ∧ TailFactorTransport T.toPacketTailCore theta ∧ TailBackstepStable T.toPacketTailCore := by
  classical
  by_cases hfree : i ∈ Set.range F.freeNode
  · obtain ⟨l, hl⟩ := hfree
    obtain ⟨V⟩ := freeSymbolAtlas_exists C i slot l hl
    exact ⟨freeSymbolTailOfAtlas C D i slot l hl V, fun _ => 1, fun _ => zero_lt_one,
      freeSymbolTail_factorTransport C D i slot l hl V, freeSymbol_backstep C D i slot l hl V⟩
  · by_cases hi : i.val + 1 < m
    · let selected := fun (q : Fin m) (hq : nextBand i hi ≤ q)
          (s : ComplexDerivativeSlot (n + k)) =>
        later q (Fin.lt_iff_val_lt_val.mpr (by
          have := Fin.le_iff_val_le_val.mp hq
          simp only [nextBand] at this
          omega)) s
      let σ := fun q hq s => (selected q hq s).choose
      have hsource : LaterSlotSources C D i hi slot σ :=
        fun q h => (selected q h slot).choose_spec
      obtain ⟨BA, hpath⟩ := bandAtlas_exists_path (symbolBandData C D i hi slot σ hsource)
      let RE := symbolBandRootEstimatesOf C D i hi slot σ hsource hfree BA
      obtain ⟨thetaChild, hpositiveChild, hchild⟩ := tailSeriesSourceFactors_exists
        (symbolSeries C D i hi slot σ hsource)
        (symbolSeries_source_controls C D i hi slot σ hsource)
      let T : SymbolTail C D i slot := {
        toPacketTailCore := bandTailCoreOf BA RE
        nonneg := bandAtlas_nonneg BA (symbolBandData_nonneg C D i hi slot σ hsource)
        zero_reachable := fun sign j hj => hpath sign j (Fin.lt_def.mp hj)
        keeps := bandTailCoreOf_keepsOrders BA RE }
      refine ⟨T, bandSourceFactor i 0 (fun _ => (1 / 2 : ℝ)) thetaChild, ?_, ?_, ?_⟩
      · intro R
        exact (bandSourceFactor_spec i 0 (fun _ => (1 / 2 : ℝ)) thetaChild R
          (by norm_num) (fun a _ => hpositiveChild a (childReq i 0 a R))).1
      · exact bandTail_factorTransport BA RE (fun _ => (1 / 2 : ℝ)) thetaChild
          (fun _ => by norm_num) hpositiveChild
          (symbolBandRoot_factorTransport C D i hi slot σ hsource hfree BA) hchild
      · exact bandTail_backstep BA RE (symbolBandRoot_backstep C D i hi slot σ hsource hfree BA)
          (tailSeries_backstep (symbolSeries_source_controls C D i hi slot σ hsource))
    · obtain ⟨q, hiq, _, _⟩ := F.leading i hfree
      have := Fin.lt_iff_val_lt_val.mp hiq
      have := q.isLt
      omega

/-- Descending through the bands constructs actual symbol tails with their
positive early source factors, retaining each chosen tail in the next step. The original finite formulas are retained on longer
backward intervals, 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,315–354,356–402. -/
theorem symbolTail_all_with_source_controls
    (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) :
    ∃ T : SymbolTail C D i slot, ∃ theta : PacketRequest m n k b → ℝ,
      (∀ R, 0 < theta R) ∧ TailFactorTransport T.toPacketTailCore theta ∧ TailBackstepStable T.toPacketTailCore := by
  suffices h : ∀ d : ℕ, ∀ i : Fin m, m - i.val ≤ d →
      ∀ slot : ComplexDerivativeSlot (n + k),
        ∃ T : SymbolTail C D i slot, ∃ theta : PacketRequest m n k b → ℝ,
          (∀ R, 0 < theta R) ∧ TailFactorTransport T.toPacketTailCore theta ∧ TailBackstepStable T.toPacketTailCore from
    h m i (Nat.sub_le _ _) slot
  intro d
  induction d with
  | zero =>
    intro i hi
    have := i.isLt
    omega
  | succ d ih =>
    intro i hi slot
    refine symbolTail_step_with_source_controls C D i slot (fun q hq s => ih q ?_ s)
    have := Fin.lt_iff_val_lt_val.mp hq
    have := q.isLt
    omega

/-- Select the actual owning symbols and their source factors together.
Conversion to shared symbol bounds uses the same selected tails throughout. -/
theorem owningDerivativeSymbols_with_source_controls
    (C : PacketCore Tag F n b) (D : PacketData C) :
    ∃ S : OwningDerivativeSymbols C,
      ∃ theta : Fin m → ComplexDerivativeSlot (n + k) → PacketRequest m n k b → ℝ,
        (∀ i slot R, 0 < theta i slot R) ∧
        ∀ i slot, OwningSymbolFactorTransport (S i slot) (theta i slot) := by
  classical
  let selected := fun i slot => symbolTail_all_with_source_controls C D i slot
  let T := fun i slot => (selected i slot).choose
  let theta := fun i slot => (selected i slot).choose_spec.choose
  refine ⟨fun i slot => (T i slot).toSymbol, theta, ?_, ?_⟩
  · intro i slot R
    exact (selected i slot).choose_spec.choose_spec.1 R
  · intro i slot
    exact symbolTail_factorTransport (T i slot) (theta i slot)
      (selected i slot).choose_spec.choose_spec.2.1

/-- Select the owning symbols together with their positive factors before
forming the finite derivative products, 03-separation.tex:91–112,174–205
and 04-calculus.tex:356–402,407–429. The original finite formulas are retained on longer
backward intervals, 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,315–354,356–402. -/
theorem owningSymbols_with_factorTransport (C : PacketCore Tag F n b) (D : PacketData C) :
    ∃ S : OwningDerivativeSymbols C, ∀ slot q, ∃ theta : PacketRequest m n k b → ℝ,
      (∀ R, 0 < theta R) ∧ OwningSymbolFactorTransport (S q slot) theta ∧
      SymbolBackstepStable (S q slot) := by
  let chosen := symbolTail_all_with_source_controls C D
  refine ⟨fun q slot => (chosen q slot).choose.toSymbol, ?_⟩
  intro slot q
  obtain ⟨theta, hpos, hsrc, stable⟩ := (chosen q slot).choose_spec
  exact ⟨theta, hpos, symbolTail_factorTransport (chosen q slot).choose theta hsrc,
    symbolBackstep_of_tail (chosen q slot).choose stable⟩

end Hilbert16.IndependentDerivatives
