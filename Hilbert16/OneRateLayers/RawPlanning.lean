import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.EventuallyMap
import Hilbert16.OneRateLayers.Pending.EventuallyTrue
import Hilbert16.OneRateLayers.Pending.RawBoundsPlanned
import Hilbert16.OneRateLayers.Pending.RawSafeEveryWindow
/-! # Raw planning with an explicit one-rate safety improvement -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

/-- Preserve every-column safety at the selected bounds' own constant and threshold.
Source: `07-regular.tex:528–531`; `04-calculus.tex:64–71`. -/
theorem exists_rawPacketBounds_planned_everyColumn_with {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i))
    (norm : ∀ i sign r, r ∈ R.normalizations →
      FormulaEvaluation (E i) (PacketFormula.normalization sign r.band r.exponent)
        ((T.test i).geometry.room sign r.band).domain)
    (tr : ∀ t ∈ R.transitions, PrefixTruncation C.tree t.sign t.band t.prefixValues t.budget)
    (hscale : EventuallyInThreshold T fun _ H =>
      (∀ i sign (j : Fin m) z, z ∈ ((T.test i).geometry.room sign j).belowSide →
        H.Ready (T.test i).path z.re →
          1 ≤ (((T.test i).geometry.determination sign j).scale j z).re) ∧
      ∀ i sign (j : Fin m) (h : 0 < j.val) z,
        z ∈ ((T.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
        z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          1 ≤ (((T.test i).geometry.determination sign j).scale j z).re)
    (hgrowth : EventuallyInThreshold T fun K H =>
      (∀ i sign (j : Fin m) (α : Space j.val),
        R.RequestedMainLabel sign ⟨j.castSucc, α⟩ → ∀ word ∈ R.derivatives, ∀ z,
          z ∈ ((T.test i).geometry.room sign j).belowSide →
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
            K * (((T.test i).geometry.determination sign j).scale j z).re +
              K * (T.test i).path.enteringExceptional j) ∧
      (∀ i sign (j : Fin m) (α : Space j.val),
        R.RequestedMainLabel sign ⟨j.castSucc, α⟩ → ∀ word ∈ R.derivatives, ∀ z,
          z ∈ ((T.test i).geometry.room sign j).fringe →
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
            K * (((T.test i).geometry.determination sign j).scale j z).re) ∧
      ∀ i u, (T.test i).path.start < u → H.Ready (T.test i).path u →
        RawSafeColumn (E i) H K u)
    (htransition : EventuallyInThreshold T fun K H =>
      ∀ t (ht : t ∈ R.transitions), ∃ U : UniformTransition T E t H K, U.truncation = tr t ht)
    (hsources : EventuallyInThreshold T fun K H => Nonempty (RawSourceBounds T E H K norm))
    (Q : ℝ → RateThreshold m → Prop) (hQ : EventuallyInThreshold T Q) :
    ∃ B : RawPacketBounds T E, (∀ t ht, (B.transition t ht).truncation = tr t ht) ∧ B.EveryColumn ∧ Q B.constant B.threshold := by
  exact exists_rawPacketBounds_planned T E norm tr hscale
    (eventuallyInThreshold_mono hgrowth fun _ _ h =>
      ⟨h.1, h.2.1, rawSafe_exists_of_every h.2.2⟩)
    htransition hsources _
      (eventuallyInThreshold_and T (eventuallyInThreshold_mono hgrowth fun _ _ h => h.2.2) hQ)

/-- Forget the additional comparisons after preserving every safe column.
Source: 04-calculus.tex:46–77 and 07-regular.tex:528–531. -/
theorem exists_rawPacketBounds_planned_everyColumn {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i))
    (norm : ∀ i sign r, r ∈ R.normalizations →
      FormulaEvaluation (E i) (PacketFormula.normalization sign r.band r.exponent)
        ((T.test i).geometry.room sign r.band).domain)
    (tr : ∀ t ∈ R.transitions, PrefixTruncation C.tree t.sign t.band t.prefixValues t.budget)
    (hscale : EventuallyInThreshold T fun _ H =>
      (∀ i sign (j : Fin m) z, z ∈ ((T.test i).geometry.room sign j).belowSide →
        H.Ready (T.test i).path z.re →
          1 ≤ (((T.test i).geometry.determination sign j).scale j z).re) ∧
      ∀ i sign (j : Fin m) (h : 0 < j.val) z,
        z ∈ ((T.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
        z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          1 ≤ (((T.test i).geometry.determination sign j).scale j z).re)
    (hgrowth : EventuallyInThreshold T fun K H =>
      (∀ i sign (j : Fin m) (α : Space j.val),
        R.RequestedMainLabel sign ⟨j.castSucc, α⟩ → ∀ word ∈ R.derivatives, ∀ z,
          z ∈ ((T.test i).geometry.room sign j).belowSide →
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
            K * (((T.test i).geometry.determination sign j).scale j z).re +
              K * (T.test i).path.enteringExceptional j) ∧
      (∀ i sign (j : Fin m) (α : Space j.val),
        R.RequestedMainLabel sign ⟨j.castSucc, α⟩ → ∀ word ∈ R.derivatives, ∀ z,
          z ∈ ((T.test i).geometry.room sign j).fringe →
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
            K * (((T.test i).geometry.determination sign j).scale j z).re) ∧
      ∀ i u, (T.test i).path.start < u → H.Ready (T.test i).path u →
        RawSafeColumn (E i) H K u)
    (htransition : EventuallyInThreshold T fun K H =>
      ∀ t (ht : t ∈ R.transitions), ∃ U : UniformTransition T E t H K, U.truncation = tr t ht)
    (hsources : EventuallyInThreshold T fun K H => Nonempty (RawSourceBounds T E H K norm)) :
    ∃ B : RawPacketBounds T E, (∀ t ht, (B.transition t ht).truncation = tr t ht) ∧ B.EveryColumn := by
  obtain ⟨B, htr, safe, _⟩ := exists_rawPacketBounds_planned_everyColumn_with T E norm tr
    hscale hgrowth htransition hsources _ (eventuallyInThreshold_true T)
  exact ⟨B, htr, safe⟩

end Hilbert16.OneRateLayers
