import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
/-!
# Raw-label bounds from eventual pieces, with prescribed truncations
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

/- Proof sketch. As `nonempty_rawPacketBounds` (Pending/RawBoundsOfPieces.lean). Obtain `(K_s, H_s)`,
`(K_g, H_g)`, `(K_t, H_t)`, `(K_q, H_q)`, `(K_extra, H_extra)` from the five eventual statements and set
`K := max 1 (max (max K_s K_g) (max K_t (max K_q K_extra)))`,
`H := ⟨H_s.comparisons ++ H_g.comparisons ++ H_t.comparisons ++ H_q.comparisons ++ H_extra.comparisons⟩` (every listed comparison is retained: `List.mem_append`). Apply each
statement at `(K, H)`. For the transitions `choose U hU` from `htransition`'s conclusion and put
`transition := U`; the truncation identity is `hU`. `threshold_expressions`: each comparison of `H` comes
from one of the five lists. `comparisons_diverge`: `T.comparisons_diverge`. Fill `RawPacketBounds` with
`Q K H` from the fifth statement, `constant := K`, `threshold := H`, `normalization := norm` and the fields of the obtained pieces. -/
/-- Combine two eventual statements at the larger constant and the concatenated comparison
list: readiness and retention for the combined threshold imply each old condition. -/
private theorem eventuallyInThreshold_and {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    {P Q : ℝ → RateThreshold m → Prop} (hP : EventuallyInThreshold T P)
    (hQ : EventuallyInThreshold T Q) :
    EventuallyInThreshold T (fun K H => P K H ∧ Q K H) := by
  obtain ⟨Kp, Hp, hHp, hP'⟩ := hP
  obtain ⟨Kq, Hq, hHq, hQ'⟩ := hQ
  refine ⟨max Kp Kq, ⟨Hp.comparisons ++ Hq.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHp e he
    · exact hHq e he
  · intro K H hK hH
    exact ⟨hP' K H (le_trans (le_max_left _ _) hK)
        (fun e he => hH e (List.mem_append.mpr (Or.inl he))),
      hQ' K H (le_trans (le_max_right _ _) hK)
        (fun e he => hH e (List.mem_append.mpr (Or.inr he)))⟩

/-- Raw-label bounds follow from eventual scale, growth, transition and source statements, combined at one
constant and one threshold; transitions keep prescribed truncations. -/
theorem exists_rawPacketBounds_planned {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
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
      ∀ i a, (T.test i).geometry.commonStart < a →
        (∀ u ∈ Set.Icc a (a + R.safeIntervalLength), H.Ready (T.test i).path u) →
        ∃ u ∈ Set.Icc a (a + R.safeIntervalLength), RawSafeColumn (E i) H K u)
    (htransition : EventuallyInThreshold T fun K H =>
      ∀ t (ht : t ∈ R.transitions), ∃ U : UniformTransition T E t H K, U.truncation = tr t ht)
    (hsources : EventuallyInThreshold T fun K H => Nonempty (RawSourceBounds T E H K norm))
    (Q : ℝ → RateThreshold m → Prop) (hQ : EventuallyInThreshold T Q) :
    ∃ B : RawPacketBounds T E, (∀ t ht, (B.transition t ht).truncation = tr t ht) ∧
      Q B.constant B.threshold := by
  -- Combine the five eventual statements into one, at a single constant and single threshold.
  have h1 := eventuallyInThreshold_and T hscale hgrowth
  have h2 := eventuallyInThreshold_and T htransition hsources
  have h3 := eventuallyInThreshold_and T h1 h2
  have hall := eventuallyInThreshold_and T h3 hQ
  obtain ⟨K₀, H₀, hH₀, hAll⟩ := hall
  -- Raise the constant so that it is positive; the threshold is kept.
  let K : ℝ := max 1 K₀
  have hKge : K₀ ≤ K := le_max_right _ _
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hHsub : ∀ e ∈ H₀.comparisons, e ∈ H₀.comparisons := fun _ he => he
  obtain ⟨⟨⟨hscaleK, hgrowthK⟩, ⟨htransK, hsrcK⟩⟩, hQK⟩ := hAll K H₀ hKge hHsub
  obtain ⟨S⟩ := hsrcK
  -- Every retained comparison is a comparison of the family's threshold.
  have hdiv : ∀ i e, e ∈ H₀.comparisons →
      Tendsto (e.1.eval (T.test i).path) atTop atTop := by
    intro i e he
    obtain ⟨t, ht, hte⟩ := hH₀ e he
    rw [hte]
    exact T.comparisons_diverge i t ht
  refine
    ⟨{ constant := K
       constant_positive := hKpos
       threshold := H₀
       threshold_expressions := hH₀
       comparisons_diverge := hdiv
       scale_large := hscaleK.1
       scale_large_entering := hscaleK.2
       raw_growth := hgrowthK.1
       side_growth := hgrowthK.2.1
       raw_safe := hgrowthK.2.2
       transition := fun t ht => (htransK t ht).choose
       normalization := norm
       sourceCount := S.sourceCount
       sourcePrecision := S.sourcePrecision
       sourcePrecision_positive := S.sourcePrecision_positive
       sources := S.sources
       source_cutoff := S.source_cutoff
       source_count := S.source_count
       source_precision := S.source_precision
       source_prefactor := S.source_prefactor
       source_cost_lower := S.source_cost_lower
       sourceLossEvent := S.sourceLossEvent }, ?_, hQK⟩
  · intro t ht
    simpa using (htransK t ht).choose_spec

end Hilbert16.OneRateLayers

#print axioms Hilbert16.OneRateLayers.exists_rawPacketBounds_planned
