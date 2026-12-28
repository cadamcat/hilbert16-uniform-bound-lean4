import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.NumericalRawSourceLoss
/-! # Numerical loss tails from a fixed real-coordinate modulus -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

/- A smaller nonnegative loss factor preserves the product, the product plus a
nonnegative additive constant, and the product plus the fixed baseline. -/
private theorem rawSourceLoss_monotone {lossv cost epsilon L Kbase : ℝ}
    (hloss : lossv ≤ epsilon) (hcost : 0 ≤ cost) (hL : max Kbase 0 ≤ L) :
    lossv * cost ≤ epsilon * cost ∧
      lossv * cost ≤ epsilon * cost + L ∧
      lossv * cost + Kbase ≤ epsilon * cost + L := by
  have hprod : lossv * cost ≤ epsilon * cost := mul_le_mul_of_nonneg_right hloss hcost
  have hL0 : 0 ≤ L := (le_max_right Kbase 0).trans hL
  have hK : Kbase ≤ L := (le_max_left Kbase 0).trans hL
  exact ⟨hprod, hprod.trans (le_add_of_nonneg_right hL0),
    (add_le_add_left hprod Kbase).trans (add_le_add_right hK (epsilon * cost))⟩

/-- A fixed family of raw sources with a common modulus has numerical loss tails
without changing its decompositions, normalization functions or baseline threshold.

Proof sketch. Choose a real floor from `loss.tends_zero`. A finite threshold on every
`referenceLog` forces that floor via `FreePath.smallest_log` and the family's
`logarithm_comparisons`. At the resulting room points `loss.value z.re ≤ epsilon`.
Retaining the baseline gives the old estimates and positive source costs. Apply monotonicity
to the five fields and take the event's initial additive constant to be `max Kbase 0`.
The sources and normalization functions are parameters before every positive loss level.
Source: `02-flags.tex:288–336`; `04-calculus.tex:46–70,455–489`. -/
theorem rawSourceLossEvent_of_modulus {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i))
    (H₀ : RateThreshold m)
    (sources : ∀ i sign (j : Fin m) (α : Space j.val), R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      ∀ word ∈ R.derivatives, ∀ direction,
        SourceDecomposition (E i) sign j (.raw sign ⟨j.castSucc, α⟩) word direction H₀)
    (norm : ∀ i sign r, r ∈ R.normalizations →
      FormulaEvaluation (E i) (PacketFormula.normalization sign r.band r.exponent)
        ((T.test i).geometry.room sign r.band).domain)
    (loss : VanishingModulus) (Kbase : ℝ)
    (hcost_large : ∀ i sign j α hα word hw direction q z,
    z ∈ ((T.test i).geometry.room sign j).domain → H₀.Ready (T.test i).path z.re →
    ((sources i sign j α hα word hw direction).source q).value z ≠ 0 →
      1 ≤ loss.value z.re * ((sources i sign j α hα word hw direction).source q).cost z)
    (hraw_loss : ∀ i sign j α hα word hw direction q z,
    z ∈ ((T.test i).geometry.room sign j).domain → H₀.Ready (T.test i).path z.re →
    ((sources i sign j α hα word hw direction).source q).value z ≠ 0 →
    ∀ sign' α', R.RequestedMainLabel sign' α' → ∀ word' ∈ R.derivatives, z ∈ (E i).lossDomain sign' α' →
      logPlusNorm (((E i).raw sign' α').jet word' z) ≤
        loss.value z.re * ((sources i sign j α hα word hw direction).source q).cost z)
    (hrule_loss : ∀ i sign j α hα word hw direction q z,
    z ∈ ((T.test i).geometry.room sign j).domain → H₀.Ready (T.test i).path z.re →
    ((sources i sign j α hα word hw direction).source q).value z ≠ 0 →
    ∀ c r hr hd hl cos hc,
      ((sources i sign j α hα word hw direction).source q).mechanism =
        SourceMechanism.cutoff c r hr hd hl cos hc →
      ∀ word' ∈ R.derivatives, logPlusNorm (((E i).cutoff c).jet word' z) ≤
        loss.value z.re * ((sources i sign j α hα word hw direction).source q).cost z)
    (hnormalization_loss : ∀ i sign j α hα word hw direction q z,
    z ∈ ((T.test i).geometry.room sign j).domain → H₀.Ready (T.test i).path z.re →
    ((sources i sign j α hα word hw direction).source q).value z ≠ 0 →
    ∀ r (hr : r ∈ R.normalizations), r.band = j → ∀ word' ∈ R.derivatives,
      logPlusNorm ((norm i sign r hr).jet word' z) ≤
        loss.value z.re * ((sources i sign j α hα word hw direction).source q).cost z)
    (hscale_loss : ∀ i sign j α hα word hw direction q z,
    z ∈ ((T.test i).geometry.room sign j).domain → H₀.Ready (T.test i).path z.re →
    ((sources i sign j α hα word hw direction).source q).value z ≠ 0 →
    ∀ sign' (j' l : Fin m), j' ≤ l → z ∈ ((T.test i).geometry.room sign' j').domain →
      |(((T.test i).geometry.determination sign' j').scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤
        loss.value z.re * ((sources i sign j α hα word hw direction).source q).cost z + Kbase)
    : ∀ epsilon : ℝ, 0 < epsilon →
      EventuallyInFamilyThreshold T (fun L H => 0 ≤ L ∧
        ((∀ e ∈ H₀.comparisons, e ∈ H.comparisons) →
          NumericalRawSourceLossBounds T E H₀ sources norm epsilon L H)) := by
  intro epsilon hε
  obtain ⟨U, hU⟩ :=
    Filter.eventually_atTop.mp (loss.tends_zero.eventually (gt_mem_nhds hε))
  -- One logarithm comparison at every node. With no bands the list is empty.
  let Hfloor : RateThreshold m :=
    ⟨(List.finRange m).map fun j => (RateExpression.logarithm j, Real.exp U)⟩
  refine ⟨max Kbase 0, Hfloor, ?_, ?_⟩
  · intro e he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons j
    exact ⟨t, ht, hte.symm⟩
  · intro L H hL hfloor
    refine ⟨(le_max_right Kbase 0).trans hL, ?_⟩
    intro hbase
    have readyLoss (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
        (hα : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
        (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
        (direction : DefectDirection (n + k))
        (q : Fin ((sources i sign j α hα word hw direction).count)) (z : ℂ)
        (hz : z ∈ ((T.test i).geometry.room sign j).domain)
        (hready : H.Ready (T.test i).path z.re)
        (hval : ((sources i sign j α hα word hw direction).source q).value z ≠ 0) :
        H₀.Ready (T.test i).path z.re ∧
          loss.value z.re ≤ epsilon ∧
          0 < ((sources i sign j α hα word hw direction).source q).cost z := by
      have hready0 : H₀.Ready (T.test i).path z.re := fun e he => hready e (hbase e he)
      have hstart : (T.test i).path.start < z.re := by
        have hroom : ((T.test i).geometry.room sign j).start < z.re := hz.1
        rw [(T.test i).geometry.common_start] at hroom
        exact lt_of_le_of_lt (T.test i).geometry.path_start hroom
      have hlog := hready
        (RateExpression.logarithm (T.test i).path.smallestNode, Real.exp U)
        (hfloor _ (List.mem_map.mpr
          ⟨(T.test i).path.smallestNode, List.mem_finRange _, rfl⟩))
      change Real.exp U ≤ (T.test i).path.referenceLog
        (T.test i).path.smallestNode z.re at hlog
      rw [(T.test i).path.smallest_log z.re hstart, Real.exp_le_exp] at hlog
      exact ⟨hready0, (hU z.re hlog).le,
        ((sources i sign j α hα word hw direction).source q).cost_positive z hz hready0 hval⟩
    exact {
      cost_large := by
        intro i sign j α hα word hw direction q z hz hready hval
        obtain ⟨hready0, hloss, hcost⟩ :=
          readyLoss i sign j α hα word hw direction q z hz hready hval
        exact (hcost_large i sign j α hα word hw direction q z hz hready0 hval).trans
          (mul_le_mul_of_nonneg_right hloss hcost.le)
      raw_loss := by
        intro i sign j α hα word hw direction q z hz hready hval sign' α' hlabel word' hw' hzdom
        obtain ⟨hready0, hloss, hcost⟩ :=
          readyLoss i sign j α hα word hw direction q z hz hready hval
        exact (hraw_loss i sign j α hα word hw direction q z hz hready0 hval sign' α' hlabel word'
          hw' hzdom).trans (rawSourceLoss_monotone hloss hcost.le hL).2.1
      rule_loss := by
        intro i sign j α hα word hw direction q z hz hready hval c r hr hd hl cos hc hmech word'
          hw'
        obtain ⟨hready0, hloss, hcost⟩ :=
          readyLoss i sign j α hα word hw direction q z hz hready hval
        exact (hrule_loss i sign j α hα word hw direction q z hz hready0 hval c r hr hd hl cos hc
          hmech word' hw').trans (rawSourceLoss_monotone hloss hcost.le hL).2.1
      normalization_loss := by
        intro i sign j α hα word hw direction q z hz hready hval r hr hband word' hw'
        obtain ⟨hready0, hloss, hcost⟩ :=
          readyLoss i sign j α hα word hw direction q z hz hready hval
        exact (hnormalization_loss i sign j α hα word hw direction q z hz hready0 hval r hr hband
          word' hw').trans (rawSourceLoss_monotone hloss hcost.le hL).2.1
      scale_loss := by
        intro i sign j α hα word hw direction q z hz hready hval sign' j' l hjl hz'
        obtain ⟨hready0, hloss, hcost⟩ :=
          readyLoss i sign j α hα word hw direction q z hz hready hval
        exact (hscale_loss i sign j α hα word hw direction q z hz hready0 hval sign' j' l hjl
          hz').trans (rawSourceLoss_monotone hloss hcost.le hL).2.2 }

end Hilbert16.AdditiveA
