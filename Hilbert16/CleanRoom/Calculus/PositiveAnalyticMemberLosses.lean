import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputColumns
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRawSourceTools
/-! # The members' raws at the members' sources

At one numerical loss level, one threshold and one constant serve the cross losses of every member
at the sources of every member. At an active point of a member's source, every member raw of the
same band demanded there loses at most the loss level, divided by a lower bound of the source's
lower cost, times the source's cost, plus the constant: at a cutoff directly, at a join of an
earlier node through the comparison of the source's cost with the join cost.
Source: `03-separation.tex:174–205`, `04-calculus.tex:407–452`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

theorem joinIndex_eq_some {C' : PacketCore Tag F n b} {j : Fin m} {μ : SourceMechanism C' j}
    {node : Fin m} (h : μ.joinIndex = some node) : ∃ hlt : node < j, μ = .join node hlt := by
  cases μ with
  | cutoff => simp [SourceMechanism.joinIndex] at h
  | join i hi =>
    simp only [SourceMechanism.joinIndex, Option.some.injEq] at h
    subst h
    exact ⟨hi, rfl⟩

theorem join_numerics {ε V U L p : ℝ} (hε : 0 ≤ ε) (hU : 0 ≤ U) (hp : 0 < p) (hpL : p ≤ L)
    (hLV : L * V ≤ U) : ε * V ≤ ε / p * U := by
  have hL : 0 < L := hp.trans_le hpL
  have hV : V ≤ U / L := (le_div_iff₀ hL).mpr (by rw [mul_comm]; exact hLV)
  calc ε * V ≤ ε * (U / L) := mul_le_mul_of_nonneg_left hV hε
    _ ≤ ε * (U / p) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hU hp hpL) hε
    _ = ε / p * U := by ring

theorem cutoff_numerics {ε U p : ℝ} (hε : 0 ≤ ε) (hU : 0 ≤ U) (hp : 0 < p) (hp1 : p ≤ 1) :
    ε * U ≤ ε / p * U :=
  mul_le_mul_of_nonneg_right (le_div_self hε hp hp1) hU

section Members

variable {O : PacketRequest m n k b} {ι : Type} {fam : ControlledPacketTests F b O ι}
  {E : ∀ i, PacketEvaluation C (fam.test i)} {Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)}
  (J : AnalyticJointEstimates fam E Em)

/-- **One level of the members' cross losses.** At a positive loss level, one threshold with
comparisons of the family and one constant serve the cross losses of every member at the sources
of every member, at every threshold listing its comparisons. -/
theorem exists_member_cross_level {ε : ℝ} (hε : 0 < ε) :
    ∃ (Hc : RateThreshold m) (K' : ℝ), 0 ≤ K' ∧
      (∀ e ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      (∀ e, ∀ c ∈ (J.member e).threshold.comparisons, c ∈ Hc.comparisons) ∧
      ∀ H : RateThreshold m, (∀ c ∈ Hc.comparisons, c ∈ H.comparisons) →
        ∀ e e' (src : PacketSourceIndex (J.member e).toUniformPacketBounds),
          NumericalCrossLossAt (J.member e').toUniformPacketBounds
            (J.member e').fixedSourceLossData src H ε K' J.joinWeight := by
  classical
  have hev : ∀ p : Fin s × Fin s, ∃ (K₀ : ℝ) (H₀ : RateThreshold m),
      (∀ e ∈ H₀.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ K H, K₀ ≤ K → (∀ e ∈ H₀.comparisons, e ∈ H.comparisons) →
        0 ≤ K ∧ ((∀ e ∈ (J.member p.2).threshold.comparisons, e ∈ H.comparisons) →
          (∀ e ∈ (J.member p.1).threshold.comparisons, e ∈ H.comparisons) →
          ∀ src : PacketSourceIndex (J.member p.1).toUniformPacketBounds,
            NumericalCrossLossAt (J.member p.2).toUniformPacketBounds
              (J.member p.2).fixedSourceLossData src H ε K J.joinWeight) :=
    fun p => J.cross_member_member p.2 p.1 ε hε
  choose K₀ H₀ hexp hP using hev
  let lists : List (RateExpression m × ℝ) :=
    (Finset.univ.toList.flatMap fun p : Fin s × Fin s => (H₀ p).comparisons) ++
      (Finset.univ.toList.flatMap fun e : Fin s => (J.member e).threshold.comparisons)
  have hK₀ : ∀ p, K₀ p ≤ ∑ q, |K₀ q| := fun p =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun q => |K₀ q|) (fun q _ => abs_nonneg _)
      (Finset.mem_univ p))
  have hmemH₀ : ∀ p, ∀ c ∈ (H₀ p).comparisons, c ∈ lists := fun p c hc =>
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ p), hc⟩)
  have hmemM : ∀ e, ∀ c ∈ (J.member e).threshold.comparisons, c ∈ lists := fun e c hc =>
    List.mem_append_right _
      (List.mem_flatMap.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e), hc⟩)
  refine ⟨⟨lists⟩, ∑ q, |K₀ q|, Finset.sum_nonneg fun q _ => abs_nonneg _, ?_, hmemM, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨p, -, hp⟩ := List.mem_flatMap.mp hc
      exact hexp p c hp
    · obtain ⟨e, -, he⟩ := List.mem_flatMap.mp hc
      exact (J.member e).threshold_expressions c he
  · intro H hH e e' src
    exact (hP (e, e') _ H (hK₀ (e, e')) (fun c hc => hH c (hmemH₀ _ c hc))).2
      (fun c hc => hH c (hmemM e' c hc)) (fun c hc => hH c (hmemM e c hc)) src

/-- **The members' raws at a member's source.** At an active point of a member's source, ready at
a threshold of the cross losses, every member raw of the source's band demanded there and covered
there loses at most the loss level over a lower bound of the source's lower cost, times the
source's cost, plus the constant. -/
theorem member_letter_loss {Hs : RateThreshold m} {ε K' : ℝ} (hε : 0 ≤ ε)
    (hcross : ∀ e e' (src : PacketSourceIndex (J.member e).toUniformPacketBounds),
      NumericalCrossLossAt (J.member e').toUniformPacketBounds
        (J.member e').fixedSourceLossData src Hs ε K' J.joinWeight)
    {pm : ℝ} (hpm0 : 0 < pm) {e : Fin s} (src : PacketSourceIndex (J.member e).toUniformPacketBounds)
    (hpm : pm ≤ src.term.costLower) {z : ℂ} (hz : z ∈ src.active)
    (hr : Hs.Ready (fam.test src.member).path z.re) (e' : Fin s) (β : Space src.band.val)
    (hd : (fam.test src.member).MainDemandAt O src.sign ⟨src.band.castSucc, β⟩ z)
    (hdom : z ∈ (Em src.member e').domain src.sign ⟨src.band.castSucc, β⟩)
    (v : List (ComplexDerivativeSlot (n + k))) (hv : v ∈ O.derivatives) :
    logPlusNorm (((Em src.member e').raw src.sign ⟨src.band.castSucc, β⟩).jet v z) ≤
      ε / min 1 pm * src.term.cost z + K' := by
  have hp1 : 0 < min 1 pm := lt_min one_pos hpm0
  have hroom := src.mem_room_of_mem_active hz
  have hready := src.ready_of_mem_active hz
  have hval := src.value_ne_zero_of_mem_active hz
  have hcost : 0 < src.term.cost z := src.term.cost_positive z hroom hready hval
  obtain ⟨hc1, hc2⟩ := hcross e e' src
  cases hj : src.term.mechanism.joinIndex with
  | none =>
    obtain ⟨hraw, -, -, -⟩ := hc1 hj z hz hr
    have hloss : z ∈ (Em src.member e').lossDomain src.sign ⟨src.band.castSucc, β⟩ := by
      unfold PacketEvaluation.lossDomain
      split_ifs with hlt
      · exact ⟨src.mem_belowSide_of_mem_active hz, hdom⟩
      · exact absurd src.band.isLt hlt
    have hb := hraw src.sign ⟨src.band.castSucc, β⟩ (Or.inl hd) v hv hloss
    have hn := cutoff_numerics hε hcost.le hp1 (min_le_left 1 pm)
    linarith
  | some node =>
    obtain ⟨-, -, hjf⟩ := hc2 node hj z hz hr
    obtain ⟨hjraw, -, -, -⟩ := hjf
    obtain ⟨hlt, hmech⟩ := joinIndex_eq_some hj
    have hb := hjraw src.sign src.band β hlt hd v hv hroom hdom
    have hcmp : src.term.costLower * (fam.test src.member).path.joinCost node z.re ≤
        src.term.cost z := by
      have hc := src.term.cost_comparison z hroom hready hval
      rw [hmech] at hc
      exact hc
    have hn := join_numerics hε hcost.le hp1 ((min_le_right 1 pm).trans hpm) hcmp
    linarith

end Members

#print axioms exists_member_cross_level
#print axioms member_letter_loss

end Hilbert16.CleanRoom.PositiveAnalytic
