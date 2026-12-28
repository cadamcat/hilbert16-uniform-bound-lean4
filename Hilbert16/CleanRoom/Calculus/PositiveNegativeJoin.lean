import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveInsideFree
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveNegativeNormal
import Hilbert16.CleanRoom.Calculus.PositiveNegativeReduction
import Hilbert16.CleanRoom.Calculus.PositiveNegativeSubseq
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The join cost at the points of the deleted children

On the paths of an angular geometry the rate of a band is at most `K f (1 + log f) ^ P`, with `f` the band logarithm,
and a controlled family bounds `K` and `P` for all its members. So the join cost `exp f / rate` is at least `f` once
`f` passes a level fixed by the family, and at points ready at a level `q` past that one the join cost is at least
`q`. The level of a configuration absorbs this, so the decay of the deleted children along subsequences may assume the
join cost at least the index instead of proving that it diverges.
Source: `02-flags.tex:581–634`; `04-calculus.tex:46–57,504–534`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b}

/-- For each configuration there is a level from which, at its points ready at a level `q` past it, the join cost of
the band of the point is at least `q`. Source: `02-flags.tex:581–634`; `04-calculus.tex:46–57`. -/
theorem CoreConfiguration.exists_level_join (c : CoreConfiguration D continuation room words) :
    ∃ q₂ : ℕ, ∀ q : ℕ, q₂ ≤ q → ∀ p : c.Point,
      ForwardTarget c.A (rateGapLevelThreshold m (q : ℝ)) p.i p.z → (q : ℝ) ≤ c.joinAt p := by
  set K := c.O.family.commonBound
  set P := c.O.family.polylogBound
  have hK : 0 < K := c.O.family.commonBound_positive
  have lim := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (P + 2)
  obtain ⟨f₀, hf₀⟩ := eventually_atTop.mp (lim.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / K by positivity)))
  refine ⟨⌈f₀⌉₊, fun q hq p target => ?_⟩
  set Ot := c.O.family.test p.i
  set j := p.t.band
  set u := p.z.re
  have hpath : (c.A.test p.i).path.referenceLog = Ot.path.referenceLog := (c.O.same_inputs p.i).2.1
  have hf : (q : ℝ) ≤ Ot.path.referenceLog j u := by
    have := rateGapLevelThreshold_log_ge target.2.2 j
    rwa [hpath] at this
  have hst : (Ot.geometry.room p.t.sign j).start < u := p.hz.1.1
  set f := Ot.path.referenceLog j u
  have f1 : 1 < f := Ot.geometry.reference_positive p.t.sign j j u hst
  have rpos : 0 < Ot.path.rate j u := Ot.geometry.rates_positive p.t.sign j u hst
  have rle := (Ot.geometry.real_rate_bounds p.t.sign j j u hst).2
  have hKO : Ot.geometry.constant ≤ K := c.O.family.geometry_bound p.i
  have hPO : Ot.geometry.polylogPower ≤ P := c.O.family.polylog_bound p.i
  have hlog : 1 + Real.log f ≤ f := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < f)]
  have hlog0 : 0 ≤ 1 + Real.log f := by linarith [Real.log_pos f1]
  have hpow : (1 + Real.log f) ^ Ot.geometry.polylogPower ≤ f ^ P :=
    (pow_le_pow_left₀ hlog0 hlog _).trans (pow_le_pow_right₀ f1.le hPO)
  have hrate : Ot.path.rate j u ≤ K * f ^ (P + 1) := by
    calc Ot.path.rate j u ≤ Ot.geometry.constant * f * (1 + Real.log f) ^ Ot.geometry.polylogPower := rle
      _ ≤ K * f * f ^ P :=
          mul_le_mul (mul_le_mul_of_nonneg_right hKO (by linarith)) hpow (pow_nonneg hlog0 _)
            (mul_pos hK (by linarith)).le
      _ = K * f ^ (P + 1) := by ring
  have hqf : f₀ ≤ f := le_trans (Nat.le_ceil f₀) (le_trans (by exact_mod_cast hq) hf)
  have hexp : f ^ (P + 2) * Real.exp (-f) ≤ 1 / K := hf₀ f hqf
  have hexp' : K * f ^ (P + 2) ≤ Real.exp f := by
    have e1 : f ^ (P + 2) * Real.exp (-f) * Real.exp f = f ^ (P + 2) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have e2 : f ^ (P + 2) ≤ 1 / K * Real.exp f := by
      rw [← e1]
      exact mul_le_mul_of_nonneg_right hexp (Real.exp_pos f).le
    calc K * f ^ (P + 2) ≤ K * (1 / K * Real.exp f) := mul_le_mul_of_nonneg_left e2 hK.le
      _ = Real.exp f := by rw [← mul_assoc, mul_one_div_cancel hK.ne', one_mul]
  show (q : ℝ) ≤ Ot.path.joinCost j u
  unfold FreePath.joinCost FreePath.scale
  rw [le_div_iff₀ rpos]
  calc (q : ℝ) * Ot.path.rate j u ≤ f * (K * f ^ (P + 1)) := mul_le_mul hf hrate rpos.le (by linarith)
    _ = K * f ^ (P + 2) := by ring
    _ ≤ Real.exp f := hexp'

/-- The normalized deleted children along sequences whose join costs are at least the index (named premise). -/
def NegativeChildSequencesJoin (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) : Prop :=
  ∀ (c : ℕ → CoreConfiguration D continuation room words) (p : ∀ q, (c q).Point),
    (∀ q : ℕ, (c q).AnglesBelow (1 / ((q : ℝ) + 1))) →
    (∀ q : ℕ, ForwardTarget (c q).A (rateGapLevelThreshold m (q : ℝ)) (p q).i (p q).z) →
    (∀ q : ℕ, (c q).scaleAt (p q) ≤ 2 * (c q).epsAt (p q) * (c q).joinAt (p q)) →
    (∀ q : ℕ, (q : ℝ) ≤ (c q).joinAt (p q)) →
    ∀ᶠ q in atTop, (c q).ChildrenNormalized (p q)

/-- The sequence statement of the deleted children from normalized deleted children along sequences with join costs
at least the index: the level of a configuration is the largest of `q`, its level of the weight step, its level of
the scale comparison and its level of the join cost. Source: `04-calculus.tex:494–558`. -/
theorem negativeSequences_of_childrenJoin (children : NegativeChildSequencesJoin D continuation room words) :
    NegativeSequences D continuation room words := by
  classical
  choose q₀ hq₀ using fun c : CoreConfiguration D continuation room words => c.exists_level_bound
  choose q₁ hq₁ using fun c : CoreConfiguration D continuation room words => c.exists_level_scale
  choose q₂ hq₂ using fun c : CoreConfiguration D continuation room words => c.exists_level_join
  refine ⟨fun c q => max q (max (q₀ c) (max (q₁ c) (q₂ c))), fun c p angles targets => ⟨1, ?_⟩⟩
  have targets' : ∀ q : ℕ, ForwardTarget (c q).A (rateGapLevelThreshold m (q : ℝ)) (p q).i
      (p q).z := fun q =>
    ⟨(targets q).1, (targets q).2.1, rateGapLevelThreshold_ready_mono
      (by exact_mod_cast le_max_left q (max (q₀ (c q)) (max (q₁ (c q)) (q₂ (c q))))) (targets q).2.2⟩
  have scale : ∀ q : ℕ, (c q).scaleAt (p q) ≤ 2 * (c q).epsAt (p q) * (c q).joinAt (p q) := fun q =>
    hq₁ (c q) _ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (p q) (targets q)
  have joins : ∀ q : ℕ, (q : ℝ) ≤ (c q).joinAt (p q) := fun q => by
    have h := hq₂ (c q) _ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (p q) (targets q)
    refine le_trans ?_ h
    exact_mod_cast le_max_left q (max (q₀ (c q)) (max (q₁ (c q)) (q₂ (c q))))
  filter_upwards [children c p angles targets' scale joins] with q normalized
  exact hq₀ (c q) _ ((le_max_left _ _).trans (le_max_right _ _)) (p q) (targets q) normalized

/-- The decay of the deleted children along subsequences, given join costs at least the index (named premise): every
sequence of configurations with their angles below `1 / (q + 1)`, points ready at the level `q`, scales at most twice
the angle times the join cost and join costs at least `q` has a subsequence along which the jets of the deleted
children along the subwords are at most `K exp (-c₀ V)`. Source: `03-separation.tex:228–262,1065–1110`;
`04-calculus.tex:504–534`. -/
def ChildDecaySubsequencesJoin (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) : Prop :=
  ∀ (c : ℕ → CoreConfiguration D continuation room words) (p : ∀ q, (c q).Point),
    (∀ q : ℕ, (c q).AnglesBelow (1 / ((q : ℝ) + 1))) →
    (∀ q : ℕ, ForwardTarget (c q).A (rateGapLevelThreshold m (q : ℝ)) (p q).i (p q).z) →
    (∀ q : ℕ, (c q).scaleAt (p q) ≤ 2 * (c q).epsAt (p q) * (c q).joinAt (p q)) →
    (∀ q : ℕ, (q : ℝ) ≤ (c q).joinAt (p q)) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ K c₀ : ℝ, 0 < K ∧ 0 < c₀ ∧
      ∀ᶠ q in atTop, ∀ a ∈ ((D.plan (c (ψ q)).Q).truncation (p (ψ q)).t (p (ψ q)).ht).terms, a < 0 →
        ∀ u : List (ComplexDerivativeSlot (n + k)), u.Sublist (p (ψ q)).word →
          ‖(((c (ψ q)).O.evaluation (p (ψ q)).i).raw (p (ψ q)).t.sign
            (PacketLabel.child (p (ψ q)).t.band (p (ψ q)).t.prefixValues a)).jet u (p (ψ q)).z‖ ≤
            K * Real.exp (-c₀ * (c (ψ q)).joinAt (p (ψ q)))

/-- Normalized deleted children along sequences with join costs at least the index, from their decay along
subsequences. Source: `03-separation.tex:1335–1354`; `04-calculus.tex:504–534`. -/
theorem negativeChildSequencesJoin_of_subsequences (decay : ChildDecaySubsequencesJoin D continuation room words) :
    NegativeChildSequencesJoin D continuation room words := by
  intro c p angles targets scale joins
  refine eventually_of_further_subsequence (fun q => (c q).ChildrenNormalized (p q)) (fun φ hφ => ?_)
  have anglesφ : ∀ q : ℕ, (c (φ q)).AnglesBelow (1 / ((q : ℝ) + 1)) := fun q =>
    (angles (φ q)).mono (one_div_le_one_div_of_le (by positivity)
      (by have := hφ.id_le q; exact_mod_cast Nat.add_le_add_right this 1))
  have targetsφ : ∀ q : ℕ, ForwardTarget (c (φ q)).A (rateGapLevelThreshold m (q : ℝ))
      (p (φ q)).i (p (φ q)).z := fun q =>
    (targets (φ q)).level_mono (by exact_mod_cast hφ.id_le q)
  have joinsφ : ∀ q : ℕ, (q : ℝ) ≤ (c (φ q)).joinAt (p (φ q)) := fun q =>
    le_trans (by exact_mod_cast hφ.id_le q) (joins (φ q))
  obtain ⟨ψ, hψ, K, c₀, hK, hc, small⟩ :=
    decay (fun q => c (φ q)) (fun q => p (φ q)) anglesφ targetsφ (fun q => scale (φ q)) joinsφ
  refine ⟨ψ, hψ, ?_⟩
  have anglesφψ : ∀ q : ℕ, (c (φ (ψ q))).AnglesBelow (1 / ((q : ℝ) + 1)) := fun q =>
    (anglesφ (ψ q)).mono (one_div_le_one_div_of_le (by positivity)
      (by have := hψ.id_le q; exact_mod_cast Nat.add_le_add_right this 1))
  have far : Tendsto (fun q => (c (φ (ψ q))).joinAt (p (φ (ψ q)))) atTop atTop :=
    tendsto_atTop_mono (fun q => le_trans (by exact_mod_cast hψ.id_le q) (joinsφ (ψ q)))
      tendsto_natCast_atTop_atTop
  exact eventually_normalized_of_decay (fun q => c (φ (ψ q))) (fun q => p (φ (ψ q))) anglesφψ
    (fun q => scale (φ (ψ q))) hK hc far small

#print axioms CoreConfiguration.exists_level_join
#print axioms negativeSequences_of_childrenJoin
#print axioms negativeChildSequencesJoin_of_subsequences

end Hilbert16.CleanRoom
