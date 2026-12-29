import Hilbert16.CleanRoom.Calculus.PositiveNegativeSubseq
import Hilbert16.CleanRoom.Calculus.PositiveInsideFree
/-! # The join cost at the points of the deleted children

On the paths of an angular geometry the rate of a band is at most `K f (1 + log f) ^ P`, with `f` the band logarithm,
and a controlled family bounds `K` and `P` for all its members. So the join cost `exp f / rate` is at least `f` once
`f` passes a level fixed by the family, and at points ready at a level `q` past that one the join cost is at least
`q`. The level of a configuration absorbs this, so the decay of the deleted children along subsequences may assume the
join cost at least the index instead of proving that it diverges.
Source: `02-flags.tex:581–634`; `04-calculus.tex:46–57,504–534`. -/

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

end Hilbert16.CleanRoom
