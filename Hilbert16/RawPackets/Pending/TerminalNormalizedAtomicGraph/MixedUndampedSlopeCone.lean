import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalProfileDecay
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.TerminalAnnuli.MixedExistence
/-! # Independent slope cones around actual undamped limits -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

/-- At a zero slope the lower face is zero. Layers with zero intercept
remain strictly positive throughout this independent cone.
Source: 08-mixed.tex:18–39,54–65; 10-terminal.tex:973–1029. -/
structure MixedUndampedSlopeCone {S : MixedSpec} (Q : MixedUndampedMiddleSource S) where
  lower : ℝ
  upper : ℝ
  lower_nonnegative : 0 ≤ lower
  lower_limit : lower < S.slopeLimit ∨ (S.slopeLimit = 0 ∧ lower = 0)
  upper_limit : S.slopeLimit < upper
  guards : ∀ c : ℝ, lower < c → c < upper →
    c < Q.room.maxSlope ∧ (∀ j, 0 < S.left.rate c j) ∧ (∀ j, 0 < S.right.rate c j) ∧
      (∀ j ∈ S.left.fast, S.fastLower/2 < S.left.rate c j) ∧
      (∀ j ∈ S.right.fast, S.fastLower/2 < S.right.rate c j)

/-- Finitely many continuous strict guards give one fixed cone. Only
zero-intercept layers use positivity of the independent second clock;
they require no positive limiting first-clock rate.
Source: 08-mixed.tex:18–39,54–65; 10-terminal.tex:973–1029. -/
theorem mixed_undamped_slope_cone_exists {S : MixedSpec} (Q : MixedUndampedMiddleSource S) :
    Nonempty (MixedUndampedSlopeCone Q) := by
  let r := S.slopeLimit
  have hrate (R : MixedRateList) (j : Fin R.count) :
      Tendsto (fun c : ℝ => R.rate c j) (𝓝 r) (𝓝 (R.rate r j)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
  have positive (R : MixedRateList) : ∀ᶠ c in 𝓝 r,
      ∀ j, 0 < R.rate r j → 0 < R.rate c j := by
    apply eventually_all.mpr
    intro j
    by_cases h : 0 < R.rate r j
    · exact ((hrate R j).eventually (lt_mem_nhds h)).mono (fun _ hc _ => hc)
    · exact Eventually.of_forall fun _ hc => (h hc).elim
  have fast (R : MixedRateList) (hf : ∀ j ∈ R.fast, S.fastLower ≤ R.rate r j) :
      ∀ᶠ c in 𝓝 r, ∀ j ∈ R.fast, S.fastLower/2 < R.rate c j := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j ∈ R.fast
    · exact ((hrate R j).eventually (lt_mem_nhds
        ((half_lt_self S.fastLower_positive).trans_le (hf j hj)))).mono (fun _ hc _ => hc)
    · exact Eventually.of_forall fun _ h => (hj h).elim
  have hm : ∀ᶠ c in 𝓝 r, c < Q.room.maxSlope :=
    gt_mem_nhds ((lt_add_one r).trans Q.room.maxSlope_large)
  have hall := hm.and ((positive S.left).and ((positive S.right).and
    ((fast S.left S.fast_rates.1).and (fast S.right S.fast_rates.2))))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hall
  let l := max 0 (r-δ/2)
  let u := r+δ/2
  have hl : l < r ∨ (r = 0 ∧ l = 0) := by
    rcases eq_or_lt_of_le S.slopeLimit_nonnegative with hz | hp
    · right
      have hr : r = 0 := hz.symm
      exact ⟨hr,by simp [l,hr,le_of_lt (half_pos hδ)]⟩
    · left
      exact max_lt hp (by dsimp only [r]; linarith)
  refine ⟨⟨l,u,le_max_left _ _,hl,by dsimp only [u]; linarith,?_⟩⟩
  intro c hc hu
  have hcball : c ∈ ball r δ := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    have hlow := (le_max_right 0 (r-δ/2)).trans_lt hc
    dsimp only [u] at hu
    constructor <;> linarith
  obtain ⟨hm,hl,hr,hfl,hfr⟩ := hball hcball
  have all (R : MixedRateList)
      (hp : 0 < r → ∀ j, 0 < R.rate r j)
      (hz : r = 0 → ∀ j, 0 ≤ R.intercept j ∧ (R.intercept j = 0 → 0 < R.slope j))
      (h : ∀ j, 0 < R.rate r j → 0 < R.rate c j) : ∀ j, 0 < R.rate c j := by
    intro j
    rcases mixed_rate_growth_of_limit_cases R r S.slopeLimit_nonnegative hp hz j with hj | ⟨_,ha,hb⟩
    · exact h j hj
    · have hcpos : 0 < c := (le_max_left 0 (r-δ/2)).trans_lt hc
      simpa only [MixedRateList.rate,ha,Rat.cast_zero,zero_add] using
        mul_pos (Rat.cast_pos.mpr hb : (0 : ℝ) < (R.slope j : ℝ)) hcpos
  exact ⟨hm,all S.left (fun hp => (S.positive_limit_rates Q.undamped hp).1)
      (fun hz => (S.zero_limit_rates Q.undamped hz).1) hl,
    all S.right (fun hp => (S.positive_limit_rates Q.undamped hp).2)
      (fun hz => (S.zero_limit_rates Q.undamped hz).2) hr,hfl,hfr⟩

end Hilbert16.RawPackets
