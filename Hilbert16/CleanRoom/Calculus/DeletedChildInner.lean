import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.FringeInner
/-! # The deleted children on the inner vertical part of the fringe

The zero-subtree decay of the deleted children of a zero-prefix transition is asked only on the inner vertical part of
the fringe of a family: where the band phase has cosine at most `θ` over the rate (at least as vertical as a good
contour of angle `θ`), and where the barrier of the band at a side weight `A₁` and the side power `2` is at least `-1`
(below a side of those parameters, up to the error). The source bounds the deleted coefficient "on a sufficiently
vertical collar and the corresponding fringe" and chooses the contour and the final side after that
(`04-calculus.tex:505–509,526–532,578–580`; `03-separation.tex:50–56`).

The constants of one family follow from a form along sequences by contradiction: if along every sequence of members and
points of the fringe past the level `q` at the angle `1 / (q + 1)` and the weight `q + 1`, a subsequence of the deleted
children decays as `K exp (-c V_j)` with some `c > 0`, then one level `q` serves the family with the constant `q + 1`
and the rate `1 / (q + 1)`: otherwise the points where it fails give a sequence along which the values exceed
`(q + 1) exp (-V_j / (q + 1))`, which is above `K exp (-c V_j)` once `q + 1 ≥ K` and `1 / (q + 1) ≤ c`, the join
cost being nonnegative on the rooms. Values only (the empty word); the derivatives come after.
Source: `03-separation.tex:50–56,1335–1354`; `04-calculus.tex:505–532,541–557`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type}

/-- The zero-subtree decay of the deleted children in value on the inner vertical part of the fringe (named leaf): on the
owning fringe of the family past `H₀`, at the points of the inner vertical part at `θ` and `A₁`, every negative child
among the terms has value at most `K₀ exp (-c₀ V_j)`. -/
def ZeroSubtreeChildValueDecayInner (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (t : TransitionRequest m) (terms : Finset ℝ) (θ A₁ c₀ K₀ : ℝ) (H₀ : RateThreshold m) : Prop :=
  ∀ i, ∀ z ∈ (A.test i).admittedRegion H₀ t.sign t.band .fringe, InnerVertical (A.test i) θ A₁ t.sign t.band z →
    ∀ a ∈ terms, a < 0 →
      ‖((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet [] z‖ ≤
        K₀ * Real.exp (-c₀ * (A.test i).path.joinCost t.band z.re)

/-- The deleted children decay in value along a sequence of members and points: along a subsequence, eventually, every
negative child among the terms has value at most `K exp (-c V_j)` with one `c > 0`. -/
def ChildValueDecayAlong (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (t : TransitionRequest m) (terms : Finset ℝ) (i : ℕ → ι) (z : ℕ → ℂ) : Prop :=
  ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ K c : ℝ, 0 < c ∧ ∀ᶠ q in atTop, ∀ a ∈ terms, a < 0 →
    ‖((E (i (ψ q))).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet [] (z (ψ q))‖ ≤
      K * Real.exp (-c * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re)

/-- The join cost is nonnegative at the points of a room. -/
theorem joinCost_nonneg_of_mem_room (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) : 0 ≤ T.path.joinCost j z.re := by
  have hrate : 0 < T.path.rate j z.re := T.geometry.rates_positive sign j z.re hz.1
  unfold FreePath.joinCost FreePath.scale
  exact div_nonneg (Real.exp_pos _).le hrate.le

/-- **The constants of one family by contradiction.** If along every sequence of members and points of the fringe past
the level `q` of a sequence of thresholds, in the inner vertical part at the angle `1 / (q + 1)` and the weight
`q + 1`, the deleted children decay in value along a subsequence at some positive rate, then one level `q` serves the
family on its inner vertical part at the angle `1 / (q + 1)` and the weight `q + 1`, with the constant `q + 1` and the
rate `1 / (q + 1)`. -/
theorem zeroSubtreeChildValueDecayInner_of_sequences (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (t : TransitionRequest m) (terms : Finset ℝ) (H : ℕ → RateThreshold m)
    (along : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ (A.test (i q)).admittedRegion (H q) t.sign t.band .fringe ∧
        InnerVertical (A.test (i q)) (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) t.sign t.band (z q)) →
      ChildValueDecayAlong A E t terms i z) :
    ∃ q : ℕ, ZeroSubtreeChildValueDecayInner A E t terms (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) (1 / ((q : ℝ) + 1))
      ((q : ℝ) + 1) (H q) := by
  by_contra hno
  push_neg at hno
  have bad : ∀ q : ℕ, ∃ (i : ι) (z : ℂ), (z ∈ (A.test i).admittedRegion (H q) t.sign t.band .fringe ∧
      InnerVertical (A.test i) (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) t.sign t.band z) ∧
      ∃ a ∈ terms, a < 0 ∧ ((q : ℝ) + 1) * Real.exp (-(1 / ((q : ℝ) + 1)) * (A.test i).path.joinCost t.band z.re) <
        ‖((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet [] z‖ := by
    intro q
    have hq := hno q
    unfold ZeroSubtreeChildValueDecayInner at hq
    push_neg at hq
    obtain ⟨i, z, hz, hv, a, ha, hneg, hlt⟩ := hq
    exact ⟨i, z, ⟨hz, hv⟩, a, ha, hneg, hlt⟩
  choose i z hz a ha hneg hlt using bad
  obtain ⟨ψ, hψ, K, c, hc, hbound⟩ := along i z hz
  have hreal : Tendsto (fun q => ((ψ q : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  have hlarge : ∀ᶠ q in atTop, max K (1 / c) ≤ ((ψ q : ℕ) : ℝ) := hreal.eventually_ge_atTop _
  obtain ⟨q, hq, hlq⟩ := (hbound.and hlarge).exists
  set N : ℝ := ((ψ q : ℕ) : ℝ) + 1 with hN
  have hNpos : 0 < N := by positivity
  have hKN : K ≤ N := by
    have := (le_max_left K (1 / c)).trans hlq
    linarith
  have hcN : 1 / N ≤ c := by
    have h1 : 1 / c ≤ N := by
      have := (le_max_right K (1 / c)).trans hlq
      linarith
    rw [div_le_iff₀ hNpos]
    rw [div_le_iff₀ hc] at h1
    linarith
  set V : ℝ := (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re with hV
  have hV0 : 0 ≤ V :=
    joinCost_nonneg_of_mem_room _ ((A.test (i (ψ q))).admittedRegion_subset_domain _ _ _ _ (hz (ψ q)).1)
  have hexp : Real.exp (-c * V) ≤ Real.exp (-(1 / N) * V) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hup := hq (a (ψ q)) (ha (ψ q)) (hneg (ψ q))
  have hlow := hlt (ψ q)
  have hchain : K * Real.exp (-c * V) ≤ N * Real.exp (-(1 / N) * V) := by
    calc K * Real.exp (-c * V) ≤ N * Real.exp (-c * V) :=
          mul_le_mul_of_nonneg_right hKN (Real.exp_pos _).le
      _ ≤ N * Real.exp (-(1 / N) * V) := mul_le_mul_of_nonneg_left hexp hNpos.le
  have : N * Real.exp (-(1 / N) * V) <
      ‖((E (i (ψ q))).raw t.sign (PacketLabel.child t.band t.prefixValues (a (ψ q)))).jet [] (z (ψ q))‖ := hlow
  linarith

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.InnerVertical
#print axioms Hilbert16.CleanRoom.Cleanup.ZeroSubtreeChildValueDecayInner
#print axioms Hilbert16.CleanRoom.Cleanup.ChildValueDecayAlong
#print axioms Hilbert16.CleanRoom.Cleanup.joinCost_nonneg_of_mem_room
#print axioms Hilbert16.CleanRoom.Cleanup.zeroSubtreeChildValueDecayInner_of_sequences
