import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DeletedChildInner
import Hilbert16.CleanRoom.Calculus.FringeInner
import Hilbert16.CleanRoom.Calculus.ZeroLeafFamily
/-! # The deleted children of one family along every requested word, from sequences

The zero-subtree decay of the deleted children of a zero-prefix transition along every requested word, on the inner
part of the owning fringe of one family and past a distance `D₀` from the cuts of its members. As for the values, the
constants of the family follow by contradiction from a decay along sequences of members and points, now along every
requested word at once; and a decay along one sequence at every requested word follows from a decay along it at each
negative term and each word with its own constant and rate, since these are finitely many. The value leaf is the empty
word.
Source: `04-calculus.tex:494–534,541–557`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint

/-- **One rate for finitely many bounds.** Finitely many sequences each eventually at most a constant times
`exp (-c V)` with their own constant and rate `c > 0` are eventually at most one constant times `exp (-c V)` at one
rate `c > 0`, where `V` is eventually nonnegative. -/
theorem eventually_uniform_rate {α : Type} (S : Finset α) (f : α → ℕ → ℝ) (V : ℕ → ℝ)
    (hV : ∀ᶠ q in atTop, 0 ≤ V q)
    (h : ∀ s ∈ S, ∃ K c : ℝ, 0 < c ∧ ∀ᶠ q in atTop, f s q ≤ K * Real.exp (-c * V q)) :
    ∃ K c : ℝ, 0 < c ∧ ∀ᶠ q in atTop, ∀ s ∈ S, f s q ≤ K * Real.exp (-c * V q) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 1, one_pos, Eventually.of_forall fun q s hs => absurd hs (Finset.notMem_empty s)⟩
  | insert a S ha ih =>
    obtain ⟨K₁, c₁, hc₁, h₁⟩ := h a (Finset.mem_insert_self a S)
    obtain ⟨K₂, c₂, hc₂, h₂⟩ := ih fun s hs => h s (Finset.mem_insert_of_mem hs)
    refine ⟨max (max K₁ K₂) 0, min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
    filter_upwards [h₁, h₂, hV] with q hq₁ hq₂ hVq
    have hK0 : 0 ≤ max (max K₁ K₂) 0 := le_max_right _ _
    have step : ∀ (K c : ℝ), K ≤ max (max K₁ K₂) 0 → min c₁ c₂ ≤ c →
        K * Real.exp (-c * V q) ≤ max (max K₁ K₂) 0 * Real.exp (-(min c₁ c₂) * V q) := by
      intro K c hK hc
      calc K * Real.exp (-c * V q) ≤ max (max K₁ K₂) 0 * Real.exp (-c * V q) :=
            mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
        _ ≤ max (max K₁ K₂) 0 * Real.exp (-(min c₁ c₂) * V q) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hK0
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hq₁.trans (step K₁ c₁ ((le_max_left _ _).trans (le_max_left _ _)) (min_le_left _ _))
    · exact (hq₂ s hs).trans (step K₂ c₂ ((le_max_right _ _).trans (le_max_left _ _)) (min_le_right _ _))

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type}

/-- The zero-subtree decay of the deleted children along every requested word on the inner part of the fringe past the
distance `D₀` from the cuts (named leaf): on the owning fringe of the family past `H₀`, at the points at least `D₀` past
the cut of their member, in the inner part at `θ` and `A₁`, every negative child among the terms has jets along every
requested word at most `K₀ exp (-c₀ V_j)`. -/
def ZeroSubtreeChildDecayInnerPast (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (t : TransitionRequest m) (terms : Finset ℝ) (θ A₁ c₀ K₀ : ℝ) (H₀ : RateThreshold m) (D₀ : ℝ) : Prop :=
  ∀ i, ∀ z ∈ (A.test i).admittedRegion H₀ t.sign t.band .fringe, (A.test i).workingAnchor - R.backstep + D₀ ≤ z.re →
    InnerVertical (A.test i) θ A₁ t.sign t.band z → ∀ a ∈ terms, a < 0 → ∀ u ∈ R.derivatives,
      ‖((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet u z‖ ≤
        K₀ * Real.exp (-c₀ * (A.test i).path.joinCost t.band z.re)

/-- The decay along every requested word gives the decay in value when the empty word is requested. -/
theorem ZeroSubtreeChildDecayInnerPast.value {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {t : TransitionRequest m} {terms : Finset ℝ} {θ A₁ c₀ K₀ : ℝ} {H₀ : RateThreshold m} {D₀ : ℝ}
    (h : ZeroSubtreeChildDecayInnerPast A E t terms θ A₁ c₀ K₀ H₀ D₀) (hnil : [] ∈ R.derivatives) :
    ZeroSubtreeChildValueDecayInnerPast A E t terms θ A₁ c₀ K₀ H₀ D₀ :=
  fun i z hz hcut hv a ha hneg => h i z hz hcut hv a ha hneg [] hnil

/-- The deleted children decay along every requested word along a sequence of members and points: along a subsequence,
eventually, every negative child among the terms has jets along every requested word at most `K exp (-c V_j)` with one
`c > 0`. -/
def ChildDecayAlongWords (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (t : TransitionRequest m) (terms : Finset ℝ) (i : ℕ → ι) (z : ℕ → ℂ) : Prop :=
  ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ K c : ℝ, 0 < c ∧ ∀ᶠ q in atTop, ∀ a ∈ terms, a < 0 → ∀ u ∈ R.derivatives,
    ‖((E (i (ψ q))).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet u (z (ψ q))‖ ≤
      K * Real.exp (-c * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re)

/-- **One rate along a sequence for all words.** Along a subsequence of points of the rooms of the band, a decay at each
negative term and each requested word, with its own constant and rate, gives the decay along every requested word. -/
theorem childDecayAlongWords_of_each (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (t : TransitionRequest m) (terms : Finset ℝ) (i : ℕ → ι) (z : ℕ → ℂ)
    (hz : ∀ q, z q ∈ ((A.test (i q)).geometry.room t.sign t.band).domain) (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    (each : ∀ a ∈ terms, a < 0 → ∀ u ∈ R.derivatives, ∃ K c : ℝ, 0 < c ∧ ∀ᶠ q in atTop,
      ‖((E (i (ψ q))).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet u (z (ψ q))‖ ≤
        K * Real.exp (-c * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re)) :
    ChildDecayAlongWords A E t terms i z := by
  classical
  obtain ⟨K, c, hc, hK⟩ := eventually_uniform_rate (terms.filter (· < 0) ×ˢ R.derivatives)
    (fun s q => ‖((E (i (ψ q))).raw t.sign (PacketLabel.child t.band t.prefixValues s.1)).jet s.2 (z (ψ q))‖)
    (fun q => (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re)
    (Eventually.of_forall fun q => joinCost_nonneg_of_mem_room _ (hz (ψ q)))
    (fun s hs => by
      obtain ⟨ha, hu⟩ := Finset.mem_product.mp hs
      obtain ⟨ha, hneg⟩ := Finset.mem_filter.mp ha
      exact each s.1 ha hneg s.2 hu)
  refine ⟨ψ, hψ, K, c, hc, ?_⟩
  filter_upwards [hK] with q hq
  intro a ha hneg u hu
  exact hq (a, u) (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha, hneg⟩, hu⟩)

/-- **The constants of one family along every requested word by contradiction, past a distance from the cut.** If along
every sequence of members and points of the inner parts at the angles `1 / (q + 1)` and the weights `q + 1`, past the
levels `H q` and at least `D₀` past the cuts, the deleted children decay along every requested word along a
subsequence, then one level `q` serves the family with the constant `q + 1` and the rate `1 / (q + 1)` along every
requested word. -/
theorem zeroSubtreeChildDecayInnerPast_of_sequences (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (t : TransitionRequest m) (terms : Finset ℝ) (H : ℕ → RateThreshold m)
    (D₀ : ℝ)
    (along : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ (A.test (i q)).admittedRegion (H q) t.sign t.band .fringe ∧
        (A.test (i q)).workingAnchor - R.backstep + D₀ ≤ (z q).re ∧
        InnerVertical (A.test (i q)) (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) t.sign t.band (z q)) →
      ChildDecayAlongWords A E t terms i z) :
    ∃ q : ℕ, ZeroSubtreeChildDecayInnerPast A E t terms (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1)
      (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) (H q) D₀ := by
  by_contra hno
  push_neg at hno
  have bad : ∀ q : ℕ, ∃ (i : ι) (z : ℂ), (z ∈ (A.test i).admittedRegion (H q) t.sign t.band .fringe ∧
      (A.test i).workingAnchor - R.backstep + D₀ ≤ z.re ∧
      InnerVertical (A.test i) (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) t.sign t.band z) ∧
      ∃ a ∈ terms, a < 0 ∧ ∃ u ∈ R.derivatives,
        ((q : ℝ) + 1) * Real.exp (-(1 / ((q : ℝ) + 1)) * (A.test i).path.joinCost t.band z.re) <
          ‖((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet u z‖ := by
    intro q
    have hq := hno q
    unfold ZeroSubtreeChildDecayInnerPast at hq
    push_neg at hq
    obtain ⟨i, z, hz, hcut, hv, a, ha, hneg, u, hu, hlt⟩ := hq
    exact ⟨i, z, ⟨hz, hcut, hv⟩, a, ha, hneg, u, hu, hlt⟩
  choose i z hz a ha hneg u hu hlt using bad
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
  have hup := hq (a (ψ q)) (ha (ψ q)) (hneg (ψ q)) (u (ψ q)) (hu (ψ q))
  have hlow := hlt (ψ q)
  have hchain : K * Real.exp (-c * V) ≤ N * Real.exp (-(1 / N) * V) := by
    calc K * Real.exp (-c * V) ≤ N * Real.exp (-c * V) :=
          mul_le_mul_of_nonneg_right hKN (Real.exp_pos _).le
      _ ≤ N * Real.exp (-(1 / N) * V) := mul_le_mul_of_nonneg_left hexp hNpos.le
  have : N * Real.exp (-(1 / N) * V) <
      ‖((E (i (ψ q))).raw t.sign (PacketLabel.child t.band t.prefixValues (a (ψ q)))).jet (u (ψ q))
        (z (ψ q))‖ := hlow
  linarith

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.eventually_uniform_rate
#print axioms Hilbert16.CleanRoom.Cleanup.ZeroSubtreeChildDecayInnerPast.value
#print axioms Hilbert16.CleanRoom.Cleanup.childDecayAlongWords_of_each
#print axioms Hilbert16.CleanRoom.Cleanup.zeroSubtreeChildDecayInnerPast_of_sequences
