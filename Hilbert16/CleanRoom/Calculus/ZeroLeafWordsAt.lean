import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FringeInner
import Hilbert16.CleanRoom.Calculus.ZeroLeafAt
import Hilbert16.CleanRoom.Calculus.ZeroLeafWords
/-! # The deleted children of one family along every requested word at a fixed rate

The form of `ZeroLeafWords` at given numbers: at an angle `θ`, a weight `A₁` and a rate `c₀` fixed before the family,
a decay along sequences at every requested word at the rate `c₀` gives the constant `q + 1` and the threshold of one
level `q` for the family. A decay along one sequence at each negative term and each requested word at the rate `c₀`,
with its own constant, gives one constant for all of them. This is the form in which a derivative induction at one
exponent along sequences (the jets along a word `v` at `A - |v| G`) is read: `c₀ = A - L G` for the words of length at
most `L`.
Source: `04-calculus.tex:494–534,541–557`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint

/-- Finitely many eventual bounds `K g` by one nonnegative sequence `g`, indexed by a finite set, give one constant. -/
theorem eventually_finset_bound_at' {α : Type} (s : Finset α) {f : α → ℕ → ℝ} {g : ℕ → ℝ} (hg : ∀ q, 0 ≤ g q)
    (h : ∀ a ∈ s, ∃ K : ℝ, ∀ᶠ q in atTop, f a q ≤ K * g q) :
    ∃ K : ℝ, ∀ᶠ q in atTop, ∀ a ∈ s, f a q ≤ K * g q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Eventually.of_forall fun q a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert a s _ ih =>
    obtain ⟨K₁, h₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨K₂, h₂⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    refine ⟨max K₁ K₂, ?_⟩
    filter_upwards [h₁, h₂] with q hq₁ hq₂ b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hq₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg q))
    · exact (hq₂ b hb).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hg q))

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type}

/-- The deleted children decay along every requested word at the rate `c₀` along a sequence of members and points:
along a subsequence, eventually, every negative child among the terms has jets along every requested word at most
`K exp (-c₀ V_j)`. -/
def ChildDecayAlongWordsAt (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (t : TransitionRequest m) (terms : Finset ℝ) (i : ℕ → ι) (z : ℕ → ℂ) (c₀ : ℝ) : Prop :=
  ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ K : ℝ, ∀ᶠ q in atTop, ∀ a ∈ terms, a < 0 → ∀ u ∈ R.derivatives,
    ‖((E (i (ψ q))).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet u (z (ψ q))‖ ≤
      K * Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re)

/-- **One constant along a sequence for all words at a fixed rate.** Along a subsequence, a decay at the rate `c₀` at
each negative term and each requested word, with its own constant, gives the decay along every requested word. -/
theorem childDecayAlongWordsAt_of_each (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (t : TransitionRequest m) (terms : Finset ℝ) (i : ℕ → ι) (z : ℕ → ℂ) (c₀ : ℝ) (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    (each : ∀ a ∈ terms, a < 0 → ∀ u ∈ R.derivatives, ∃ K : ℝ, ∀ᶠ q in atTop,
      ‖((E (i (ψ q))).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet u (z (ψ q))‖ ≤
        K * Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re)) :
    ChildDecayAlongWordsAt A E t terms i z c₀ := by
  classical
  obtain ⟨K, hK⟩ := eventually_finset_bound_at' (terms.filter (· < 0) ×ˢ R.derivatives)
    (f := fun s q => ‖((E (i (ψ q))).raw t.sign (PacketLabel.child t.band t.prefixValues s.1)).jet s.2 (z (ψ q))‖)
    (g := fun q => Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re))
    (fun q => (Real.exp_pos _).le)
    (fun s hs => by
      obtain ⟨ha, hu⟩ := Finset.mem_product.mp hs
      obtain ⟨ha, hneg⟩ := Finset.mem_filter.mp ha
      exact each s.1 ha hneg s.2 hu)
  refine ⟨ψ, hψ, K, ?_⟩
  filter_upwards [hK] with q hq
  intro a ha hneg u hu
  exact hq (a, u) (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha, hneg⟩, hu⟩)

/-- **The constant of one family along every requested word by contradiction, at given numbers.** If along every
sequence of members and points of the inner parts at `θ` and `A₁`, past the levels `H q` and at least `D₀` past the
cuts, the deleted children decay along every requested word at the rate `c₀` along a subsequence, then one level `q`
serves the family with the constant `q + 1` at `θ`, `A₁` and `c₀`. -/
theorem zeroSubtreeChildDecayInnerPast_at_of_sequences (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (t : TransitionRequest m) (terms : Finset ℝ) (θ A₁ c₀ : ℝ)
    (H : ℕ → RateThreshold m) (D₀ : ℝ)
    (along : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ (A.test (i q)).admittedRegion (H q) t.sign t.band .fringe ∧
        (A.test (i q)).workingAnchor - R.backstep + D₀ ≤ (z q).re ∧
        InnerVertical (A.test (i q)) θ A₁ t.sign t.band (z q)) →
      ChildDecayAlongWordsAt A E t terms i z c₀) :
    ∃ q : ℕ, ZeroSubtreeChildDecayInnerPast A E t terms θ A₁ c₀ ((q : ℝ) + 1) (H q) D₀ := by
  by_contra hno
  push_neg at hno
  have bad : ∀ q : ℕ, ∃ (i : ι) (z : ℂ), (z ∈ (A.test i).admittedRegion (H q) t.sign t.band .fringe ∧
      (A.test i).workingAnchor - R.backstep + D₀ ≤ z.re ∧ InnerVertical (A.test i) θ A₁ t.sign t.band z) ∧
      ∃ a ∈ terms, a < 0 ∧ ∃ u ∈ R.derivatives,
        ((q : ℝ) + 1) * Real.exp (-c₀ * (A.test i).path.joinCost t.band z.re) <
          ‖((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet u z‖ := by
    intro q
    have hq := hno q
    unfold ZeroSubtreeChildDecayInnerPast at hq
    push_neg at hq
    obtain ⟨i, z, hz, hcut, hv, a, ha, hneg, u, hu, hlt⟩ := hq
    exact ⟨i, z, ⟨hz, hcut, hv⟩, a, ha, hneg, u, hu, hlt⟩
  choose i z hz a ha hneg u hu hlt using bad
  obtain ⟨ψ, hψ, K, hbound⟩ := along i z hz
  have hreal : Tendsto (fun q => ((ψ q : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  obtain ⟨q, hq, hlq⟩ := (hbound.and (hreal.eventually_ge_atTop K)).exists
  have hup := hq (a (ψ q)) (ha (ψ q)) (hneg (ψ q)) (u (ψ q)) (hu (ψ q))
  have hlow := hlt (ψ q)
  have hK : K * Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re) ≤
      (((ψ q : ℕ) : ℝ) + 1) * Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  linarith

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.eventually_finset_bound_at'
#print axioms Hilbert16.CleanRoom.Cleanup.ChildDecayAlongWordsAt
#print axioms Hilbert16.CleanRoom.Cleanup.childDecayAlongWordsAt_of_each
#print axioms Hilbert16.CleanRoom.Cleanup.zeroSubtreeChildDecayInnerPast_at_of_sequences
