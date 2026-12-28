import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.DeletedChildInner
import Hilbert16.CleanRoom.Calculus.ZeroLeafPointValue
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The deleted children along a sequence, from the zero-leaf chain

Along a sequence of members and points of a family, a certified family through the points along a subsequence and the
zero-leaf chain on it bound the deleted children of a zero-prefix transition in value: an absent child vanishes, and an
upgraded child is at most the upgrade's common constant times `exp (-precision V_j)` wherever the point lies on the
selected fringe above its collar with the upgrade's far threshold ready. With finitely many terms, one constant and one
rate serve them all. This is the per-sequence form of the zero-subtree decay in value, with the placement of the points
on the selected fringes as its one geometric hypothesis.
Source: `03-separation.tex:91–112,1065–1116,1336–1427`; `04-calculus.tex:494–509,541–557`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation

/-- Finitely many eventual bounds `K exp (-c V)` with positive rates and `V ≥ 0` give one constant and one positive
rate for all of them. -/
theorem eventually_finset_bound {s : Finset ℝ} {f : ℝ → ℕ → ℝ} {V : ℕ → ℝ} (hV : ∀ q, 0 ≤ V q)
    (h : ∀ a ∈ s, ∃ K c : ℝ, 0 < c ∧ ∀ᶠ q in atTop, f a q ≤ K * Real.exp (-c * V q)) :
    ∃ K c : ℝ, 0 < c ∧ ∀ᶠ q in atTop, ∀ a ∈ s, f a q ≤ K * Real.exp (-c * V q) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact ⟨0, 1, one_pos, Filter.Eventually.of_forall fun q a ha => by simp at ha⟩
  · intro a s _ ih h
    obtain ⟨K₁, c₁, hc₁, h₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨K₂, c₂, hc₂, h₂⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    refine ⟨max (max K₁ K₂) 0, min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
    have step : ∀ (K c : ℝ) (q : ℕ) (x : ℝ), K ≤ max (max K₁ K₂) 0 → min c₁ c₂ ≤ c →
        x ≤ K * Real.exp (-c * V q) → x ≤ max (max K₁ K₂) 0 * Real.exp (-min c₁ c₂ * V q) := by
      intro K c q x hK hc hx
      have hexp : Real.exp (-c * V q) ≤ Real.exp (-min c₁ c₂ * V q) :=
        Real.exp_le_exp.mpr (by nlinarith [hV q])
      calc x ≤ K * Real.exp (-c * V q) := hx
        _ ≤ max (max K₁ K₂) 0 * Real.exp (-c * V q) := mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
        _ ≤ max (max K₁ K₂) 0 * Real.exp (-min c₁ c₂ * V q) := mul_le_mul_of_nonneg_left hexp (le_max_right _ _)
    filter_upwards [h₁, h₂] with q hq₁ hq₂ b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact step K₁ c₁ q _ ((le_max_left _ _).trans (le_max_left _ _)) (min_le_left _ _) hq₁
    · exact step K₂ c₂ q _ ((le_max_right _ _).trans (le_max_left _ _)) (min_le_right _ _) (hq₂ b hb)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- **The deleted children along a sequence, from the zero-leaf chain.** Let a certified family `S` run through the
points `z (ψ q)` of the members `i (ψ q)` of a family at band `t.band` (the clauses of a certified test), let the
zero-leaf chain on `S` upgrade every negative child of the zero prefix at the band, and let the points lie in the
members' domains of the deleted children and have nonnegative join costs. If eventually every point lies on the
selected fringe of each upgrade above its collar with the upgrade's far threshold ready, the deleted children decay in
value along the sequence. -/
theorem childValueDecayAlong_of_chain {D : PacketData C} {R₀ : PacketRequest m n k b}
    {S : ControlledHistoryFamily D R₀} (chain : UniformFirstLeafChain D 0 S)
    {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (t : TransitionRequest m) (terms : Finset ℝ) (i : ℕ → ι)
    (z : ℕ → ℂ) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (hp : t.band.val + 1 < m)
    (hpre : prefixCoefficients (exponentCoordinates m 0) t.band = t.prefixValues)
    (cert : ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (E (i (ψ q))).lift (S.family.test q) (S.evaluation q)
      t.sign t.band (z (ψ q)))
    (dom : ∀ q, ∀ a ∈ terms, a < 0 →
      z (ψ q) ∈ (E (i (ψ q))).domain t.sign (PacketLabel.child t.band t.prefixValues a))
    (cost : ∀ q, 0 ≤ (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re)
    (upgrades : ∀ c, c ∈ C.tree.children t.sign t.band t.prefixValues → c < 0 →
      UniformChildUpgrade (chain.node t.band) c)
    (placed : ∀ c (hc : c ∈ C.tree.children t.sign t.band t.prefixValues) (hneg : c < 0), ∀ᶠ q in atTop,
      z (ψ q) ∈ (((upgrades c hc hneg).upgrade q).selected.geometry.room t.sign t.band).fringe ∧
      (((upgrades c hc hneg).upgrade q).selected.geometry.room t.sign t.band).good (z (ψ q)).re +
          (((upgrades c hc hneg).upgrade q).selected.geometry.room t.sign t.band).collarWidth (z (ψ q)).re <
        signedHeight t.sign (z (ψ q)) ∧
      ((upgrades c hc hneg).upgrade q).far.threshold.Ready ((chain.node t.band).member q).test.path
        (z (ψ q)).re) :
    ChildValueDecayAlong A E t terms i z := by
  classical
  refine ⟨ψ, hψ, ?_⟩
  have hall : ∀ a ∈ terms.filter (· < 0), ∃ K c : ℝ, 0 < c ∧ ∀ᶠ q in atTop,
      ‖((E (i (ψ q))).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet [] (z (ψ q))‖ ≤
        K * Real.exp (-c * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re) := by
    intro a ha
    obtain ⟨haT, hneg⟩ := Finset.mem_filter.mp ha
    by_cases hch : a ∈ C.tree.children t.sign t.band t.prefixValues
    · refine ⟨(upgrades a hch hneg).constant, (upgrades a hch hneg).precision,
        (upgrades a hch hneg).precision_positive, ?_⟩
      filter_upwards [placed a hch hneg] with q hq
      obtain ⟨hz, hheight, hready⟩ := hq
      obtain ⟨hin, hlift, hlogs, hrates⟩ := UniformFirstLeafChain.member_at_certified chain t.band q (E (i (ψ q))) (cert q)
      have hzO : z (ψ q) ∈ (E (i (ψ q))).domain t.sign
          (PacketLabel.child t.band (prefixCoefficients (exponentCoordinates m 0) t.band) a) := by
        rw [hpre]
        exact dom q a haT hneg
      have h := UniformChildUpgrade.value_le_at (upgrades a hch hneg) hp q t.sign (E (i (ψ q))) hin hlift
        (hlogs t.band) (hrates t.band) hzO hz hheight hready (cost q)
      rw [hpre] at h
      exact h
    · refine ⟨0, 1, one_pos, Filter.Eventually.of_forall fun q => ?_⟩
      have h0 := absentChild_value_eq_zero (E (i (ψ q))) t.sign t.band t.prefixValues hch (dom q a haT hneg)
      simp [h0]
  obtain ⟨K, c, hc, hev⟩ := eventually_finset_bound
    (f := fun a q => ‖((E (i (ψ q))).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet [] (z (ψ q))‖)
    (V := fun q => (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re) cost hall
  refine ⟨K, c, hc, ?_⟩
  filter_upwards [hev] with q hq a ha hneg
  exact hq a (Finset.mem_filter.mpr ⟨ha, hneg⟩)

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.eventually_finset_bound
#print axioms Hilbert16.CleanRoom.Cleanup.childValueDecayAlong_of_chain
