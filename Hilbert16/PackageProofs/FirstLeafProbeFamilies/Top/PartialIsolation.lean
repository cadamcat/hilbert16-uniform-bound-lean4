import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildIdentity
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarRemainder
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.LaterCollar
import Hilbert16.Retest.PrefixSupport
/-!
# Uniform isolation after retaining the earlier-child contribution

The actual scaled transition remainder and every later child have one
positive join precision on the same family. Subtracting the literal
finite earlier sum therefore leaves a uniformly small isolation defect.
No estimate for an earlier subtree is assumed or discarded here.
Source: 03-separation.tex:1065–1102,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- Every term of the actual truncation is among the prechosen finite
window labels. No planner's cutoff is substituted for the actual one. -/
theorem probe_child_transition_label_requested (B : UniformPacketBounds A E)
    (ν : Hilbert16.Retest.FlagExponent m) (sign : Bool) (p : Fin m) (a : ℝ)
    (ht : probeChildTransition (exponentCoordinates m ν) sign p a ∈ R.transitions)
    (window : probeTransitionLabels C (probeChildTransition (exponentCoordinates m ν) sign p a) ⊆ R.labels)
    (t : ℝ) (hterm : t ∈ (B.transition (probeChildTransition (exponentCoordinates m ν) sign p a) ht).truncation.terms) :
    (sign, PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) t) ∈ R.labels := by
  let Tr := B.transition (probeChildTransition (exponentCoordinates m ν) sign p a) ht
  have hchild := (Tr.truncation.exact_terms t).mp hterm
  apply window
  exact probeTransitionLabels_contains C (probeChildTransition (exponentCoordinates m ν) sign p a)
    sign (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) t)
    t (Tr.truncation_terms t hterm) (Or.inl ⟨rfl, hchild.1, rfl⟩)

/-- The isolation defect after removing exactly its earlier finite sum
has one common constant, precision and threshold on both native collars. -/
theorem probe_child_collar_partial_isolation (B : UniformPacketBounds A E)
    (ν : Hilbert16.Retest.FlagExponent m) (p : Fin m) (hp : p.val + 1 < m) (a : ℝ)
    (ht : ∀ sign, probeChildTransition (exponentCoordinates m ν) sign p a ∈ R.transitions)
    (chosen : ∀ sign, (sign, PacketLabel.child p
      (prefixCoefficients (exponentCoordinates m ν) p) a) ∈ R.labels)
    (windows : ∀ sign, probeTransitionLabels C (probeChildTransition (exponentCoordinates m ν) sign p a) ⊆ R.labels)
    (hzero : [] ∈ R.derivatives) (εlow : ℝ) (hεlow : 0 < εlow)
    (hlow : ∀ i, εlow ≤ (A.test i).geometry.epsilon p) :
    ∃ (K c : ℝ), 0 < K ∧ 0 < c ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign z, z ∈ ((A.test i).geometry.room sign p).collar →
        (A.test i).workingAnchor ≤ z.re → H.Ready (A.test i).path z.re →
        ‖Complex.exp ((a : ℂ) * ((A.test i).geometry.determination sign p).scale p z) *
            ((E i).raw sign ⟨p.castSucc, prefixCoefficients (exponentCoordinates m ν) p⟩).jet [] z -
          ((E i).raw sign (PacketLabel.child p
            (prefixCoefficients (exponentCoordinates m ν) p) a)).jet [] z -
          probeChildTransitionSum (E i) ν sign p a
            ((B.transition (probeChildTransition (exponentCoordinates m ν) sign p a) (ht sign)).truncation.terms.filter
              (· < a)) z‖ ≤
          K * Real.exp (-c * (A.test i).path.joinCost p z.re) := by
  classical
  obtain ⟨c₀, hc₀, H₀, hH₀, htail⟩ := probe_child_collar_remainder_decay B ν p a ht
    hzero εlow hεlow hlow
  obtain ⟨c₁, hc₁, H₁, hH₁, hlater⟩ := probe_later_child_collar_decay B ν p hp a
    hzero εlow hεlow hlow
  let Tr := fun sign => B.transition (probeChildTransition (exponentCoordinates m ν) sign p a) (ht sign)
  let N : ℝ := ((Tr true).truncation.terms.card : ℝ) + ((Tr false).truncation.terms.card : ℝ)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  let c := min c₀ c₁
  have hc : 0 < c := lt_min hc₀ hc₁
  let H : RateThreshold m := ⟨(H₀.comparisons ++ H₁.comparisons) ++ B.threshold.comparisons⟩
  refine ⟨B.constant + N, c, by linarith [B.constant_positive], hc, H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact (List.mem_append.mp he).elim (hH₀ e) (hH₁ e)
    · exact B.threshold_expressions e he
  · intro i sign z hz hanchor hr
    have hready : ∀ e ∈ H₀.comparisons ++ H₁.comparisons,
        e.2 ≤ e.1.eval (A.test i).path z.re :=
      fun e he => hr e (List.mem_append_left _ he)
    have hw : (A.test i).InWindow B.threshold z.re :=
      ⟨(sub_le_self _ R.backstep_nonnegative).trans hanchor,
        fun e he => hr e (List.mem_append_right _ he)⟩
    let J := (A.test i).path.joinCost p z.re
    let M := Real.exp (-c * J)
    have hJ : 0 < J := div_pos (Real.exp_pos _)
      ((A.test i).geometry.rates_positive sign p z.re hz.1.1)
    have hM : 0 < M := Real.exp_pos _
    have hprecision : ∀ d, c ≤ d → Real.exp (-d * J) ≤ M := by
      intro d hd
      exact Real.exp_le_exp.mpr (by nlinarith)
    have htail' := (htail i sign z hz
      ⟨hw.1, fun e he => hready e (List.mem_append_left _ he)⟩).trans
        (mul_le_mul_of_nonneg_left (hprecision c₀ (min_le_left _ _)) B.constant_positive.le)
    have hterm : ∀ t ∈ (Tr sign).truncation.terms.filter (a < ·),
        ‖Complex.exp (((a - t : ℝ) : ℂ) *
          ((A.test i).geometry.determination sign p).scale p z) *
          ((E i).raw sign (PacketLabel.child p
            (prefixCoefficients (exponentCoordinates m ν) p) t)).jet [] z‖ ≤ M := by
      intro t ht'
      have hlabel := probe_child_transition_label_requested B ν sign p a (ht sign)
        (windows sign) t (Finset.mem_filter.mp ht').1
      exact (hlater i sign t (Finset.mem_filter.mp ht').2 hlabel z hz hanchor
        (fun e he => hready e (List.mem_append_right _ he))).trans
          (hprecision c₁ (min_le_right _ _))
    have hcard : (((Tr sign).truncation.terms.filter (a < ·)).card : ℝ) ≤ N := by
      have hf : (((Tr sign).truncation.terms.filter (a < ·)).card : ℝ) ≤
          ((Tr sign).truncation.terms.card : ℝ) := by
        exact_mod_cast Finset.card_filter_le (Tr sign).truncation.terms (a < ·)
      have hn : ((Tr sign).truncation.terms.card : ℝ) ≤ N := by
        cases sign
        · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
        · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
      exact hf.trans hn
    have hsum : ‖probeChildTransitionSum (E i) ν sign p a
        ((Tr sign).truncation.terms.filter (a < ·)) z‖ ≤ N * M := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _t ∈ (Tr sign).truncation.terms.filter (a < ·), M :=
          Finset.sum_le_sum hterm
        _ = (((Tr sign).truncation.terms.filter (a < ·)).card : ℝ) * M := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard hM.le
    have hfr := probe_collar_subset_fringe (A.test i).geometry sign p hz
    have hchild := (B.coverage i z hw).1 sign _
      (Or.inl ⟨⟨p.val + 1, hp⟩, Fin.snoc (prefixCoefficients (exponentCoordinates m ν) p) a,
        rfl, chosen sign, probe_fringe_next_usable sign p hp z hfr⟩)
    have hid := probe_child_isolation_identity B ν sign p a (ht sign) i z hfr hw hchild
    dsimp only at hid
    rw [hid]
    have heq : ∀ x y w : ℂ, x + y + w - y = x + w := by intros; ring
    rw [heq]
    exact (norm_add_le _ _).trans ((add_le_add htail' hsum).trans_eq (by
      change B.constant * M + N * M = (B.constant + N) * M
      ring))

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
