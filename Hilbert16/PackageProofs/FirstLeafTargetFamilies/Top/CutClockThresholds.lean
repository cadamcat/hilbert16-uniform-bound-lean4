import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
/-!
# The original anchor clock places targets beyond bounded cuts

A permitted numerical clock threshold pays the fixed working-anchor
offset and the bounded cut allowance. Central height fractions then
hold on all ready targets without a separate placement condition.
Source: 03-separation.tex:91–112,807–817,1380–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Raising the original clock places every ready point beyond the
specified common offset from its member's working anchor. -/
theorem leaf_cut_clock_threshold (A : ControlledPacketTests F b R ι) (offset L : ℝ)
    (hanchor : ∀ i, (A.test i).workingAnchor ≤ (A.test i).path.anchor + offset)
    (clock : ∃ t ∈ A.threshold.comparisons, t.1 = RateExpression.sinceAnchor) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i u, H.Ready (A.test i).path u → (A.test i).workingAnchor + L ≤ u := by
  let H : RateThreshold m := ⟨[(RateExpression.sinceAnchor, offset + L)]⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    have heq : e = (RateExpression.sinceAnchor, offset + L) := List.mem_singleton.mp he
    subst e
    obtain ⟨t, ht, hclock⟩ := clock
    exact ⟨t, ht, hclock.symm⟩
  · intro i u hu
    have h := hu (RateExpression.sinceAnchor, offset + L) (by simp [H])
    change offset + L ≤ u - (A.test i).path.anchor at h
    linarith [hanchor i]

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
