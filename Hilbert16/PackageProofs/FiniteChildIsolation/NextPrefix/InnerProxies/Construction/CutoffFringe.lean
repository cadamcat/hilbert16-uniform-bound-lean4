import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.SourceGeometry
/-!
# Cutoff Fringe

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

end

section

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The existing smallest-logarithm and speed comparisons can impose a
common error tolerance and unit angular height without adding expressions. -/
theorem exists_coupled_threshold_error_and_height (base : CoupledFarThreshold G)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i u, far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        (A.test i).geometry.error.value u ≤ δ ∧
        ∀ sign j z, z.re = u → z ∈ ((A.test i).geometry.room sign j).domain → |z.im| ≤ 1 := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds hδ))
  let level := max (Real.exp U) A.commonBound
  let far := enlargeCoupledFarThreshold base level
  refine ⟨far, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i u hready hstart
  let P := (A.test i).path
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons P.smallestNode
  have hclock := raiseComparisonThreshold_level hready he
  rw [hexpr] at hclock
  change level ≤ P.referenceLog P.smallestNode u at hclock
  rw [P.smallest_log u ((A.test i).geometry.path_start.trans_lt hstart)] at hclock
  have hu : U ≤ u := Real.exp_le_exp.mp ((le_max_left _ _).trans hclock)
  have hcut : (A.test i).workingAnchor - R.backstep ≤ u := by
    have h := far.room_ready i u hstart hready true P.smallestNode
    rw [(A.test i).geometry.common_start, (A.test i).geometry_backstep] at h
    exact h.le
  refine ⟨(A.geometry_error_bound i u hcut).trans (hU u hu).le, ?_⟩
  intro sign j z hzu hz
  obtain ⟨e, he, hexpr⟩ := A.speed_comparisons j
  have hspeed := raiseComparisonThreshold_level hready he
  rw [hexpr] at hspeed
  change level ≤ P.rate j u at hspeed
  have hpos := (A.test i).geometry.rates_positive sign j u (far.room_ready i u hstart hready sign j)
  have hconstant : (A.test i).geometry.constant ≤ P.rate j u :=
    (A.geometry_bound i).trans ((le_max_right _ _).trans hspeed)
  have hwidth := (A.test i).geometry.angular_width sign j z hz
  rw [hzu] at hwidth
  exact hwidth.trans ((div_le_one hpos).mpr hconstant)

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
