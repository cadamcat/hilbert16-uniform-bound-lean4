import Hilbert16.Separation.Pending.AdmissibleTubeGeometry
/-! # Tube geometry with the slope cutoffs displayed

The dependent, free and admissible preceding tube geometries (`TubeGeometry`, `FreeTubeGeometry`,
`AdmissibleTubeGeometry`), each with its slope cutoff displayed as a function of the tube width `W`, the tolerance `ε`
and the number of nodes: `closedTubeSlope`, `dependentTubeSlope`, `freeTubeSlope`, `admissibleTubeSlope`. No constant
of the family enters the cutoffs; only the far thresholds read the family.
Source: `03-separation.tex:959–1058`. -/

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

namespace Hilbert16.CleanRoom

/-- The slope cutoff of the closed preceding tubes at the phase `θ`. -/
noncomputable def closedTubeSlope (W θ : ℝ) : ℝ := max 1 (max (16 * W) (8 * W / θ))

/-- The slope cutoff of the dependent preceding tube approximation. -/
noncomputable def dependentApproxSlope (m : ℕ) (W ε : ℝ) : ℝ :=
  max 1 (max (64 * W) (2 * (24 * ((8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2)) * W ^ 2) / ε))

/-- The slope cutoff of the dependent preceding tubes. -/
noncomputable def dependentTubeSlope (m : ℕ) (W ε : ℝ) : ℝ :=
  max (closedTubeSlope W (Real.pi / 4)) (dependentApproxSlope m W ε)

/-- The slope cutoff of the entire capped tube bound. -/
noncomputable def capTubeBoundSlope (W : ℝ) : ℝ := max 1 (64 * W * (2048 * Real.exp 2 + 1))

/-- The slope cutoff of the entire capped tube approximation. -/
noncomputable def cappedApproxSlope (W ε : ℝ) : ℝ :=
  max (capTubeBoundSlope W) (max 1 (2 * (4 * (2048 * Real.exp 2 + 32) * W ^ 2) / ε))

/-- The slope cutoff of the entire capped tubes. -/
noncomputable def cappedTubeSlope (W ε : ℝ) : ℝ := max (closedTubeSlope W (Real.pi / 4)) (cappedApproxSlope W ε)

/-- The slope cutoff of the free preceding tubes. -/
noncomputable def freeTubeSlope (W ε : ℝ) : ℝ :=
  max (closedTubeSlope W (Real.pi / 4)) (max (cappedTubeSlope W ε) (closedTubeSlope W (Real.pi / 4)))

/-- The slope cutoff of the admissible preceding tubes. -/
noncomputable def admissibleTubeSlope (m : ℕ) (W ε : ℝ) : ℝ :=
  max (dependentTubeSlope m W ε) (freeTubeSlope W ε)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Points of the proxy domain lie after both common starts. -/
theorem proxy_mem_starts' (B : CoupledProxyFamily G) {i : ι} {z : ℂ}
    (hz : z ∈ B.domain i) :
    (B.narrowing i).geometry.commonStart < z.re ∧ (A.test i).geometry.commonStart < z.re := by
  obtain ⟨sign, hsign⟩ := hz
  have hold := (B.narrowing i).coupled_subset sign hsign
  obtain ⟨j, _, hband, _⟩ := hsign
  obtain ⟨a, _, horiginal, _⟩ := hold
  exact ⟨by simpa only [(B.narrowing i).geometry.common_start] using hband.1,
    by simpa only [(A.test i).geometry.common_start] using horiginal.1⟩

end Hilbert16.CleanRoom
